"""Validate the design-rule graph, check a profile against it, and regenerate views/.

    uv run tools/build.py [profile-name] [--strict [--ontopsy-on2 EXE]]      (default profile: default)

Invalid graph inputs stop the build. Strict mode checks the Lean model before
writing reports and fails on FAIL, UNKNOWN or unresolved evidence. These
failures block an ON2 refresh before any writes. REVIEW remains manual work.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
import unicodedata
from collections import Counter, defaultdict
from html import escape
from html.parser import HTMLParser
from itertools import chain
from pathlib import Path
from urllib.parse import quote

import yaml

sys.dont_write_bytecode = True  # keep tools/ free of __pycache__
import catalog as _cat  # noqa: E402
from catalog import GRAPH, ROOT, STATUSES, VIEWS, index, refs  # noqa: E402
from views_html import (  # noqa: E402
    EXAMPLE_DOMAINS, OBLIGATIONS, SCREEN_TOPICS,
    _anchor_domain, _audit_meta_js, _cases_directory, _constitution_page,
    _example_anchor, _example_citations, _example_href, _example_page,
    _examples_hub_page, _lean_page, _level,
    _reference_link, _references_page, _rules_directory, _scoped_level,
    _source_name,
)
import formal  # noqa: E402
from livecheck import automation_sets  # noqa: E402
from decisions import scope_label  # noqa: E402
from policy import render  # noqa: E402
from primitives import load_yaml as load, nonblank as text  # noqa: E402
from rulebook import (  # noqa: E402
    AXIOMS, TIERS, automated_by, basis, describe, local_note,
)

_MODEL_INPUTS = {
    "model": "Abstract inputs only",
    "profile": "Profile settings",
    "brief": "Design brief: target minima and optional row cap",
    "browser": "Browser report (browser cases only)",
    "graph": "Graph trace (where supported)",
    "release": "Measured study: approved plan and recorded answers",
}
from profile_checks import UnknownInput, adopted, check_profile, motion_tokens  # noqa: E402


# ------------------------------------------------------------------- views
# What goes wrong in each decision priority, in the reader's terms.
# The words that can follow the level of a rule in the directory.
# One small drawing per look, all from the same few shapes.
# Each product's failure: the step of its main journey that shows it, and the words beside and under
# that drawing. The journey's title names the case here, in the reader and on its practice page.
# YAML stems in reading order, grouped by challenge rather than product.
JOURNEY_CHALLENGES = {
    "Failure and recovery": ("ehr", "rail", "shop", "studio"),
    "Discovery and exploration": ("shop-discovery",),
    "First-time onboarding": ("studio-onboarding",),
    "Comparison and decision-making": ("ehr-comparison", "rail-comparison"),
    "Progressive disclosure": ("shop-disclosure",),
    "Information-dense workflows": ("ehr-density", "rail-density"),
    "Visual storytelling": ("shop-storytelling",),
    "Responsive adaptation": ("rail-responsive",),
    "Motion and spatial continuity": ("studio-motion",),
    "Accessible alternatives": ("ehr-accessibility", "studio-accessibility"),
    "Change and undo": ("ehr-change", "rail-change", "shop-change", "studio-change"),
    "Handoff": ("ehr-handoff", "rail-handoff", "shop-handoff", "studio-handoff"),
}


def _bookmark_rank(domain):
    # Shared fragments for missing lessons predate the current reading order.
    original = ("rail", "shop", "studio")
    return original.index(domain) if domain in original else len(original)


def _reserve_anchor(anchors, anchor, *, heading=False):
    if anchor in anchors:
        raise ValueError(f"duplicate anchor: {anchor}")
    anchors.add(anchor)
    if heading:
        _reserve_anchor(anchors, f"{anchor}-title")


# Scripts that a screen reader reads wrongly with an English voice, and the letters that only Vietnamese uses.
_FOREIGN = re.compile(r"[\u0370-\u1cff\u3040-\ud7ff\uf900-\ufaff\ufe70-\ufeff]+|(\w*[\u1ea0-\u1ef9]\w*)")


# The space between a number and the unit after it.
_UNIT_SPACE = re.compile(r"(?<=\d) (?=(?:CSS )?(?:px|ms|s|em|cm|m|km|mg|kg|mL|dB|LUFS|Hz|kHz|MB|am|pm)\b)|(?<=\d CSS) (?=px\b)")


def _unsplit(text):
    """Escape a sentence. Keep a code such as D-1042 or JP-KYO-0742 on one line, and a number with its unit."""
    return re.sub(r"\b(?:[A-Z]{1,3}-)+\d+\b", r'<span class="code">\g<0></span>', escape(_UNIT_SPACE.sub("\u00a0", text)))


def _prose(record, key):
    """One of an example's sentences, with its foreign words marked with the language of the drawing."""
    language = re.search(r'lang="(?!en)([\w-]+)"', str(record))

    def mark(match):
        if not language:
            raise ValueError(f"{key}: no drawing names the language of {match[0]}")
        return f'<span lang="{"vi" if match[1] else language[1]}">{match[0]}</span>'

    return _FOREIGN.sub(mark, _unsplit(record[key]))


_BLOCK_TAGS = (r"(?:div|svg|g|path|rect|circle|line|ellipse|polygon|polyline|defs|use|"
                r"table|thead|tbody|tr|td|th|ul|ol|li|p)")


def _compact(markup):
    """Leave the indentation of a drawing in its source. Collapse newlines only beside block or SVG tags,
    and strip SVG inter-tag whitespace outside <text>."""
    out = re.sub(r"\n\s+", "\n", markup)
    out = re.sub(rf"(</?{_BLOCK_TAGS}\b[^>]*>)\n(?=</?{_BLOCK_TAGS}\b)|(</{_BLOCK_TAGS}>)\n(?=<)",
                 lambda m: m[1] or m[2], out)
    # Collapse inter-tag whitespace inside <svg>...</svg> except inside <text>...</text>.
    def strip_svg_ws(match):
        parts = re.split(r"(<text\b[^>]*>.*?</text>)", match.group(0), flags=re.S)
        return "".join(part if i % 2 else re.sub(r">\s+<", "><", part) for i, part in enumerate(parts))
    return re.sub(r"<svg\b[^>]*>.*?</svg>", strip_svg_ws, out, flags=re.S)


def _compact_template(template):
    """Safely compact CSS comments/punctuation, full-line JS comments and indentation in the reader template."""
    def compact_style(match):
        css = re.sub(r"/\*(?!\s*MOTION_TOKENS\s*\*/).*?\*/", "", match.group(2), flags=re.S)
        css = re.sub(r"^\s+|\s+$", "", css, flags=re.M)
        css = re.sub(r"\n+", "", css)
        css = re.sub(r"\s*([{};,])\s*", r"\1", css)
        css = re.sub(r":\s+", ":", css)
        css = css.replace(";}", "}")
        return f"{match.group(1)}{css}{match.group(3)}"

    def compact_script(match):
        # Preserve the /* FONTS */ placeholder script verbatim (smoke_demos.py checks its exact wrapper).
        if "/* FONTS */" in match.group(2):
            return match.group(0)
        lines = []
        for raw in match.group(2).splitlines():
            s = raw.strip()
            if not s or s.startswith("//"):
                continue
            lines.append(s)
        return f"{match.group(1)}\n" + "\n".join(lines) + f"\n{match.group(3)}"

    out = re.sub(r"(<style\b[^>]*>)(.*?)(</style>)", compact_style, template, flags=re.S)
    out = re.sub(r"(<script\b[^>]*>)(.*?)(</script>)", compact_script, out, flags=re.S)
    # Strip leading indentation outside <pre> blocks.
    parts = re.split(r"(<pre\b[^>]*>.*?</pre>)", out, flags=re.S)
    for i in range(0, len(parts), 2):
        parts[i] = "\n".join(line.lstrip() for line in parts[i].splitlines() if line.strip())
    return "".join(parts)


def _compact_html(html):
    """Collapse inter-tag newlines outside <pre>, <script>, and <style>."""
    parts = re.split(r"(<(?:pre|script|style)\b[^>]*>.*?</(?:pre|script|style)>)", html, flags=re.S | re.I)
    return "".join(part if i % 2 else re.sub(r">\n+<", "><", part) for i, part in enumerate(parts))


# Each product book is a standalone page; keep each comfortably below 2 MiB.
_READER_LIMIT = 2 * 1024 * 1024


def _light(content, limit=_READER_LIMIT, name="examples.html"):
    size = len(content.encode())
    if size > limit:
        raise ValueError(f"{name} has {size:,} bytes, {size - limit:,} more than it may have ({limit:,}). "
                         "Shorten what the page repeats, or move a part of it to a page of its own.")
    return content


class _DefsExtractor(HTMLParser):
    """Extract top-level elements (with IDs) inside <defs> using exact character offsets."""

    def __init__(self, source):
        super().__init__()
        self._offsets = [0]
        for line in source.splitlines(keepends=True):
            self._offsets.append(self._offsets[-1] + len(line))
        self.items = []
        self._depth = 0
        self._cur_id = None
        self._cur_start = None
        self._source = source
        self.feed(source)
        self.close()

    def _pos(self):
        line, col = self.getpos()
        return self._offsets[line - 1] + col

    def handle_starttag(self, tag, attrs):
        if self._depth == 0:
            self._cur_id = dict(attrs).get("id")
            self._cur_start = self._pos()
        self._depth += 1

    def handle_startendtag(self, tag, attrs):
        if self._depth == 0:
            start = self._pos()
            end = self._source.index(">", start) + 1
            self.items.append((dict(attrs).get("id"), self._source[start:end]))

    def handle_endtag(self, tag):
        self._depth -= 1
        if self._depth == 0 and self._cur_start is not None:
            start_close = self._pos()
            end = self._source.index(">", start_close) + 1
            self.items.append((self._cur_id, self._source[self._cur_start:end]))
            self._cur_id = None
            self._cur_start = None


def _filter_defs(html, body_markup):
    """Keep only SVG <defs> entries transitively referenced by this product page."""
    sprite_re = re.compile(r'<svg width="0" height="0"[^>]*>\s*<defs>(.*?)</defs>\s*</svg>', re.S)
    match = sprite_re.search(html)
    if not match:
        return html
    defs_inner = match.group(1)
    items = _DefsExtractor(defs_inner).items
    by_id = {ident: markup for ident, markup in items if ident}
    wanted = re.findall(r'href="#([\w-]+)"|url\(#([\w-]+)\)', body_markup)
    queue = [a or b for a, b in wanted]
    kept = set()
    while queue:
        key = queue.pop()
        if key in kept or key not in by_id:
            continue
        kept.add(key)
        for a, b in re.findall(r'href="#([\w-]+)"|url\(#([\w-]+)\)', by_id[key]):
            queue.append(a or b)
    filtered = "".join(markup for ident, markup in items if ident in kept)
    if not filtered:
        return html[:match.start()] + html[match.end():]
    replacement = f'<svg width="0" height="0" aria-hidden="true" style="position:absolute"><defs>{filtered}</defs></svg>'
    return html[:match.start()] + replacement + html[match.end():]


def _filter_templates(html, domain):
    """Keep only the interactive demo templates used by this product page."""
    if domain != "ehr":
        html = re.sub(r'<template id="toolbar-demo">.*?</template>\s*', "", html, count=1, flags=re.S)
    motion_re = re.compile(r'(<template id="motion-demos">)(.*?)(</template>)', re.S)
    match = motion_re.search(html)
    if match:
        inner = match.group(2)
        kept = []
        div_re = re.compile(r'<div class="motion-demo" data-domain="([^"]+)">', re.S)
        # Split strictly by top-level motion-demo blocks using depth tracking.
        pos = 0
        while True:
            dm = div_re.search(inner, pos)
            if not dm:
                break
            start = dm.start()
            depth = 0
            for tag_m in re.finditer(r"<(/?)div\b[^>]*>", inner[start:]):
                depth += -1 if tag_m.group(1) else 1
                if depth == 0:
                    end = start + tag_m.end()
                    if dm.group(1) == domain:
                        kept.append(inner[start:end])
                    pos = end
                    break
            else:
                break
        html = html[:match.start()] + match.group(1) + "".join(kept) + match.group(3) + html[match.end():]
    return html


def _filled(content, where):
    if found := re.search(r"\{\w+\}", content):
        raise ValueError(f"{where}: unfilled placeholder {found[0]}")
    return content


class _Sample(HTMLParser):
    """Check the structure of one trusted illustration, not a sanitizer."""
    void = ("br", "hr", "wbr", "col")

    def __init__(self, markup, anchors=None):
        super().__init__()
        self.anchors = anchors
        self.stack = []
        self.languages = []
        self.content = False
        self.feed(markup)
        self.close()
        if self.stack:
            raise ValueError(f"unclosed <{self.stack[-1]}>")
        if not self.content:
            raise ValueError("empty illustration")

    def handle_starttag(self, tag, attrs):
        if tag in ("a", "button", "input", "select", "textarea", "details", "script", "style", "iframe") or any(
                name in ("tabindex", "contenteditable", "hidden") or name.startswith("on") for name, _ in attrs):
            raise ValueError("expected a static illustration without controls")
        attributes = dict(attrs)
        if len(attributes) != len(attrs):
            raise ValueError("duplicate attribute")
        if "id" in attributes:
            # Lesson artwork can name SVG paths or labels. Shared drawings cannot reuse an ID.
            anchor = attributes["id"]
            if self.anchors is None or not text(anchor) or re.search(r"\s", anchor):
                raise ValueError("unexpected illustration ID")
            _reserve_anchor(self.anchors, escape(anchor))
        if not self.stack:
            self.classes = (attributes.get("class") or "").split()
            if self.content or tag != "div" or "sample" not in self.classes:
                raise ValueError("expected a single <div class=\"sample ...\">")
        elif tag == "svg":
            self.content = True
        if tag not in self.void:
            self.stack.append(tag)
            self.languages.append(attributes.get("lang") or (self.languages[-1] if self.languages else None))
        return attributes

    def handle_startendtag(self, tag, attrs):
        if tag not in self.void and tag != "svg" and "svg" not in self.stack:
            raise ValueError(f"unexpected self-closing <{tag}>")
        super().handle_startendtag(tag, attrs)

    def handle_endtag(self, tag):
        if tag in self.void:
            return
        if not self.stack or self.stack.pop() != tag:
            raise ValueError(f"unexpected </{tag}>")
        self.languages.pop()
        if not self.stack and not self.content:
            raise ValueError("empty illustration")

    def handle_data(self, data):
        if data.strip():
            if not self.stack:
                raise ValueError("text outside the sample")
            if (found := _FOREIGN.search(data)) and not self.languages[-1]:
                raise ValueError(f"foreign text without lang: {found[0]}")
            self.content = True


class _GuideSample(_Sample):
    """Static UI artwork. A screen's two sides share markup, so its CSS cues are mandatory."""
    hooks = {"group", "part", "alternative", "editorial", "inset", "status", "compact-view",
             "update", "distraction", "overview", "candidate"}

    def __init__(self, markup, topic=None):
        self.topic = topic
        if topic:
            self.nodes = defaultdict(list)
            self.parents = []
        super().__init__(markup)
        if set(self.classes) != {"sample", "ui"}:
            raise ValueError('expected a <div class="sample ui">')
        if topic:
            self._check_cues(topic)

    def handle_starttag(self, tag, attrs):
        attributes = super().handle_starttag(tag, attrs)
        if not self.topic or tag in self.void:
            return
        classes = set((attributes.get("class") or "").split())
        if len(classes & self.hooks) > 1 or len(classes & {"ui-action", "ui-secondary", "ui-tag"}) > 1:
            raise ValueError("conflicting screen cues on one element")
        if tag == "tr" and "tbody" in self.stack:
            classes.add("<tr>")
        # Index actual elements, not mentions in comments, attributes or prose.
        children = Counter()
        for name in classes:
            self.nodes[name].append((classes, children))
        for parent in self.parents:
            parent.update(classes)
        self.parents.append(children)

    def handle_endtag(self, tag):
        super().handle_endtag(tag)
        if self.topic and tag not in self.void:
            self.parents.pop()

    def handle_data(self, data):
        super().handle_data(data)
        if self.topic and data.strip():
            for parent in self.parents:
                parent["text"] += 1

    def _check_cues(self, topic):
        extra = self.nodes.keys() & self.hooks

        def need(name, count=1, *, exact=False, also=None, contains=None):
            extra.discard(name)
            nodes = self.nodes[name]
            if len(nodes) < count or (exact and len(nodes) != count):
                raise ValueError(f"expected {'exactly' if exact else 'at least'} {count} .{name}")
            for classes, children in nodes:
                if not children["text"] or (also and also not in classes):
                    raise ValueError(f"expected text in .{name}" + (f".{also}" if also else ""))
                if contains:
                    for child, minimum in contains.items():
                        if children[child] < minimum:
                            raise ValueError(f".{name} needs at least {minimum} {child} inside")

        if topic == "economy":
            need("group", 2, contains={"part": 1})
            need("part", 2)
        elif topic == "hierarchy":
            need("ui-action", exact=True)
            need("alternative", 2, also="ui-secondary")
        elif topic == "unity":
            need("ui-title", 3)
            for name in ("editorial", "inset"):
                need(name, exact=True, contains={"ui-title": 1})
        elif topic == "semantics":
            need("status", also="ui-tag")
            need("ui-action", exact=True)
        elif topic == "variation":
            need("ui-action", 2, exact=True)
            need("ui-secondary", 2)
            need("compact-view", exact=True)
            narrow = self.nodes["compact-view"][0][1]
            for command in ("ui-action", "ui-secondary"):
                if not 0 < narrow[command] < len(self.nodes[command]):
                    raise ValueError(f"expected .{command} both inside and outside .compact-view")
        elif topic == "restraint":
            need("update", exact=True, also="ui-panel")
            need("distraction", 2)
        elif topic == "density":
            need("overview")
            need("ui-table", contains={"<tr>": 4, "ui-num": 4})
        elif topic == "comparison":
            need("candidate", exact=True, contains={"ui-row": 2})
            if not any("candidate" not in classes and children["ui-line"] >= 2
                       for classes, children in self.nodes["ui-stack"]):
                raise ValueError("expected a separate .ui-stack with at least two .ui-line rows")
        else:
            raise ValueError(f"no screen cues defined for {topic}")
        if extra:
            raise ValueError(f"unexpected screen cues: {', '.join(sorted(extra))}")


def _example_fields(record, fields, label, groups=()):
    if not isinstance(record, dict):
        raise ValueError(f"{label}: expected a mapping")
    for key in fields:
        if not text(record.get(key)):
            raise ValueError(f"{label}: expected nonempty text for {key}")
    for key in record.keys() - (*fields, *groups):
        raise ValueError(f"{label}: unknown field {key!r}")


def _example_records(path, kind):
    errors = []
    records = index(load(path), kind, errors)
    if errors:
        raise ValueError("\n  ".join(errors))
    return records


def _cases(record):
    return chain((record,), record.get("variants", ()))


def _load_examples(directory, live):
    examples, highlights = {}, {}
    fields = ("title", "lead", "do", "why", "avoid", "risk")
    for path in sorted(directory.glob("*.yaml")):
        for rid, record in _example_records(path, f"{path.name} example").items():
            label = f"{path.name}: {rid}"
            if rid not in live:
                raise ValueError(f"{label}: unknown or unadopted rule")
            if rid in examples:
                raise ValueError(f"{label}: duplicate example")
            _example_fields(record, ("id", *fields), label, ("variants",))
            if "variants" in record:
                variants = record["variants"]
                if not isinstance(variants, list) or not variants:
                    raise ValueError(f"{label} variants: expected a nonempty list")
                keys = set()
                for i, variant in enumerate(variants, 1):
                    where = f"{label} variant {i}"
                    _example_fields(variant, ("key", *fields), where)
                    key = variant["key"]
                    if not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", key) or key == "title" or key.endswith("-title"):
                        raise ValueError(f"{where}: invalid variant key {key!r}")
                    if key in keys:
                        raise ValueError(f"{where}: duplicate variant key {key!r}")
                    keys.add(key)
            if path.name == "highlights.yaml":
                element = live[rid]["elements"][0]
                if element in highlights:
                    raise ValueError(f"{label}: duplicate highlight for {element}")
                highlights[element] = rid
            examples[rid] = record
    return examples, highlights


def _example_sets(directory, live, elements, anchors, by_rule=None, *, strict_universal=False):
    sets, highlights = {}, {}
    for domain in EXAMPLE_DOMAINS:
        source = directory if domain == "rail" else directory / domain
        try:
            sets[domain], highlights[domain] = _load_examples(source, live)
        except (OSError, yaml.YAMLError, ValueError) as exc:
            raise ValueError(f"{domain}: {exc}") from exc
        for eid in elements:
            _reserve_anchor(anchors, _example_anchor(domain, eid))  # chapter shortcuts

    missing = set(live)
    missing.difference_update(*sets.values())
    if missing:
        raise ValueError("adopted rules missing an example: " + ", ".join(sorted(missing)))

    if strict_universal and by_rule is not None:
        incomplete = []
        for rid in sorted(live):
            if rid in by_rule and by_rule[rid].get("when") is None:
                absent = [dom for dom in EXAMPLE_DOMAINS if rid not in sets[dom]]
                if absent:
                    incomplete.append(f"{rid} (missing {', '.join(absent)})")
        if incomplete:
            raise ValueError("universal rules missing 4-product illustrations: " + "; ".join(incomplete))

    # Compare only applications of the same rule, including its primary in every product.
    for rid in live:
        titles, pairs = {}, {}
        for domain, records in sets.items():
            if rid not in records:
                _reserve_anchor(anchors, _example_anchor(domain, rid))  # old product fragment
                continue
            for case in _cases(records[rid]):
                key = case.get("key")
                label = f"{domain}: {rid}" + (f" variant {key}" if key else "")
                _reserve_anchor(anchors, _example_anchor(domain, rid, key), heading=True)
                for side in ("do", "avoid"):
                    try:
                        _Sample(case[side], anchors)
                    except (ValueError, AssertionError) as exc:
                        raise ValueError(f"{label} {side}: {exc}") from exc
                pair = tuple(sorted("".join(case[side].split()) for side in ("do", "avoid")))
                if pair[0] == pair[1]:
                    raise ValueError(f"{label}: identical Do and Avoid illustrations")
                if pair in pairs:
                    raise ValueError(f"{label}: duplicate Do and Avoid pair from {pairs[pair]}")
                pairs[pair] = label
                title = " ".join(case["title"].casefold().split())
                if title in titles:
                    raise ValueError(f"{label}: duplicate title from {titles[title]}")
                titles[title] = label
    return sets, highlights


# Only the named articles continue a review. A variant or legacy fragment is not a new task.
_CONTINUATIONS = {
    anchor: (target, label)
    for articles, target, label in (
        (("ehr-color-contrast",), "#ehr-screen-economy", "Chart review: tell the two Mira Bell charts apart"),
        (("ehr-screen-economy",), "#ehr-journey", "Chart review: recover after opening the wrong chart"),
        (("ehr-journey",), "ehr.html", "Chart review: match D-1042 and save one note in the Medical EHR simulation"),
        (("color-contrast",), "#screen-economy", "Ticket review: find seats 8A and 8B on the full screen"),
        (("screen-economy",), "#journey", "Ticket review: follow both seats through a disconnect"),
        (("journey", "state-input-preservation", "state-offline"), "rail.html",
         "Ticket review: book seats 8A and 8B in the Rail simulation"),
        (("ehr-state-direct-links", "ehr-state-consequences", "state-direct-links", "state-consequences", "journey-density"), "ehr.html",
         "Medical EHR: match the chart before saving a note"),
        (("shop-color-contrast",), "#shop-screen-economy", "Shop review: check contrast and visual clutter across the checkout"),
        (("shop-screen-economy",), "#shop-journey", "Shop review: recover when a payment reply never arrives"),
        (("shop-journey", "shop-state-duplicate-submission", "state-duplicate-submission"), "shop.html",
         "Try recovering a shop payment"),
        (("studio-color-contrast",), "#studio-screen-economy", "Studio review: check contrast and visual economy on the mix screen"),
        (("studio-screen-economy",), "#studio-journey", "Studio review: finish the export when the reverb plugin fails"),
        (("studio-journey", "studio-state-progressive-failure"), "studio.html", "Try recovering a studio export"),
    )
    for anchor in articles
}


def _continuation(anchor):
    step = _CONTINUATIONS.get(anchor)
    if not step:
        return ""
    target, label = step
    page, separator, fragment = target.partition("#")
    if page:
        target = f"../examples/{page}?from={anchor}{separator}{fragment}"
    kind = "try-demo" if page else "follow"
    return f'\n<a class="{kind}" href="{escape(target)}">{escape(label)}</a>'


def _example_pair(record, do, avoid):
    return f"""<div class="pair">
<figure class="do"><div class="scene"><span class="verdict">Do</span>{_compact(do)}</div><figcaption>{_prose(record, "why")}</figcaption></figure>
<figure class="avoid"><div class="scene"><span class="verdict">Avoid</span>{_compact(avoid)}</div><figcaption>{_prose(record, "risk")}</figcaption></figure>
</div>"""


def _screen(record, domain, topic, section):
    _example_fields(record, ("id", "title", "lead", "sample", "why", "risk", "check"), topic)
    label, rule_ids = SCREEN_TOPICS[topic]
    if len(rule_ids) != 2 or rule_ids[0] == rule_ids[1]:
        raise ValueError(f"{topic}: expected two distinct related rules")
    sample = record["sample"]
    try:
        _GuideSample(sample, topic)
    except (ValueError, AssertionError) as exc:
        raise ValueError(f"{topic} sample: {exc}") from exc
    anchor, related = section(domain, f"screen-{topic}", record["title"], "Whole screens")
    place = f"{list(SCREEN_TOPICS).index(topic) + 1} of {len(SCREEN_TOPICS)}"
    return anchor, f"""<section class="screen" id="{anchor}" data-domain="{domain}" data-screen="{escape(topic)}" data-kicker="Whole screens" data-products="{" ".join(EXAMPLE_DOMAINS)}" data-place="{place}" aria-labelledby="{anchor}-title">
<span class="kicker">Whole screens · <span class="product">{escape(EXAMPLE_DOMAINS[domain])}</span> · <span class="topic">{escape(label)}</span></span>
<h2 id="{anchor}-title" tabindex="-1">{escape(record["title"])}</h2>
<p class="site-lead">{_prose(record, "lead")}</p>
{_example_pair(record, sample, sample)}
<p class="screen-check"><strong>How to test:</strong> {_prose(record, "check")}</p>
<details class="screen-source site-note">
<summary>Related rules and principles</summary>
{related(rule_ids)}
</details>{_continuation(anchor)}
</section>"""


def _journey(record, stem, challenge, products, place, live, section):
    domain, separator, kind = stem.partition("-")
    if domain not in EXAMPLE_DOMAINS:
        raise ValueError(f"unknown journey domain: {domain}")
    fields = ("title", "lead", "risk", "question", "choice", "check")
    _example_fields(record, fields, "journey", ("steps", "options"))

    def render_cards(group, labels):
        cards = record.get(group)
        if not isinstance(cards, list) or len(cards) != len(labels):
            raise ValueError(f"{group}: expected {len(labels)} cards")
        seen, figures = set(), []
        for label, card in zip(labels, cards):
            where = f"{group} {label}"
            _example_fields(card, ("title", "sample", "why", "rule"), where)
            rid = card["rule"]
            if rid not in live:
                raise ValueError(f"{where}: unknown or unadopted rule {rid}")
            if rid in seen:
                raise ValueError(f"{where}: duplicate rule {rid}")
            seen.add(rid)
            level = live[rid]["level"]
            if group == "options" and level != "should":
                raise ValueError(f"{where}: expected a should rule, got {rid}")
            try:
                _GuideSample(card["sample"])
            except (ValueError, AssertionError) as exc:
                raise ValueError(f"{where} sample: {exc}") from exc
            title = escape(card["title"])
            heading = "h3" if group == "steps" else "h4"  # The options have a heading of their own.
            figures.append(f"""<figure>
<{heading}><span>{label}</span> {title}</{heading}>
{_compact(card["sample"])}
<figcaption><span>{_prose(card, "why")}</span>
<details class="journey-source">
<summary aria-label="Related rule and principles: {label} {title}">Related rule and principles</summary>
{related((rid,))}
</details></figcaption>
</figure>""")
        if group == "steps" and not any(live[rid]["level"] == "must" for rid in seen):
            raise ValueError("steps: expected at least one must rule")
        if len({"".join(card["sample"].split()) for card in cards}) != len(cards):
            raise ValueError(f"{group}: identical illustrations")
        return "\n".join(figures)

    anchor, related = section(domain, f"journey{separator}{kind}", record["title"], "Journeys")
    title = escape(record["title"])
    return domain, anchor, f"""<section class="journey" id="{anchor}" data-domain="{domain}" data-kicker="Journeys" data-products="{" ".join(products)}" data-place="{place}" aria-labelledby="{anchor}-title">
<span class="kicker">Journeys · <span class="product">{escape(EXAMPLE_DOMAINS[domain])}</span> · <span class="topic">{escape(challenge)}</span></span>
<h2 id="{anchor}-title" tabindex="-1">{title}</h2>
<p class="site-lead">{_prose(record, "lead")}</p>
<div class="journey-steps">
{render_cards("steps", ("01", "02", "03"))}
</div>
<p class="journey-risk"><strong>What can break:</strong> {_prose(record, "risk")}</p>
<h3>Optional tactics: {escape(record["question"])}</h3>
<div class="journey-options">
{render_cards("options", ("A", "B"))}
</div>
<p class="journey-choice"><strong>Starting choice:</strong> {_prose(record, "choice")}</p>
<p class="journey-check"><strong>How to test:</strong> {_prose(record, "check")}</p>{_continuation(anchor)}
</section>"""


def _check_guide_files(directory, stems):
    files = set()
    for stem in stems:
        name = f"{stem}.yaml"
        if name in files:
            raise ValueError(f"{directory / name}: duplicate illustration file")
        files.add(name)
    for path in directory.glob("*"):
        if path.suffix.lower() in (".yaml", ".yml") and path.name not in files:
            raise ValueError(f"{path}: unexpected illustration file")


def _intent_check(entry):
    return f'<p class="intent-check"><strong>Intent check:</strong> {_unsplit(entry["intent_guidance"])}</p>'


def _guide_levels(directory, live, principles, descriptions, examples, fallbacks, anchors):
    applications = defaultdict(lambda: defaultdict(dict))
    screens_by, journeys_by = defaultdict(list), defaultdict(list)
    screens_by_html, journeys_by_html = defaultdict(list), defaultdict(list)

    def section(domain, key, title, group):
        anchor = _example_anchor(domain, key)
        _reserve_anchor(anchors, anchor, heading=True)

        def related(rule_ids):
            items, questions = [], {}
            for rid in rule_ids:
                if rid not in live:
                    raise ValueError(f"unknown or unadopted rule {rid}")
                rule, entry = live[rid], descriptions[rid]
                target = domain if rid in examples[domain] else fallbacks[rid]
                fallback = "" if target == domain else f" · {escape(EXAMPLE_DOMAINS[target])} example"
                href = _example_href(_example_anchor(target, rid), current_domain=domain)
                items.append(f'<p><a class="journey-rule" href="{href}">{escape(rule["title"])}</a> '
                             f'{escape(_scoped_level(entry))}{fallback}</p>')
                items.append(_intent_check(entry))
                # A journey can use the same rule in a step and an optional tactic.
                applications[target, rid][group][anchor] = (domain, title)
                for pid in rule["principles"]:
                    questions[pid] = principles[pid]
            for pid, principle in questions.items():
                items.append(f'<p><a class="principle" href="references.html#principle-{quote(pid, safe="")}">'
                             f'{escape(principle["name"])}</a> {escape(principle["definition"])}</p>')
            return "\n".join(items)

        return anchor, related

    seen = {}

    def distinct(samples, label):
        key = tuple("".join(sample.split()) for sample in samples)
        if key in seen:
            raise ValueError(f"{label}: duplicate illustrations from {seen[key]}")
        seen[key] = label

    screens = []
    _check_guide_files(directory / "screens", EXAMPLE_DOMAINS)
    for domain in EXAMPLE_DOMAINS:
        path = directory / "screens" / f"{domain}.yaml"
        try:
            records = _example_records(path, "screen")
            if extra := records.keys() - SCREEN_TOPICS.keys():
                raise ValueError("unknown screens: " + ", ".join(sorted(extra)))
            if missing := SCREEN_TOPICS.keys() - records.keys():
                raise ValueError("missing screens: " + ", ".join(sorted(missing)))
            for topic in SCREEN_TOPICS:
                record = records[topic]
                anchor, screen = _screen(record, domain, topic, section)
                distinct((record["sample"],), f"{domain} {topic}")
                screens.append(screen)
                screens_by[domain].append(anchor)
                screens_by_html[domain].append(screen)
        except (OSError, yaml.YAMLError, ValueError) as exc:
            raise ValueError(f"{path}: {exc}") from exc

    _check_guide_files(directory / "journeys", chain.from_iterable(JOURNEY_CHALLENGES.values()))
    journeys, titles = [], set()
    products, own = defaultdict(list), defaultdict(list)
    for stem in chain.from_iterable(JOURNEY_CHALLENGES.values()):
        domain, _, kind = stem.partition("-")
        products[kind].append(domain)
        own[domain].append(stem)
    for challenge, stems in JOURNEY_CHALLENGES.items():
        if not stems:
            raise ValueError(f"{challenge}: missing journeys")
        for stem in stems:
            path = directory / "journeys" / f"{stem}.yaml"
            try:
                record = load(path)
                domain, _, kind = stem.partition("-")
                place = f"{own[domain].index(stem) + 1} of {len(own[domain])}"
                domain, anchor, story = _journey(record, stem, challenge, products[kind], place, live, section)
                title = " ".join(record["title"].casefold().split())
                if title in titles:
                    raise ValueError(f"duplicate journey title: {title}")
                titles.add(title)
                distinct((card["sample"] for group in ("steps", "options") for card in record[group]), path.name)
                journeys.append(story)
                journeys_by[domain].append((anchor, record, challenge))
                journeys_by_html[domain].append(story)
            except (OSError, yaml.YAMLError, ValueError) as exc:
                raise ValueError(f"{path}: {exc}") from exc
    return ("\n".join(screens), "\n".join(journeys), applications,
            screens_by, journeys_by, screens_by_html, journeys_by_html)


def _example_lean(proof_lines):
    # Link by theorem name so a saved fragment survives edits above the declaration.
    # Omit comments, elaboration tests, private helpers and proof tactic scripts so the reader stays under 4 MiB.
    source = (ROOT / "Foliopsy.lean").read_text(encoding="utf-8")
    lines = formal.theorem_lines(source)
    if proof_lines is not None and proof_lines != lines:
        raise ValueError("Foliopsy.lean: theorem locations changed during the build")
    out, skip_indent, in_block_comment = [], False, False
    for idx, raw in enumerate(source.splitlines(), 1):
        stripped = raw.strip()
        if in_block_comment:
            if "-/" in stripped:
                in_block_comment = False
            continue
        if stripped.startswith("/-"):
            if "-/" not in stripped[2:]:
                in_block_comment = True
            continue
        is_top = bool(raw) and not raw[0].isspace()
        if is_top:
            skip_indent = False
            if (not stripped or stripped.startswith("--") or stripped.startswith("example")
                    or stripped.startswith("private ") or stripped.startswith("run_cmd")
                    or stripped.startswith("import ") or stripped.startswith("open ")
                    or stripped.startswith("variable ")
                    or stripped in ("section", "end", "namespace Foliopsy", "end Foliopsy")):
                if stripped.startswith(("example", "private ")):
                    skip_indent = True
                continue
            line_html = escape(raw, quote=False)
            if re.search(r":=\s*by\b", raw):
                line_html = re.sub(r":=\s*by\b.*$", ":= by …", line_html)
                skip_indent = True
            elif stripped.startswith(("def ", "noncomputable def ")) and ":=" in raw:
                line_html = re.sub(r":=.*$", ":= …", line_html)
                skip_indent = True
            match = re.match(r"^theorem\s+([a-z][a-z0-9_]*)\b", raw)
            if match and match.group(1) in lines:
                name = match.group(1)
                line_html = (f'<span id="lean-{name}" tabindex="-1" data-location="Foliopsy.lean:{idx}">'
                             f'{line_html}</span>')
            out.append(line_html)
        else:
            if skip_indent or not stripped or stripped.startswith("--"):
                continue
            if re.search(r":=\s*by\b", raw):
                out.append(re.sub(r":=\s*by\b.*$", ":= by …", escape(raw, quote=False)))
                skip_indent = True
            else:
                out.append(escape(raw, quote=False))
    return lines, ('<article class="reference lean"><pre><code>'
                   + "\n".join(out) + "</code></pre></article>")


_MODEL_LIMIT = "Lean does not verify the product, the observations or the Python checks."


def _model_fields(entry, *, markdown=False):
    model = entry["model"]
    yield "Model conclusion", model["claim"]
    via = model["via"]
    if via in _MODEL_INPUTS:
        yield "Input", _MODEL_INPUTS[via]
    else:
        route = f"`{via}`" if markdown else via
        yield "Input", f"{route} trace: plan and observations"
    yield "Assumptions", model["assumes"]
    if computed := model.get("computed"):
        yield "Computed by Python", computed
    yield "Still to observe", model["open"]


def _theorem_heading(dependencies):
    return "Lean not checked in this build." if dependencies is None else "Proved in Lean:"


def _model_theorems(entry, dependencies, source):
    for name in entry["proofs"]:
        support = ""
        if dependencies is not None:
            links = ", ".join(map(source, dependencies[name]))
            support = "Supporting lemmas: " + (links or "none in the public index.")
        yield source(name), support


def _model_html(entry, proof_lines, dependencies):
    def source(name):
        return (f"{_reference_link('lean', name, name)} "
                f'<span>Foliopsy.lean:{proof_lines[name]}</span>')

    parts = [f"<p><strong>{label}:</strong> {_unsplit(value)}</p>" for label, value in _model_fields(entry)]
    heading = ("Lean, a program that checks proofs, didn’t run in this build." if dependencies is None else
               "Proved in Lean, a program that checks proofs:")
    parts.append(f"<p><strong>{heading}</strong></p>")
    for name, (conclusion, support) in zip(entry["proofs"], _model_theorems(entry, dependencies, source)):
        support = f' <span class="support">{support}</span>' if dependencies and dependencies[name] else ""
        parts.append(f'<p class="theorem">{conclusion}{support}</p>')
    parts.append(f"<p>{_MODEL_LIMIT}</p>")
    return "\n".join(parts)


# What the words that name a rule's basis mean. rulebook.local_note explains the other two.
_BASIS_MEANINGS = {
    "Study": "observations from research",
    "Derivation": "follows from stated assumptions",
    "Standard": "a specification or law",
    "Heuristic": "practical guidance",
    "Unverified": "a citation nobody has confirmed yet, so it doesn’t count",
}
# Names and abbreviations in a rule or its test that a reader can't be expected to know.
_TERMS = {
    "size_px": "the text’s font size in CSS px",
    "size_sans": "the font size of the ordinary text",
    "size_mono": "the font size of the fixed-width text",
    "degrees_per_css_px": "how much of the field of view one CSS px covers at the viewing distance, in degrees",
    "x_height": "the height of a lowercase x divided by the font size",
    "x_height_sans": "the height of a lowercase x in the ordinary typeface, divided by its font size",
    "x_height_mono": "the same for the fixed-width typeface",
    "cap_height": "the height of a capital letter divided by the font size",
    "stem_ratio": "the width of a letter’s main stroke divided by the font size",
    "dpr": "device pixel ratio, the number of screen pixels along one CSS px",
    "nodes_active": "the boxes being moved or selected",
    "profile": "the list of a product’s own sizes, colours and timings, here our desktop example",
    "refresh_hz": "how many times a second the screen redraws",
    "ASCII": "the basic keyboard characters, without accents or curly quotes",
    "CAPTCHA": "a puzzle meant to tell people from software",
    "CIELAB": "a colour model in which equal distances look about equally different",
    "OKLab": "a colour model in which equal distances look about equally different",
    "OKLCH": "a colour model that gives lightness, strength and hue",
    "CSS px": "the unit web pages are measured in, whatever the screen’s density",
    "DOM": "the browser’s list of a page’s elements",
    "GDPR": "the EU’s data protection law",
    "IME": "input method editor, for typing scripts with more characters than keys",
    "LTR": "left to right",
    "RTL": "right to left",
    "UI": "user interface",
    "W3C WAI": "the web standards body’s accessibility group",
    "WCAG": "the Web Content Accessibility Guidelines",
}


def _example_terms(prose):
    """Say what the unusual words in this rule and its test mean, beside them."""
    found = [f"<strong>{term}</strong>: {meaning}" for term, meaning in _TERMS.items()
             if re.search(rf"(?<!\w){term}s?(?!\w)", prose)]
    return f'\n<p class="terms site-note">{"; ".join(found)}.</p>' if found else ""


def _example_basis(rule, entry, checks, principles, proof_lines, dependencies, applications):
    """The rule itself, its test, its sources and where to see it applied. The page holds this once for each rule."""
    rid, check = escape(entry["id"]), rule["check"]
    method = checks[check]["name"]
    test = render(entry["verification"])
    verification = _reference_link("check", check, method) + _unsplit(test.removeprefix(method))
    words = f"{entry['requirement']} {test}"
    # The details, or captions that quote the profile's numbers, can be the only place that mentions it.
    if "params" in rule or "profile" in f"{entry['remedy']} {entry.get('model')}":
        words += " profile"
    questions = ", ".join(_reference_link("principle", pid, principles[pid]["name"]) for pid in rule["principles"])
    parts = [f"""<div class="rule-details" id="basis-{rid}">
<p class="rule-statement">{_unsplit(entry["requirement"])}</p>
<p class="rule-goal"><strong>Goal:</strong> {_unsplit(entry["rationale"])}</p>
<p class="verification"><strong>How to test:</strong> {verification}</p>{_example_terms(words)}
{_intent_check(entry)}
<details class="basis">
<summary>Fix, reasons and sources</summary>
<p><strong>One way to fix it:</strong> {_unsplit(entry["remedy"])}</p>
<p class="rule-principles"><strong>Principles:</strong> {questions}</p>
<p><button class="rule" type="button" data-rule="{rid}">{rid}</button> <span class="source-kind site-kicker">{escape(entry["basis"])}</span></p>"""]
    if "tier_label" in entry:
        parts.append(f'<p class="rule-tier"><strong>Tier:</strong> {escape(entry["tier_label"])}</p>')
    if "axiom_label" in entry:
        parts.append(f'<p class="rule-axiom"><strong>Axiom:</strong> {escape(entry["axiom_label"])}</p>')
    notes = [f"{kind}: {_BASIS_MEANINGS[kind]}." for kind in entry["basis"].split(" + ") if kind in _BASIS_MEANINGS]
    if note := local_note(rule):
        notes.append(note)
    if notes:
        parts.append(f"<p>{escape(' '.join(notes))}</p>")
    if entry["evidence"]:
        parts.append(_example_citations(entry["evidence"], "Rule sources"))
    if "model" in entry:
        parts.append(f'<div class="model">\n{_model_html(entry, proof_lines, dependencies)}\n</div>')
    parts.append(f"</details>{applications}\n</div>")
    return "\n".join(parts)


def _example_motion_css(reference_profile):
    try:
        motion = motion_tokens(reference_profile)
        declarations = []
        for scale, name, unit in (("duration_ms", "quick", "ms"), ("easing", "enter", ""), ("easing", "exit", "")):
            if name not in motion[scale]:
                raise UnknownInput(f"missing motion.{scale}.{name}")
            declarations.append(f"--motion-{name}: {motion[scale][name]}{unit};")
    except UnknownInput as exc:
        raise ValueError(f"profiles/default.yaml: {exc}") from exc
    return "\n    ".join(declarations)


def _variant_nav(cases, index):
    if len(cases) == 1:
        return ""
    # Keep even long runs compact: adjacent examples and both ends.
    last = len(cases) - 1
    links = ['<nav class="variants" aria-label="Examples for this rule"><span>Example</span>']
    visible = range(len(cases)) if last < 5 else sorted({0, max(0, index - 1), index, min(last, index + 1), last})
    previous = -1
    for i in visible:
        if i > previous + 1:
            links.append('<span aria-hidden="true">…</span>')
        anchor, case = cases[i]
        current = ' aria-current="page"' if i == index else ""
        links.append(f'<a href="#{anchor}" aria-label="{i + 1}. {escape(case["title"])}"{current}>{i + 1}</a>')
        previous = i
    return "".join(links) + "</nav>\n"


def _applications(rid, examples, applications, *, current_domain=None):
    """Every place that shows the rule. The reader leaves out what its product switcher already offers or another product uses."""
    def link(kind, target, anchor, product, title):
        href = _example_href(anchor, current_domain=current_domain)
        return f'<a data-{kind}="{target}" href="{href}">{escape(EXAMPLE_DOMAINS[product])} · {escape(title)}</a>'

    def block(name, group, links):
        return f'<div class="{name}"><h3>{group}</h3>\n' + "\n".join(links) + "\n</div>"

    parts = []
    cases = [link("domain", product, _example_anchor(product, rid, case.get("key")), product, case["title"])
             for product, records in examples.items() if rid in records for case in _cases(records[rid])]
    if len(cases) > 1:
        parts.append(block("other-products", "Examples for this rule", cases))
    groups = defaultdict(list)
    for target in examples:
        for group, entries in applications.get((target, rid), {}).items():
            groups[group].extend(link("for", target, anchor, *entry) for anchor, entry in entries.items())
    parts.extend(block("wider", group, links) for group, links in groups.items())
    if not parts:
        return ""
    return ('\n<nav class="applications" aria-label="See this rule in context">\n'
            + "\n".join(parts) + "\n</nav>")


def _rule_basis_js(live, descriptions, checks, proof_lines, dependencies, examples, applications,
                   order_keys, fallback_map):
    """Emit compact shared rule-details payload for offline hydration across per-product pages."""
    domain_idx = {key: i for i, key in enumerate(EXAMPLE_DOMAINS)}
    used_checks, used_proofs, verify_ids = set(), set(), set()
    rules_payload = {}
    for rid in order_keys:
        rule, entry = live[rid], descriptions[rid]
        cid = rule["check"]
        used_checks.add(cid)
        test = render(entry["verification"])
        vt = test.removeprefix(checks[cid]["name"])
        words = f"{entry['requirement']} {test}"
        if "params" in rule or "profile" in f"{entry['remedy']} {entry.get('model')}":
            words += " profile"
        tm = [term for term in _TERMS if re.search(rf"(?<!\w){term}s?(?!\w)", words)]
        for ev in entry["evidence"]:
            if "verify" in ev:
                verify_ids.add(ev["id"])
        rec = {
            "g": entry["rationale"],
            "ck": cid,
            "vt": vt,
            "ig": entry["intent_guidance"],
            "rm": entry["remedy"],
        }
        if tm:
            rec["tm"] = tm
        if note := local_note(rule):
            rec["nt"] = note
        if "model" in entry:
            model = entry["model"]
            proofs = []
            for name in entry["proofs"]:
                used_proofs.add(name)
                deps = list(dependencies[name]) if dependencies is not None else []
                for dep in deps:
                    used_proofs.add(dep)
                proofs.append([name, deps])
            rec["m"] = [
                model["via"],
                model["claim"],
                model["assumes"],
                model["open"],
                model.get("computed", ""),
                proofs,
            ]
        groups = defaultdict(list)
        for target in examples:
            for group, entries in applications.get((target, rid), {}).items():
                for anchor, (prod, title) in entries.items():
                    groups[group].append([domain_idx[target], anchor, domain_idx[prod], title])
        if groups:
            rec["ap"] = [[group, items] for group, items in groups.items()]
        rules_payload[rid] = rec

    payload = {
        "checks": {cid: checks[cid]["name"] for cid in sorted(used_checks)},
        "proof_lines": {name: proof_lines[name] for name in sorted(used_proofs)},
        "lean_checked": dependencies is not None,
        "tiers": TIERS,
        "axioms": AXIOMS,
        "basis_meanings": _BASIS_MEANINGS,
        "terms": _TERMS,
        "model_inputs": _MODEL_INPUTS,
        "model_limit": _MODEL_LIMIT,
        "verify_ids": sorted(verify_ids),
        "fallbacks": fallback_map,
        "rules": rules_payload,
    }
    encoded = json.dumps(payload, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")
    return f"window.FoliopsyRuleBasis = {encoded};\n"


def view_examples(template, domain, motion_css, first_screen, domains, screens, journeys, lessons):
    slots = {
        "<!-- PAGE_DOMAIN -->": domain,
        "/* MOTION_TOKENS */": motion_css,
        "/* FONTS */": (ROOT / "fonts" / "roboto.js").read_text(encoding="utf-8"),
        "/* BADGE_LABELS */": json.dumps([TIERS, AXIOMS], ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/"),
        "#FIRST_SCREEN": f"#{_example_anchor(domain, first_screen)}",
        "<!-- DOMAINS -->": "\n        ".join(domains),
        "<!-- SCREENS -->": screens,
        "<!-- JOURNEYS -->": journeys,
        "<!-- LESSONS -->": "\n".join(lessons),
    }
    template = _compact_template(template)
    for token in slots:
        if template.count(token) != 1:
            raise ValueError(f"examples.html: expected exactly one {token}")
    # Only substitute in the template, never in the inserted lessons or source text.
    out = re.sub("|".join(map(re.escape, slots)), lambda match: slots[match[0]], template)
    out = _filter_templates(out, domain)
    body_markup = screens + "\n" + journeys + "\n" + "\n".join(lessons)
    out = _filter_defs(out, body_markup)
    return _compact_html(out)


_PRIORITY_CODES = {
    "safety": "s",
    "access": "a",
    "task": "t",
    "clarity": "c",
    "consistency": "n",
    "expression": "e",
}


class _PlainTextExtractor(HTMLParser):
    def __init__(self):
        super().__init__()
        self._parts = []

    def handle_starttag(self, tag, attrs):
        if tag == "svg":
            attr_map = dict(attrs)
            if attr_map.get("role") == "img" and attr_map.get("aria-label"):
                self._parts.append(attr_map["aria-label"])

    def handle_startendtag(self, tag, attrs):
        self.handle_starttag(tag, attrs)

    def handle_data(self, data):
        text_val = data.strip()
        if text_val:
            self._parts.append(text_val)

    def text(self):
        return " ".join(self._parts)


_SEARCH_FILLERS = frozenset((
    "a an and are at be by can cant could do does dont for from here how i im in is it its me my of on or our "
    "should so that the they this to too many was we what when where which why will with you your"
).split())
_SEARCH_SPELLINGS = (
    (re.compile(r"gray"), "grey"),
    (re.compile(r"(col|behavi|fav|hon|neighb)our"), r"\1or"),
    (re.compile(r"([a-z]{3})is(e|es|ed|er|ing|ation)\b"), r"\1iz\2"),
    (re.compile(r"\bcentre"), "center"),
    (re.compile(r"(catal|dial)ogue"), r"\1og"),
    (re.compile(r"([ae]l)l(ed|ing|ation)\b"), r"\1\2"),
)
_SEARCH_CJK = re.compile(r"[\u4e00-\u9fff\u3040-\u30ff]")
_SEARCH_NONWORD = re.compile(r"[^\w]+", re.UNICODE)
_SEARCH_PHRASES = (
    "screen reader", "text alternative", "alternative text", "accessible name",
    "sign in", "color not alone", "assistive technology", "empty space",
)
_SEARCH_COMPOUND_PAIR = re.compile(
    r"\b(?:color|white|pop|drop|tool|check|time|bread|auto|sign|log|short|type|scroll|work) "
    r"(?:blind|space|up|downs?|tips?|box|boxes|out|crumbs?|save|in|cuts?|face|bars?|flow)\b"
)


def _search_plain(value):
    s = unicodedata.normalize("NFD", value.lower().replace("\u2019", "'"))
    out_chars = []
    prev_latin = False
    for ch in s:
        cat = unicodedata.category(ch)
        if cat == "Mn" and prev_latin:
            continue
        out_chars.append(ch)
        prev_latin = ch.isascii() and ch.isalpha() or "LATIN" in unicodedata.name(ch, "")
    s = unicodedata.normalize("NFC", "".join(out_chars)).replace("'", "")
    s = _SEARCH_CJK.sub(lambda m: f" {m.group(0)} ", s)
    s = _SEARCH_NONWORD.sub(" ", s.replace("_", " "))
    for pat, repl in _SEARCH_SPELLINGS:
        s = pat.sub(repl, s)
    return " ".join(s.split())


def _search_tokens(text_val, exclude=""):
    plain = _search_plain(text_val)
    if not plain:
        return ""
    padded = f" {plain} "
    excluded = set(_search_plain(exclude).split()) if exclude else set()
    kept = []
    seen = set()
    for phrase in _SEARCH_PHRASES:
        if f" {phrase} " in padded and phrase not in seen:
            seen.add(phrase)
            kept.append(phrase)
    for m in _SEARCH_COMPOUND_PAIR.finditer(plain):
        pair = m.group(0)
        if pair not in seen:
            seen.add(pair)
            kept.append(pair)
    for tok in plain.split():
        if tok in _SEARCH_FILLERS or tok in excluded or tok in seen:
            continue
        seen.add(tok)
        kept.append(tok)
    return " ".join(kept)


def _plain_text(markup):
    extractor = _PlainTextExtractor()
    extractor.feed(markup)
    extractor.close()
    return " ".join(extractor.text().split())


def _rules_search_js(decisions, rules, principles, evidence, descriptions, examples, order_keys,
                     screens_html, journeys_html, automation):
    from decisions import PRIORITIES

    domain_list = list(EXAMPLE_DOMAINS.items())
    domain_idx = {key: i for i, (key, _) in enumerate(domain_list)}
    goal_map = {rid: d for d in decisions for rid in d["rules"]}
    used_pids, used_eids = set(), set()

    goal_groups = []
    for prio, label in PRIORITIES.items():
        items = [[d["id"], d["symptom"], d["intent"]] for d in decisions if d["priority"] == prio]
        if items:
            goal_groups.append([label, items])

    rule_items = []
    for key in order_keys:
        rule, entry = rules[key], descriptions[key]
        pids = list(rule["principles"])
        used_pids.update(pids)
        eids = [ev["id"] for ev in entry["evidence"]]
        used_eids.update(eids)
        ex_list = []
        for dom in EXAMPLE_DOMAINS:
            if key not in examples[dom]:
                continue
            for case in _cases(examples[dom][key]):
                anchor = _example_anchor(dom, key, case.get("key"))
                ex_raw = _plain_text(
                    f"{case['lead']} {case['why']} {case['risk']} {case['do']} {case['avoid']}"
                )
                ex_text = _search_tokens(ex_raw, f"{rule['title']} {key} {entry['requirement']} {case['title']}")
                ex_list.append([domain_idx[dom], anchor, case["title"], case.get("key", ""), ex_text])
        rule_items.append({
            "id": key,
            "t": rule["title"],
            "e": rule["elements"][0],
            "g": goal_map[key]["id"],
            "r": entry["requirement"],
            "p": pids,
            "ti": rule.get("tier", ""),
            "ax": rule.get("axiom") or "",
            "au": " ".join(automated_by(key, automation)),
            "l": OBLIGATIONS[entry["level"]],
            "sc": entry["applicability"],
            "b": entry["basis"],
            "s": eids,
            "ex": ex_list,
        })

    case_items = []
    section_re = re.compile(
        r'<section class="(screen|journey)" id="([^"]+)" data-domain="([^"]+)"[^>]*data-kicker="([^"]+)"[^>]*>(.*?)</section>',
        re.S,
    )
    for m in section_re.finditer(screens_html + "\n" + journeys_html):
        _, anchor, dom, kicker, inner = m.groups()
        topic_m = re.search(r'<span class="topic">(.*?)</span>', inner, re.S)
        title_m = re.search(r'<h2[^>]*>(.*?)</h2>', inner, re.S)
        lead_m = re.search(r'<p class="site-lead">(.*?)</p>', inner, re.S)
        kicker_txt = _plain_text(kicker)
        topic_txt = _plain_text(topic_m.group(1)) if topic_m else ""
        title_txt = _plain_text(title_m.group(1)) if title_m else ""
        lead_txt = _plain_text(lead_m.group(1)) if lead_m else ""
        case_items.append([
            anchor,
            domain_idx[dom],
            kicker_txt,
            topic_txt,
            title_txt,
            lead_txt,
            _search_tokens(_plain_text(inner), f"{kicker_txt} {topic_txt} {title_txt} {lead_txt}"),
        ])

    payload = {
        "domains": [[k, v] for k, v in domain_list],
        "goals": goal_groups,
        "principles": {pid: principles[pid]["name"] for pid in sorted(used_pids)},
        "sources": {
            eid: [_source_name(evidence[eid]), re.sub(r"\b(?:\w+://|www\.)\S+", "", evidence[eid]["cite"])]
            for eid in sorted(used_eids)
        },
        "rules": rule_items,
        "cases": case_items,
    }
    encoded = json.dumps(payload, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")
    return f"window.FoliopsySearchData = {encoded};\n"


def view_directories(rules, elements, principles, decisions, evidence, checks, *,
                     reference_profile, looks=(), proof_lines=None, dependencies=None,
                     directory=Path(__file__).with_name("illustrations"), strict_universal=False,
                     ont_data=None, art_ref=None, completeness=None, primaries=None):
    """Read the illustrations once. Each directory links to the reader's actual cases and anchors."""
    from decisions import PRIORITIES, owners

    motion_css = _example_motion_css(reference_profile)
    template = Path(__file__).with_name("examples.html").read_text(encoding="utf-8")
    live = {rid: rule for rid, rule in rules.items() if adopted(rule)}
    proof_lines, lean = _example_lean(proof_lines) if any("model" in r for r in live.values()) else ({}, "")
    anchors = set()
    for anchor in re.findall(r'\sid="([^"]+)"', template):
        _reserve_anchor(anchors, anchor)
    for kind, records in (("check", checks), ("principle", principles), ("evidence", evidence), ("lean", proof_lines),
                          ("basis", live)):
        for key in records:
            _reserve_anchor(anchors, f"{kind}-{escape(key)}")
    examples, highlights = _example_sets(directory, live, elements, anchors, by_rule=owners(decisions),
                                         strict_universal=strict_universal)

    chapters, fallbacks, descriptions = defaultdict(list), {}, {}
    bookmark_order = sorted(examples, key=_bookmark_rank)
    ownership = owners(decisions)
    automation = automation_sets()
    page_rules, look_rules, live_rules = automation
    errors = []
    for rid, rule in live.items():
        chapters[rule["elements"][0]].append(rid)
        fallbacks[rid] = next(domain for domain in bookmark_order if rid in examples[domain])
        descriptions[rid] = describe(rule, ownership[rid], evidence, checks)
        refs(errors, rid, rule, "principles", principles, required=True)
    if errors:
        raise ValueError("\n  ".join(errors))
    screens, journeys, applications, screens_by, journeys_by, screens_by_html, journeys_by_html = _guide_levels(
        directory, live, principles, descriptions, examples, fallbacks, anchors)

    def order(openers):
        for eid in elements:
            opener = openers.get(eid)
            if opener:
                yield opener
            yield from (key for key in chapters[eid] if key != opener)

    openers = {}
    for preferences in highlights.values():
        for eid, key in preferences.items():
            openers.setdefault(eid, key)

    order_keys = list(order(openers))
    if primaries is None:
        primaries = {}
    disclosures = {}
    for key in order_keys:
        rule, entry = live[key], descriptions[key]
        domain = next(product for product, records in examples.items() if key in records)
        primaries[key] = _example_anchor(domain, key)
        disclosures[key] = _example_basis(rule, entry, checks, principles, proof_lines, dependencies,
                                          _applications(key, examples, applications, current_domain=domain))

    fallback_map = {
        _example_anchor(other, rid): fallbacks[rid]
        for rid in order_keys
        for other in EXAMPLE_DOMAINS
        if rid not in examples[other]
    }

    first_screen = f"screen-{next(iter(SCREEN_TOPICS))}"
    starts, readings = {}, {}
    for domain in EXAMPLE_DOMAINS:
        records = examples[domain]
        reading = [case_id for key in order_keys if key in records for case_id in
                   (_example_anchor(domain, key, case.get("key")) for case in _cases(records[key]))]
        readings[domain] = reading
        first = None
        for key in order(highlights[domain]):
            if key in records:
                first = _example_anchor(domain, key, next(_cases(records[key])).get("key"))
                break
        starts[domain] = first or _example_anchor(domain, first_screen)
        _reserve_anchor(anchors, f"tab-{domain}")

    pages = {}
    for domain, product in EXAMPLE_DOMAINS.items():
        records = examples[domain]
        reading = readings[domain]
        places = {anchor: f"Example {n} of {len(reading)}" for n, anchor in enumerate(reading, 1)}
        initial_domain = reading[0] if reading else None
        domain_lessons = []
        for key in order(highlights[domain]):
            if key not in records:
                continue
            rule = live[key]
            eid = rule["elements"][0]
            rid, chapter, group = escape(key), escape(elements[eid]["name"]), escape(eid)
            # Deep links paint before the index arrives. Keep the heading codes on the lesson.
            meta = escape(" ".join((_PRIORITY_CODES[ownership[key]["priority"]], rule.get("tier", ""), rule.get("axiom") or "")))
            cases = [(_example_anchor(domain, key, case.get("key")), case) for case in _cases(records[key])]
            origins = ""
            if domain == fallbacks[key]:
                origins = "".join(f'<span class="example-origin" id="{_example_anchor(other, key)}"></span>'
                                  for other, data in examples.items() if key not in data)
            kicker = _scoped_level(descriptions[key])
            if kicker in OBLIGATIONS.values():
                kicker += " rule"
            products = " ".join(other for other, data in examples.items() if key in data)
            primary_domain = _anchor_domain(primaries[key])
            basis_href = f"#basis-{rid}" if primary_domain == domain else f"{_example_page(primary_domain)}#basis-{rid}"
            basis_link = f'<a class="basis-link" href="{basis_href}">The rule, its test and its sources</a>'
            for i, (anchor, example) in enumerate(cases):
                variant = f' data-variant="{example["key"]}"' if i else ""
                marker = " data-first" if anchor == initial_domain else ""
                domain_lessons.append(f"""<section class="lesson" id="{anchor}" data-domain="{domain}" data-rule="{rid}" data-element="{group}" data-meta="{meta}"{variant} data-kicker="{escape(kicker)}" data-products="{products}" data-place="{places[anchor]}" aria-labelledby="{anchor}-title"{marker}>
{origins if not i else ""}<a class="rule-id" href="rules.html#rule-{rid}">{rid}</a> <span class="kicker">Examples · <span class="product">{escape(product)}</span> · <span class="topic">{chapter}</span></span>
{_variant_nav(cases, i)}<h2 id="{anchor}-title" tabindex="-1">{escape(example["title"])}</h2>
<p class="rule-title">{escape(rule["title"])}</p>
<p class="site-lead">{_prose(example, "lead")}</p>
{_example_pair(example, example["do"], example["avoid"])}{_continuation(anchor)}
<div class="references">
<p class="basis-meta site-kicker">{escape(_level(descriptions[key]))} · {escape(descriptions[key]["applicability"])}</p>
{disclosures[key] if anchor == primaries[key] else basis_link}
</div>
</section>""")
        domain_screens_list = list(screens_by_html[domain])
        if initial_domain is None and domain_screens_list:
            domain_screens_list[0] = domain_screens_list[0].replace(
                ' aria-labelledby="', ' data-first aria-labelledby="', 1
            )
        domain_screens = "\n".join(domain_screens_list)
        domain_journeys = "\n".join(journeys_by_html[domain])
        domain_links = []
        for other, other_product in EXAMPLE_DOMAINS.items():
            prefix, _, name = escape(other_product).rpartition(" ")
            label = f"<span>{prefix} </span>{name}" if prefix else name
            if other == domain:
                domain_links.append(f'<a id="tab-{other}" data-domain="{other}" href="#{starts[other]}" aria-current="page">{label}</a>')
            else:
                domain_links.append(f'<a id="tab-{other}" data-domain="{other}" href="{_example_page(other)}#{starts[other]}">{label}</a>')
        page_name = _example_page(domain)
        for where, content in (("lessons", "\n".join(domain_lessons)), ("screens", domain_screens), ("journeys", domain_journeys)):
            _filled(content, f"{page_name} {where}")
        pages[page_name] = view_examples(template, domain, motion_css, first_screen, domain_links,
                                         domain_screens, domain_journeys, domain_lessons)

    return {
        "rules.html": _rules_directory(decisions, live, descriptions, primaries, looks,
                                       automation=automation),
        "examples.html": _examples_hub_page(primaries, fallback_map),
        **pages,
        "cases.html": _cases_directory(screens_by, journeys_by, template),
        "references.html": _filled(_references_page(checks, principles, evidence), "references.html"),
        "lean.html": _lean_page(proof_lines, lean, rules, primaries),
        "constitution.html": _constitution_page(rules, ownership, looks, evidence, checks, primaries,
                                                ont_data=ont_data, art_ref=art_ref, completeness=completeness),
        "rules-search.js": _rules_search_js(decisions, live, principles, evidence, descriptions, examples,
                                            order_keys, screens, journeys, automation),
        "rule-basis.js": _rule_basis_js(live, descriptions, checks, proof_lines, dependencies, examples,
                                        applications, order_keys, fallback_map),
    }


def _check_single_rule(rid, rules, by_rule, directory=Path(__file__).with_name("illustrations")):
    """Fast author check for one rule and its illustrations without writing views/."""
    if rid not in rules:
        print(f"Input error: unknown rule {rid!r}", file=sys.stderr)
        return 1
    rule = rules[rid]
    status = rule.get("status", "adopted")
    print(f"{rid} [{status}] · {rule['title']}")
    print(f"  level: {rule.get('level', '—')} · tier: {rule.get('tier', '—')} · axiom: {rule.get('axiom') or '—'} "
          f"· check: {rule.get('check', '—')}")
    if status != "adopted":
        return 0
    decision = by_rule[rid]
    scope = scope_label(decision.get("when"))
    live = {k: v for k, v in rules.items() if adopted(v)}
    found, errors = [], []
    anchors = set()
    for domain in EXAMPLE_DOMAINS:
        source = directory if domain == "rail" else directory / domain
        records, _ = _load_examples(source, live)
        if rid not in records:
            continue
        found.append(domain)
        for case in _cases(records[rid]):
            label = f"{domain}: {rid}" + (f" variant {case['key']}" if "key" in case else "")
            for side in ("do", "avoid"):
                try:
                    _Sample(case[side], anchors)
                except (ValueError, AssertionError) as exc:
                    errors.append(f"{label} {side}: {exc}")
            if "".join(case["do"].split()) == "".join(case["avoid"].split()):
                errors.append(f"{label}: identical Do and Avoid illustrations")
    need_all = decision.get("when") is None
    if need_all and len(found) != len(EXAMPLE_DOMAINS):
        missing = [d for d in EXAMPLE_DOMAINS if d not in found]
        errors.append(f"universal rule missing illustrations for: {', '.join(missing)}")
    elif not found:
        errors.append("adopted rule has no illustrations in any product")
    print(f"  scope: {scope} · illustrations: {len(found)}/{len(EXAMPLE_DOMAINS)} ({', '.join(found) or 'none'})")
    if errors:
        for err in errors:
            print(f"  error: {err}", file=sys.stderr)
        return 1
    print("  ok")
    return 0


# -------------------------------------------------------------------- main
def main():
    from decisions import load_decisions, load_looks, owners

    parser = argparse.ArgumentParser(description="Validate the rule graph and regenerate views.")
    parser.add_argument("profile", nargs="?", default="default", help="profile name (default: default)")
    parser.add_argument("--strict", action="store_true", help="require Lean and fail on FAIL, UNKNOWN or any verify flag")
    parser.add_argument("--ontopsy-on2", metavar="EXE",
                        help="use ontopsy-on2 to refresh the ontology snapshot pin (full --strict build only)")
    parser.add_argument("--on2-compression", choices=("zlib", "zstd", "raw"), default="zlib",
                        help="ON2 physical block codec for views/ontology.on2 (default: zlib)")
    parser.add_argument("--check", nargs="?", const="*", metavar="RULE_ID",
                        help="validate graph without writing views; optionally check one rule and its illustrations")
    args = parser.parse_args()
    if args.ontopsy_on2 is not None and (not args.strict or args.check is not None):
        parser.error("--ontopsy-on2 requires a full --strict build without --check")
    try:
        (profile, elements, principles, evidence, checks, rules), proof_lines, reference_profile = _cat._catalog(args.profile)
        decisions = load_decisions(GRAPH / "decisions.yaml", rules)
        looks = load_looks(GRAPH / "looks.yaml", decisions, evidence)
        by_rule = owners(decisions)
        import ontology as ont_mod

        ont_data = ont_mod.load_ontology(
            catalog=(profile, elements, principles, evidence, checks, rules),
            decisions=decisions,
            looks=looks,
        )
        ont_errors = ont_mod.validate_ontology(ont_data)
        if ont_errors:
            raise ValueError("ontology validation failed:\n  " + "\n  ".join(ont_errors))
        import ontology_ir

        art_ref = ontology_ir.load_art_reference()
        comp = ontology_ir.audit_completeness(ont_data, art_ref)
        if not comp["ok"]:
            raise ValueError("art-reference completeness failed:\n  " + "\n  ".join(comp["errors"]))

        results = check_profile(profile, rules)
        counts = Counter(status for status, _, _ in results)
        pending = [eid for eid, ev in evidence.items() if "verify" in ev]
        strict_failed = args.strict and bool(counts["FAIL"] or counts["UNKNOWN"] or pending)
        if strict_failed and args.ontopsy_on2 is not None:
            failures = [f"{status} {rid}: {detail}" for status, rid, detail in results if status in ("FAIL", "UNKNOWN")]
            failures.extend(f"verify: {eid}" for eid in pending)
            raise ValueError("cannot refresh ON2: strict checks failed:\n  " + "\n  ".join(failures))

        dependencies = None
        if args.strict:
            dependencies = {}
            print(formal.verify(rules, decisions, profile, dependencies=dependencies))
        if args.check not in (None, "*"):
            code = _check_single_rule(args.check, rules, by_rule)
            if code or not strict_failed:
                return code
            rule_status = next((status for status, rid, _ in results if rid == args.check), None)
            rule_pending = [eid for eid in rules[args.check].get("evidence", ()) if eid in pending]
            if rule_status in ("FAIL", "UNKNOWN") or rule_pending:
                print(f"  strict failure: status={rule_status}, verify={rule_pending}", file=sys.stderr)
                return 1
            return 0
        primaries = {}
        views = view_directories(rules, elements, principles, decisions, evidence, checks, looks=looks,
                                 reference_profile=reference_profile, proof_lines=proof_lines, dependencies=dependencies,
                                 strict_universal=True, ont_data=ont_data, art_ref=art_ref, completeness=comp,
                                 primaries=primaries)
        proposed = sum(1 for r in rules.values() if r.get("status") == "proposed")
        summary = f"{len(by_rule)} adopted + {proposed} proposed rules, {len(evidence)} evidence nodes"
        statuses = ", ".join(f"{s} {counts[s]}" for s in STATUSES)
        if args.check is not None:
            print(f"ok: {summary}, {statuses}")
            for domain in EXAMPLE_DOMAINS:
                name = _example_page(domain)
                size = len(_light(views[name], name=name).encode())
                print(f"{name}: {size:,} bytes ({_READER_LIMIT - size:,} bytes headroom below {_READER_LIMIT:,})")
            for name in ("examples.html", "rule-basis.js", "rules-search.js"):
                print(f"{name}: {len(views[name].encode()):,} bytes")
            return int(strict_failed)

        import ontology_on2
        import ui_model as ui_model_mod

        ontopsy_ir = ontology_ir.build_ontopsy_ir(ont_data, ui_model_mod.load_ui_ontology())
        used_evidence = {
            e for r in rules.values() for e in r.get("evidence", ())
        } | {
            e for ch in checks.values() for e in ch.get("evidence", ())
        } | {
            e for p in principles.values() for e in p.get("measure", {}).get("evidence", ())
        } | {
            e for look in looks for e in look["evidence"]
        }
        unused = [eid for eid in evidence if eid not in used_evidence]
        views["ontology.json"] = json.dumps(ont_mod.export_ontology(ont_data), ensure_ascii=False, separators=(",", ":")) + "\n"
        skip_filled = {
            "examples.html", "rules-search.js", "rule-basis.js", "ontology.json",
            "references.html", "lean.html", "constitution.html",
            *(_example_page(d) for d in EXAMPLE_DOMAINS),
        }
        for name, content in views.items():
            if name not in skip_filled:
                _filled(content, name)
        for domain in EXAMPLE_DOMAINS:
            name = _example_page(domain)
            _light(views[name], name=name)
        audit_meta = _audit_meta_js(ont_data, primaries)

        payload = ontology_on2.encode(ontopsy_ir)
        with ontology_on2.build_snapshot(
            payload, ont_data, args.ontopsy_on2, completeness=comp, compression=args.on2_compression,
        ) as archive:
            views["ontology.on2"] = archive
            VIEWS.mkdir(exist_ok=True)
            for name, content in views.items():
                (VIEWS / name).write_bytes(content.encode("utf-8") if isinstance(content, str) else content)
            (ROOT / "examples" / "audit-meta.js").write_text(audit_meta, encoding="utf-8", newline="\n")
    except (ImportError, yaml.YAMLError, ValueError) as exc:
        print(f"Input error: {exc}", file=sys.stderr)
        return 1
    except OSError as exc:
        print(f"Build error: {exc}", file=sys.stderr)
        return 1

    print(f"graph: {len(elements)} elements, {len(principles)} principles, {summary}")
    print(f"unused evidence: {', '.join(unused) or 'none'}")
    print(f"verify: {', '.join(pending) or 'none'}")
    print(f"profile '{profile['name']}': {statuses}")
    for status, rid, detail in results:
        if status != "PASS":
            rule = rules[rid]
            scope = scope_label(by_rule[rid].get("when"))
            print(f"  {status} {rid} [{rule['level']} · {scope} · {basis(rule, evidence)}]: {detail}")
    print(f"wrote {len(views)} views to {VIEWS.relative_to(ROOT)}/")
    return int(strict_failed)


if __name__ == "__main__":
    sys.exit(main())
