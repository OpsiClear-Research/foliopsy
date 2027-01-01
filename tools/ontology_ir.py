"""Pure-Python ontology IR exporter, completeness verifier, and semantic diff.

Exports Foliopsy's unified rulebook and Target-UI ontology directly to canonical
`ontopsy-ir/0.1` JSON. The art-history completeness atlas is audited separately;
only its schema is exported. Zero dependency on external ontology engines.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any

import catalog as catalog_mod
import ontology as ont_mod
import tbox as tbox_mod
import ui_model


ART_REFERENCE_PATH = tbox_mod.GRAPH / "art_reference.yaml"
ONTOPSY_IR_FORMAT = "ontopsy-ir/0.1"
COMPLETENESS_AXIOMS = {
    "principle-served": 'forall p:Principle : exists r:Rule : edge("serves", r, p)',
    "rule-manifested": 'forall r:Rule : exists m:FailureMechanism : edge("manifests_as", m, r)',
    "rule-primitive": 'forall r:Rule : exists p:ArtPrimitive : edge("constrains_primitive", r, p)',
    "rule-operator": 'forall r:Rule : exists o:FailureOperator : edge("guards_operator", r, o)',
}
_DISPOSITIONS = frozenset({
    "adopted_rule", "auditor_defense", "narrow_review", "generator_preset", "tier3_excluded_or_diagnostic",
})
_CELL_STATUSES = frozenset({"covered", "vacuous", "tier3_excluded"})

_ART_CONCEPTS = {
    "ArtPrimitive": "Irreducible visual, acoustic, typographic, temporal or control-loop primitive (0D-4D).",
    "FailureOperator": "Constitutional failure operator (O1-O8) crossed against art primitives.",
    "HistoricalLineage": "Art-history, perceptual-science, standards or HCI tradition mapped to honest dispositions.",
    "CompletenessCell": "One (ArtPrimitive, FailureOperator) cell in the completeness matrix.",
    "Tier3Exclusion": "Aesthetic myth, style dogma or ungraded diagnostic intentionally excluded from fault rules.",
}
_ART_RELATIONS = {
    "constrains_primitive": (["Rule"], ["ArtPrimitive"], "Rule constrains the referenced material primitive."),
    "guards_operator": (["Rule"], ["FailureOperator"], "Rule guards against the referenced failure operator."),
    "derived_from_lineage": (["Rule"], ["HistoricalLineage"], "Rule operationalizes a falsifiable kernel from this lineage."),
    "cell_for_primitive": (["CompletenessCell"], ["ArtPrimitive"], "Completeness matrix cell indexes this primitive."),
    "cell_for_operator": (["CompletenessCell"], ["FailureOperator"], "Completeness matrix cell indexes this operator."),
    "cell_covered_by": (["CompletenessCell"], ["Rule"], "Realizable cell is covered by these adopted rules."),
}


def load_art_reference(path: Path = ART_REFERENCE_PATH) -> dict[str, Any]:
    """Load graph/art_reference.yaml."""
    raw = catalog_mod.load(path)
    if not isinstance(raw, dict):
        raise ValueError(f"{path}: expected a YAML mapping")
    return raw


def _canon_sha256(obj: Any) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def _ontopsy_tbox(ont_data: dict, ui_ont: dict) -> dict[str, Any]:
    """Build canonical Ontopsy TBox directly from rulebook and Target-UI ontologies."""
    concepts: dict[str, dict[str, Any]] = {}
    for source in (ont_data, ui_ont):
        for cls in source["tbox"]["classes"]:
            name = str(cls["id"]).strip()
            entry: dict[str, Any] = {}
            parent = str(cls.get("subClassOf") or "").strip()
            if parent and parent != name:
                entry["sub"] = [parent]
            if cls.get("is_abstract"):
                entry["abstract"] = True
            upper = str(cls.get("role") or "").strip()
            if upper:
                entry["upper"] = upper
            desc = str(cls.get("definition") or "").strip()
            if desc:
                entry["doc"] = desc
            concepts.setdefault(name, entry)
    for name, doc in _ART_CONCEPTS.items():
        concepts.setdefault(name, {"doc": doc})

    relations: dict[str, dict[str, Any]] = {}
    for source in (ont_data, ui_ont):
        for rel in source["tbox"]["relations"]:
            kind = str(rel["id"]).strip()
            entry = {}
            dom = str(rel.get("domain") or "").strip()
            rng = str(rel.get("range") or "").strip()
            if dom and dom in concepts:
                entry["from"] = [dom]
            if rng and rng in concepts:
                entry["to"] = [rng]
            props_set = set(rel.get("properties") or ())
            ordered_props = [p for p in tbox_mod.RELATION_PROP_ORDER if p in props_set]
            if ordered_props:
                entry["props"] = ordered_props
            inv = str(rel.get("inverse_of") or "").strip()
            if inv:
                entry["inverse"] = inv
            sub = str(rel.get("sub_property_of") or "").strip()
            if sub:
                entry["sub"] = sub
            desc = str(rel.get("definition") or "").strip()
            if desc:
                entry["doc"] = desc
            relations.setdefault(kind, entry)
    for rname, (dom, rng, doc) in _ART_RELATIONS.items():
        relations.setdefault(rname, {"from": dom, "to": rng, "doc": doc})

    disjoint: dict[str, dict[str, Any]] = {}
    for source in (ont_data, ui_ont):
        for grp in source["tbox"].get("disjoint_groups") or ():
            gid = str(grp.get("id") or f"disjoint.{len(disjoint) + 1}")
            members = sorted(set(grp["classes"]))
            if gid in disjoint:
                raise ValueError(f"Duplicate disjoint group ID: {gid}")
            if len(members) < 2 or any(m not in concepts for m in members):
                raise ValueError(f"Invalid disjoint group {gid}: {members}")
            disjoint[gid] = {"of": members}
            if grp.get("reason"):
                disjoint[gid]["reason"] = str(grp["reason"])

    chains: dict[str, dict[str, Any]] = {}
    idx = 0
    for source in (ont_data, ui_ont):
        for ch in source["tbox"].get("property_chains") or ():
            first = str(ch["first"]).strip()
            second = str(ch["second"]).strip()
            implied = str(ch["implies"]).strip()
            if first in relations and second in relations and implied in relations:
                idx += 1
                chains[f"chain.{idx}.{first}_{second}"] = {"seq": [first, second], "implies": implied}

    return {
        "concepts": dict(sorted(concepts.items())),
        "relations": dict(sorted(relations.items())),
        "disjoint": dict(sorted(disjoint.items())),
        "chains": dict(sorted(chains.items())),
        "cardinalities": [
            {"on": "CompletenessCell", "rel": "cell_for_operator", "min": 1, "max": 1},
            {"on": "CompletenessCell", "rel": "cell_for_primitive", "min": 1, "max": 1},
        ],
    }


def build_ontopsy_ir(ont_data: dict | None = None, ui_ont: dict | None = None) -> dict[str, Any]:
    """Export Foliopsy's unified ontology as canonical `ontopsy-ir/0.1` JSON dict."""
    ont_data = ont_data or ont_mod.load_ontology()
    ui_ont = ui_ont or ui_model.load_ui_ontology()
    tbox = _ontopsy_tbox(ont_data, ui_ont)

    caveats: dict[str, dict[str, Any]] = {}
    for cid, spec in sorted((ont_data.get("caveats") or {}).items()):
        entry: dict[str, Any] = {"label": str(spec.get("label") or cid)}
        masks = sorted({str(m) for m in (spec.get("masks") or ()) if m})
        if masks:
            entry["masks"] = masks
        if spec.get("description"):
            entry["doc"] = str(spec["description"])
        caveats[str(cid)] = entry

    prereq_rev = ont_data["prerequisites"]["reverse"]
    rules_map: dict[str, dict[str, Any]] = {}
    for rid, rnode in sorted((ont_data["entities"].get("rules") or {}).items()):
        r_entry: dict[str, Any] = {"title": str(rnode.get("title") or rid)}
        if rnode.get("level") and rnode["level"] != "should":
            r_entry["level"] = str(rnode["level"])
        if rnode.get("tier"):
            r_entry["tier"] = str(rnode["tier"])
        if rnode.get("axiom"):
            r_entry["axiom"] = str(rnode["axiom"])
        if rnode.get("proof_ceiling") and rnode["proof_ceiling"] != "B":
            r_entry["ceiling"] = str(rnode["proof_ceiling"])
        if rnode.get("verification_calculus") and rnode["verification_calculus"] != "deductive_falsifiable":
            r_entry["calculus"] = str(rnode["verification_calculus"])
        reqs = sorted(set(prereq_rev.get(rid) or ()))
        if reqs:
            r_entry["requires"] = reqs
        rules_map[rid] = r_entry

    mechanisms: dict[str, dict[str, Any]] = {}
    for mid, m in sorted((ont_data.get("mechanisms") or {}).items()):
        m_entry: dict[str, Any] = {"name": str(m.get("name") or mid)}
        for key in ("primary", "secondary", "necessary"):
            if m.get(key):
                m_entry[key] = sorted(set(m[key]))
        if m.get("discriminating_test"):
            m_entry["test"] = str(m["discriminating_test"])
        if m.get("remedy"):
            m_entry["remedy"] = str(m["remedy"])
        mechanisms[mid] = m_entry

    tension_keys = {
        (str(t["scope"]), tuple(sorted(set(t.get("rules") or ()))), str(t.get("reason") or ""))
        for t in (ont_data.get("tensions") or ())
        if isinstance(t, dict) and t.get("scope")
    }
    tensions = []
    for scope, rules, reason in sorted(tension_keys):
        tension = {"scope": scope, "rules": list(rules)}
        if reason:
            tension["reason"] = reason
        tensions.append(tension)

    voc_map: dict[str, list[dict[str, str]]] = {}
    raw_voc = ont_data.get("raw_vocabularies") or {}
    for vid, entries in sorted(raw_voc.items()):
        norm = []
        if isinstance(entries, dict):
            for k, v in sorted(entries.items()):
                if isinstance(v, dict):
                    item = {"key": str(k), "label": str(v.get("label") or k)}
                    if v.get("override_when"):
                        item["override_when"] = str(v["override_when"])
                    norm.append(item)
                else:
                    norm.append({"key": str(k), "label": str(v)})
        if norm:
            voc_map[str(vid)] = norm

    return {
        "ir": ONTOPSY_IR_FORMAT,
        "meta": {
            "id": "foliopsy.unified",
            "title": "Foliopsy Unified Rulebook, Target-UI & Art-Reference Ontology",
            "version": catalog_mod.package_version(),
            "license": "AGPL-3.0-only",
            "base_iri": "https://opsiclear-research.github.io/foliopsy/ontology#",
            "prefixes": {
                "foliopsy": "https://opsiclear-research.github.io/foliopsy/ontology#",
                "ontopsy": "https://ontopsy.org/ns#",
            },
        },
        "tbox": tbox,
        "epistemic": {
            "caveats": caveats,
            "rules": rules_map,
            "mechanisms": mechanisms,
            "tensions": tensions,
        },
        "logic": {
            "datalog": [
                'covered_cell(C) :- edge("cell_covered_by", C, R).',
                'covered_rule(R) :- edge("manifests_as", M, R).',
                'served_principle(P) :- edge("serves", R, P).',
            ],
            "axioms": sorted(COMPLETENESS_AXIOMS.values()),
        },
        "alignments": {
            "vocabularies": voc_map,
        },
    }


def audit_completeness(ont_data: dict | None = None, art_ref: dict | None = None) -> dict[str, Any]:
    """Verify the 13 × 8 primitive × operator completeness atlas and lineage mappings in pure Python."""
    if ont_data is None:
        ont_data = ont_mod.load_ontology()
    if art_ref is None:
        art_ref = load_art_reference()

    errors: list[str] = []
    valid_rules = set(ont_data["entities"]["rules"])
    primitives = art_ref.get("primitives") or []
    operators = art_ref.get("operators") or []
    lineages = art_ref.get("lineages") or []
    matrix = art_ref.get("matrix") or []

    prim_ids = [p["id"] for p in primitives]
    op_ids = [o["id"] for o in operators]
    for name, domain in (
        ("rules", valid_rules), ("principles", ont_data["entities"]["principles"]),
        ("primitives", prim_ids), ("operators", op_ids), ("lineages", lineages),
    ):
        if not domain:
            errors.append(f"Empty completeness domain: {name}")
    if len(prim_ids) != len(set(prim_ids)):
        errors.append("Duplicate primitive IDs in art_reference.yaml")
    if len(op_ids) != len(set(op_ids)):
        errors.append("Duplicate operator IDs in art_reference.yaml")

    expected_cells = {(p, o) for p in prim_ids for o in op_ids}
    seen_cells: set[tuple[str, str]] = set()
    mapped_rules: set[str] = set()
    cells_covered = 0
    cells_vacuous = 0
    cells_tier3 = 0
    uncovered_cells: list[str] = []

    for cell in matrix:
        key = (cell.get("primitive"), cell.get("operator"))
        if key not in expected_cells:
            errors.append(f"Unexpected matrix cell: {key}")
            continue
        if key in seen_cells:
            errors.append(f"Duplicate matrix cell: {key}")
            continue
        seen_cells.add(key)
        st = cell.get("status")
        if st not in _CELL_STATUSES:
            errors.append(f"Invalid cell status {st!r} at {key}")
            uncovered_cells.append(f"{key[0]}:{key[1]}")
            continue
        if st == "covered":
            rlist = cell.get("rules") or []
            if not rlist:
                uncovered_cells.append(f"{key[0]}:{key[1]}")
                errors.append(f"Covered cell {key} has empty rules list")
            for rid in rlist:
                if rid not in valid_rules:
                    errors.append(f"Unknown rule {rid!r} in cell {key}")
                else:
                    mapped_rules.add(rid)
            cells_covered += 1
        elif st == "vacuous":
            cells_vacuous += 1
        else:
            cells_tier3 += 1

    for p, o in sorted(expected_cells - seen_cells):
        uncovered_cells.append(f"{p}:{o}")
        errors.append(f"Missing matrix cell: ({p}, {o})")

    unmapped_rules = sorted(valid_rules - mapped_rules)
    if unmapped_rules:
        errors.append(f"Adopted rules unmapped in art_reference matrix: {unmapped_rules}")

    served_principles = {pr for node in ont_data["entities"]["rules"].values() for pr in node["principles"]}
    unserved_principles = sorted(set(ont_data["entities"]["principles"]) - served_principles)
    if unserved_principles:
        errors.append(f"Principles with zero rules: {unserved_principles}")

    for lin in lineages:
        for c in lin.get("concepts") or ():
            disp = c.get("disposition")
            if disp not in _DISPOSITIONS:
                errors.append(f"Invalid disposition {disp!r} in lineage {lin.get('id')}")
            for rid in c.get("rules") or ():
                if rid not in valid_rules:
                    errors.append(f"Unknown rule {rid!r} in lineage {lin.get('id')}")

    return {
        "engine": "python",
        "ok": not errors,
        "ir_format": ONTOPSY_IR_FORMAT,
        "primitives_count": len(prim_ids),
        "operators_count": len(op_ids),
        "cells_total": len(expected_cells),
        "cells_covered": cells_covered,
        "cells_vacuous": cells_vacuous,
        "cells_tier3": cells_tier3,
        "uncovered_cells": sorted(uncovered_cells),
        "unmapped_rules": unmapped_rules,
        "unserved_principles": unserved_principles,
        "lineages_count": len(lineages),
        "errors": errors,
    }


def diff_ontology_ir(
    old_source: str | Path | dict[str, Any],
    new_ont_data: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Compute a semantic diff and Constitution A1.3 invalidated rules against a prior JSON IR snapshot."""
    if isinstance(old_source, dict):
        old_ir = old_source
    else:
        path = Path(old_source)
        if not path.is_file():
            raise ValueError(f"Ontology diff source not found: {path}")
        if path.suffix.lower() != ".json":
            raise ValueError(f"{path}: expected a .json ontology IR snapshot")
        parsed = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(parsed, dict):
            raise ValueError(f"{path}: expected a JSON object")
        old_ir = parsed

    new_ir = build_ontopsy_ir(new_ont_data)

    breaking: list[dict[str, str]] = []
    non_breaking: list[dict[str, str]] = []
    invalidated: set[str] = set()

    old_rules = (old_ir.get("epistemic") or {}).get("rules") or {}
    new_rules = (new_ir.get("epistemic") or {}).get("rules") or {}
    for rid in sorted(set(old_rules) - set(new_rules)):
        breaking.append({"kind": "rule_removed", "id": rid})
        invalidated.add(rid)
    for rid in sorted(set(new_rules) - set(old_rules)):
        non_breaking.append({"kind": "rule_added", "id": rid})
    for rid in sorted(set(old_rules) & set(new_rules)):
        if old_rules[rid] != new_rules[rid]:
            old_lvl = (old_rules[rid] or {}).get("level", "should")
            new_lvl = (new_rules[rid] or {}).get("level", "should")
            if old_lvl != new_lvl or old_rules[rid].get("requires") != new_rules[rid].get("requires"):
                breaking.append({"kind": "rule_changed", "id": rid})
                invalidated.add(rid)
            else:
                non_breaking.append({"kind": "rule_updated", "id": rid})

    for section, key_prefix in (("concepts", "concept"), ("relations", "relation")):
        old_items = (old_ir.get("tbox") or {}).get(section) or {}
        new_items = (new_ir.get("tbox") or {}).get(section) or {}
        for item_id in sorted(set(old_items) - set(new_items)):
            breaking.append({"kind": f"{key_prefix}_removed", "id": item_id})
        for item_id in sorted(set(new_items) - set(old_items)):
            non_breaking.append({"kind": f"{key_prefix}_added", "id": item_id})

    old_mechs = (old_ir.get("epistemic") or {}).get("mechanisms") or {}
    new_mechs = (new_ir.get("epistemic") or {}).get("mechanisms") or {}
    for mid in sorted(set(old_mechs) - set(new_mechs)):
        breaking.append({"kind": "mechanism_removed", "id": mid})
    for mid in sorted(set(new_mechs) - set(old_mechs)):
        non_breaking.append({"kind": "mechanism_added", "id": mid})

    return {
        "engine": "python",
        "old_sha256": _canon_sha256(old_ir),
        "new_sha256": _canon_sha256(new_ir),
        "breaking_changes": breaking,
        "non_breaking_changes": non_breaking,
        "invalidated_rule_ids": sorted(invalidated),
        "has_breaking_changes": bool(breaking),
    }
