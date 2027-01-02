"""Fast local & CI test runner partitioning offline and parallel Chrome/CLI unittest modules."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import unittest


TOOLS_DIR = Path(__file__).resolve().parent

FAST_MODULES: tuple[str, ...] = (
    "test_architecture",
    "test_constitution",
    "test_decisions",
    "test_docs",
    "test_edges",
    "test_formal",
    "test_graphcheck",
    "test_ontology",
    "test_ontology_ir",
    "test_pixelcheck",
    "test_timing",
    "test_trace_sets",
    "test_trace_steps",
)

HELPER_MODULES: tuple[str, ...] = (
    "test_browser",
)

BROWSER_MODULES: tuple[str, ...] = (
    "test_audit_address",
    "test_audit_page",
    "test_benchmark",
    "test_calculus",
    "test_ci_report",
    "test_cli",
    "test_compare",
    "test_first_visit",
    "test_ledger",
    "test_livecheck",
    "test_lookcheck",
    "test_pagecheck",
    "test_self_verify",
    "test_ui_model",
)

BROWSER_SHARDS: dict[str, tuple[str, ...]] = {
    "pagecheck": ("test_pagecheck",),
    "verify-ui": ("test_self_verify", "test_livecheck", "test_ui_model"),
    "audit-cli": (
        "test_audit_address",
        "test_audit_page",
        "test_benchmark",
        "test_calculus",
        "test_ci_report",
        "test_cli",
        "test_compare",
        "test_first_visit",
        "test_ledger",
        "test_lookcheck",
    ),
}

PY310_COMPAT_MODULES: tuple[str, ...] = (
    "test_benchmark",
    "test_calculus",
    "test_ci_report",
    "test_cli",
    "test_compare",
    "test_ledger",
)

_SKIPPED_RE = re.compile(r"skipped ['\"]([^'\"]*)")


def _verify_partition() -> None:
    fast_set = set(FAST_MODULES)
    browser_set = set(BROWSER_MODULES)
    helper_set = set(HELPER_MODULES)
    if overlap := ((fast_set & browser_set) | (fast_set & helper_set) | (browser_set & helper_set)):
        raise SystemExit(f"Partition overlap: {sorted(overlap)}")
    on_disk = {p.stem for p in TOOLS_DIR.glob("test_*.py")}
    covered = fast_set | browser_set | helper_set
    missing = sorted(on_disk - covered)
    extra = sorted(covered - on_disk)
    if missing or extra:
        raise SystemExit(f"Partition mismatch: missing={missing} extra={extra}")

    seen: set[str] = set()
    dup: set[str] = set()
    for shard, mods in BROWSER_SHARDS.items():
        for mod in mods:
            if mod in seen:
                dup.add(mod)
            seen.add(mod)
    if dup or seen != browser_set:
        raise SystemExit(
            f"BROWSER_SHARDS mismatch: dup={sorted(dup)} missing={sorted(browser_set - seen)} extra={sorted(seen - browser_set)}"
        )
    if extra_py310 := sorted(set(PY310_COMPAT_MODULES) - browser_set):
        raise SystemExit(f"PY310_COMPAT_MODULES not in BROWSER_MODULES: {extra_py310}")


def _base_env() -> dict[str, str]:
    env = os.environ.copy()
    existing = env.get("PYTHONPATH", "")
    env["PYTHONPATH"] = f"{TOOLS_DIR}{os.pathsep}{existing}" if existing else str(TOOLS_DIR)
    return env


def _iter_test_ids(suite: unittest.TestSuite) -> list[str]:
    ids: list[str] = []
    for item in suite:
        if isinstance(item, unittest.TestSuite):
            ids.extend(_iter_test_ids(item))
        else:
            ids.append(item.id())
    return ids


def _collect_shard_buckets(modules: tuple[str, ...], workers: int) -> list[tuple[str, tuple[str, ...]]]:
    if workers <= 1:
        return [(" ".join(modules), modules)]
    if str(TOOLS_DIR) not in sys.path:
        sys.path.insert(0, str(TOOLS_DIR))
    loader = unittest.TestLoader()
    all_ids: list[str] = []
    for mod in modules:
        all_ids.extend(_iter_test_ids(loader.loadTestsFromName(mod)))
    buckets = [all_ids[i::workers] for i in range(workers)]
    return [(f"worker-{i + 1} ({len(ids)} tests)", tuple(ids)) for i, ids in enumerate(buckets) if ids]


def _run_targets(label: str, targets: tuple[str, ...], *, verbose: bool = False) -> tuple[str, int, float, str, str]:
    t0 = time.monotonic()
    cmd = [sys.executable, "-B", "-m", "unittest"]
    if verbose:
        cmd.append("-v")
    cmd.extend(targets)
    proc = subprocess.run(
        cmd,
        env=_base_env(),
        capture_output=True,
        text=True,
    )
    elapsed = time.monotonic() - t0
    return label, proc.returncode, elapsed, proc.stdout, proc.stderr


def _unexpected_skips(text: str) -> list[str]:
    return [
        line.strip()
        for line in text.splitlines()
        if (match := _SKIPPED_RE.search(line)) and not match.group(1).startswith("Only Windows")
    ]


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fast", action="store_true", help=f"run only the {len(FAST_MODULES)} offline modules")
    parser.add_argument("--browser", action="store_true", help=f"run only the {len(BROWSER_MODULES)} browser/CLI modules in parallel")
    parser.add_argument(
        "--shard",
        choices=(*BROWSER_SHARDS.keys(), "py310-cli"),
        help="run one named browser/CLI shard with method-level parallelism across --workers",
    )
    parser.add_argument("--workers", type=int, default=4, help="parallel workers for browser modules or shards (1-8)")
    parser.add_argument("--no-skips", action="store_true", help="fail on any skipped test other than Windows-only skips")
    parser.add_argument("--verify-partition", action="store_true", help="verify fast/browser/helper/shard partitions")
    parser.add_argument("--list", choices=("fast", "browser"), help="print space-separated module names for a partition and exit")
    args = parser.parse_args(argv)
    if not (1 <= args.workers <= 8):
        parser.error("--workers must be between 1 and 8")

    _verify_partition()
    if args.verify_partition:
        shard_summary = ", ".join(f"{k}={len(v)}" for k, v in BROWSER_SHARDS.items())
        print(f"OK: {len(FAST_MODULES)} fast, {len(BROWSER_MODULES)} browser ({shard_summary}), {len(HELPER_MODULES)} helper modules")
        return 0
    if args.list:
        mods = FAST_MODULES if args.list == "fast" else BROWSER_MODULES
        print(" ".join(mods))
        return 0

    t_start = time.monotonic()
    results: list[tuple[str, int, float]] = []
    failed = 0

    def record(label: str, rc: int, elapsed: float, out: str, err: str) -> None:
        nonlocal failed
        bad_skips = _unexpected_skips(out + "\n" + err) if args.no_skips else []
        ok = rc == 0 and not bad_skips
        results.append((label, 0 if ok else 1, elapsed))
        status = "PASS" if ok else "FAIL"
        print(f"[{status}] {label} ({elapsed:.1f}s)", flush=True)
        if not ok:
            failed += 1
            if out:
                print(out, file=sys.stderr)
            if err:
                print(err, file=sys.stderr)
            if bad_skips:
                print("Unexpected skipped tests:\n" + "\n".join(bad_skips), file=sys.stderr)

    if args.shard:
        mods = PY310_COMPAT_MODULES if args.shard == "py310-cli" else BROWSER_SHARDS[args.shard]
        buckets = _collect_shard_buckets(mods, args.workers)
        with ThreadPoolExecutor(max_workers=len(buckets)) as pool:
            futs = [
                pool.submit(_run_targets, label, targets, verbose=args.no_skips)
                for label, targets in buckets
            ]
            for fut in as_completed(futs):
                record(*fut.result())
    else:
        run_fast = args.fast or not args.browser
        run_browser = args.browser or not args.fast
        if run_fast:
            record(*_run_targets(f"fast-offline ({len(FAST_MODULES)})", FAST_MODULES, verbose=args.no_skips))
        if run_browser:
            with ThreadPoolExecutor(max_workers=args.workers) as pool:
                futs = [
                    pool.submit(_run_targets, mod, (mod,), verbose=args.no_skips)
                    for mod in BROWSER_MODULES
                ]
                for fut in as_completed(futs):
                    record(*fut.result())

    total = time.monotonic() - t_start
    slowest = sorted(results, key=lambda r: r[2], reverse=True)[:5]
    print(f"\nSummary: {len(results) - failed}/{len(results)} groups passed in {total:.1f}s")
    print("Slowest: " + ", ".join(f"{name} ({sec:.1f}s)" for name, _, sec in slowest))
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
