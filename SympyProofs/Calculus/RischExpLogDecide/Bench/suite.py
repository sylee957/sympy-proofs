"""Run `rischexplog-decide` on a suite: one process per case and point, a deadline per phase.

A suite is JSON Lines, each line with `index`, `integrand` and optionally `point`, or a
`known.txt` file, each line `integrand | point | answer` with the known answer `elementary`,
`nonelementary` or `not regular`; `#` starts a comment. A refusal or a timeout is not an answer,
so it does not differ from a known one.

A case without a point is tried at the points of `--at` in turn, until one is decided regular:
the next point is tried after `not regular` or a refusal for the point. The row has
the point of the last run.

The executable prints the phases `building`, `integrating` and `checking` as they start,
information lines (`integrand:`, `tower:`, `reason:`, `answer:`, `zero:`, `cut:`, `algebraic:`, and
the lists `rewrite:`, `atom:`, `generator:`), and one final status. Building and integrating get
`--timeout` seconds each, and checking gets `--check-timeout`, so checking time is not charged to
the integrator. Results go to stdout as JSON Lines, and the totals, with the refusals by reason, to
stderr. The exit code is `1` after a wrong derivative, a failed process, a `nonelementary` with
`--all-elementary`, or an answer that differs from a known one.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
from selectors import DefaultSelector, EVENT_READ
from subprocess import PIPE, Popen
import sys
from time import monotonic

PHASES = ("building", "integrating", "checking")
ANSWERS = ("elementary", "nonelementary", "not regular")
INFO = ("integrand: ", "tower: ", "reason: ", "answer: ", "zero: ", "cut: ", "algebraic: ")
POINTS = "1,2,1/2,3,1/3,-1,-2,-1/2,-3,-1/3"
LISTS = {"rewrite: ": "rewrites", "atom: ": "atoms", "generator: ": "generators"}


def point_fails(row):
    return row["status"] == "not regular" or "decided regular" in row.get("reason", "")


def run_case(case, args):
    points = [case["point"]] if case.get("point") is not None else args.at.split(",")
    for point in points:
        row = run_at(case, point, args)
        if not point_fails(row):
            break
    return row


def run_at(case, point, args):
    row = {"index": case["index"], "point": point}
    command = [args.binary, case["integrand"], "--at", point]
    phase, start, limit = "parsing", monotonic(), args.timeout
    with Popen(command, stdout=PIPE) as proc, DefaultSelector() as io:
        io.register(proc.stdout, EVENT_READ)
        buf = b""
        try:
            while True:
                if b"\n" not in buf:
                    if not io.select(max(0.0, start + limit - monotonic())):
                        return dict(row, status=f"{phase} timeout")
                    chunk = os.read(proc.stdout.fileno(), 4096)
                    if not chunk:
                        return dict(row, status="process failed", code=proc.wait())
                    buf += chunk
                    continue
                line, buf = buf.split(b"\n", 1)
                text = line.decode()
                key = next((p for p in LISTS if text.startswith(p)), None)
                if key:
                    row.setdefault(LISTS[key], []).append(text[len(key):])
                    continue
                info = next((p for p in INFO if text.startswith(p)), None)
                if info:
                    row[info.rstrip(": ")] = text[len(info):]
                    continue
                now = monotonic()
                row[phase + "_ms"] = round(1000 * (now - start))
                if text not in PHASES:
                    return dict(row, status=text)
                phase, start = text, now
                limit = args.check_timeout if phase == "checking" else args.timeout
        finally:
            if proc.poll() is None:
                proc.kill()


def read_known(path):
    cases = []
    for line in path.read_text().splitlines():
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        integrand, point, answer = (part.strip() for part in line.split("|"))
        cases.append({"index": len(cases), "integrand": integrand, "point": point,
                      "known": answer})
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    parser.add_argument("--binary", default=".lake/build/bin/rischexplog-decide")
    parser.add_argument("--at", default=POINTS,
                        help="the points, separated by commas, for a case without one")
    parser.add_argument("--timeout", type=float, default=1.0)
    parser.add_argument("--check-timeout", type=float, default=10.0)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--count", type=int)
    parser.add_argument("--all-elementary", action="store_true",
                        help="count `nonelementary` as a failure, as for Hebisch")
    args = parser.parse_args()
    if args.file.suffix == ".jsonl":
        with args.file.open() as src:
            cases = [json.loads(line) for line in src]
    else:
        cases = read_known(args.file)
    cases = cases[args.start:None if args.count is None else args.start + args.count]
    totals, reasons, differ = Counter(), Counter(), []
    # One untimed run first, so that loading the binary is not charged to the first cases.
    Popen([args.binary, "x", "--at", "1"], stdout=PIPE).communicate()
    with ThreadPoolExecutor(args.jobs) as pool:
        for case, result in zip(cases, pool.map(lambda case: run_case(case, args), cases)):
            if "known" in case:
                result.update(integrand=case["integrand"], known=case["known"])
                if result["status"] in ANSWERS and result["status"] != case["known"]:
                    differ.append(result["index"])
            print(json.dumps(result), flush=True)
            totals[result["status"]] += 1
            if result["status"] == "refused":
                reasons[result.get("reason", "")] += 1
    print(json.dumps({"totals": dict(totals.most_common()),
                      "refused by reason": dict(reasons.most_common()),
                      "differ from known": differ}), file=sys.stderr)
    failed = totals["wrong derivative"] or totals["process failed"] or differ
    return int(bool(failed or args.all_elementary and totals["nonelementary"]))


if __name__ == "__main__":
    sys.exit(main())
