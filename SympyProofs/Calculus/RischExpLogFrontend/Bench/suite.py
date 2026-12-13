"""Run `rischexplog-integral` on a JSON Lines suite: one process per case, a deadline per phase.

Each line of the suite has `index` and `integrand`. The executable prints the phases `building`,
`integrating` and `checking` as they start, information lines (`constants:`, `independence:`,
`reason:`, `tower:`, `grade:`, and the lists `rewrite:`, `free constant:`, `dependent:`, `atom:`,
`generator:`), and one final status. Building and integrating get `--timeout` seconds each, and checking gets
`--check-timeout`, so checking time is not charged to the integrator. Results go to stdout as
JSON Lines and the totals to stderr.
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
INFO = ("constants: ", "independence: ", "reason: ", "tower: ", "grade: ")
LISTS = {"rewrite: ": "rewrites", "free constant: ": "free_constants", "dependent: ": "dependents",
         "atom: ": "atoms", "generator: ": "generators"}


def run_case(case, args):
    row = {"index": case["index"]}
    phase, start, limit = "parsing", monotonic(), args.timeout
    with Popen([args.binary, case["integrand"]], stdout=PIPE) as proc, DefaultSelector() as io:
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    parser.add_argument("--binary", default=".lake/build/bin/rischexplog-integral")
    parser.add_argument("--timeout", type=float, default=1.0)
    parser.add_argument("--check-timeout", type=float, default=10.0)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--count", type=int)
    args = parser.parse_args()
    totals, fields = Counter(), Counter()
    with args.file.open() as src:
        lines = [line for i, line in enumerate(src) if i >= args.start and
                 (args.count is None or i < args.start + args.count)]
    cases = [json.loads(line) for line in lines]
    # One untimed run first, so that loading the binary is not charged to the first cases.
    Popen([args.binary, "x"], stdout=PIPE).communicate()
    with ThreadPoolExecutor(args.jobs) as pool:
        for result in pool.map(lambda case: run_case(case, args), cases):
            print(json.dumps(result), flush=True)
            totals[result["status"]] += 1
            if result["status"] == "verified":
                fields["QQ" if result.get("constants", "QQ") == "QQ" else
                       "QQ(I)" if result["constants"] == "QQ(I)" else "QQ(atoms)"] += 1
    print(json.dumps({"totals": dict(totals.most_common()),
                      "verified by constants": dict(fields.most_common())}), file=sys.stderr)
    return int(bool(totals["wrong derivative"] or totals["process failed"]))


if __name__ == "__main__":
    sys.exit(main())
