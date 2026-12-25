"""Scan the sources and check the axiom report of every theorem in Axioms.lean.

Run in formal/ after lake build, with LEAN_PATH set as in ci/check.sh.
"""
from pathlib import Path
import os
import re
import subprocess
import sys

tree = Path(__file__).resolve().parents[1]
expected = 63
allowed = {"propext", "Classical.choice", "Quot.sound"}
sources = [tree / "FiniteSteps.lean", tree / "Erdos910.lean",
           *sorted((tree / "Erdos910").glob("*.lean"))]

if '"-DwarningAsError=true"' not in (tree / "lakefile.toml").read_text():
    sys.exit("lakefile.toml must compile with -DwarningAsError=true.")
for path in sources + [tree / "Axioms.lean"]:
    text = path.read_text()
    found = re.search(r"\b(sorry|admit|axiom|native_decide|ofReduceBool|unsafe|"
                      r"implemented_by|extern|run_tac)\b", text)
    if found:
        sys.exit(f"Forbidden keyword {found.group(1)!r} in {path.relative_to(tree)}.")

audit = (tree / "Axioms.lean").read_text().splitlines()
listed = []
for line in audit:
    if match := re.fullmatch(r"#print axioms ([A-Za-z0-9_.']+)", line.strip()):
        listed.append(match.group(1))
    elif line.strip() and not re.fullmatch(r"import [A-Za-z0-9_.]+", line.strip()):
        sys.exit("Unexpected line in Axioms.lean: " + line)
if len(listed) != expected or len(set(listed)) != expected:
    sys.exit(f"Axioms.lean must list {expected} distinct theorems, found {len(listed)}.")

run = subprocess.run(["lean", str(tree / "Axioms.lean")], cwd=tree, text=True,
                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                     env=dict(os.environ, LEAN_NUM_THREADS="1"), check=False)
print(run.stdout, end="")
if run.returncode:
    sys.exit("Axioms.lean failed to elaborate.")
reported = []
for line in run.stdout.splitlines():
    if match := re.fullmatch(r"'([A-Za-z0-9_.']+)' depends on axioms: \[(.*)\]", line):
        name, used = match.groups()
        extra = set(used.split(", ")) - allowed
        if extra:
            sys.exit(f"{name} uses a nonstandard axiom: {', '.join(sorted(extra))}.")
        reported.append(name)
    elif match := re.fullmatch(r"'([A-Za-z0-9_.']+)' does not depend on any axioms", line):
        reported.append(match.group(1))
    elif line.strip():
        sys.exit("Unexpected output (warning or error): " + line)
if sorted(reported) != sorted(listed):
    sys.exit("The axiom reports do not match the theorems listed in Axioms.lean.")
print(f"{len(reported)} axiom reports, each within propext, Classical.choice and Quot.sound; "
      f"no sorry and no warning in {len(sources)} source files.")
