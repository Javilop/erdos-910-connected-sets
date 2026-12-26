"""Verify the document bundle, not the mathematical proof. Python 3.10+."""
import hashlib
from pathlib import Path
import re
import sys

p = Path(__file__).resolve().parents[1]
required = {"paper.tex","README.md","LICENSE","LICENSE-DATA",".gitignore",
            ".github/workflows/check.yml","checks/build.sh","checks/files.py",
            "CITATION.cff","VERIFICATION-GUIDE-wndbpu.md","SECOND-READ-wndbpu.md","REVIEW-NOTES.md",
            "checks/steps/check_beta_exclusion.py",
            "checks/steps/check_forest_walks.py","formal/FiniteSteps.lean",
            "formal/README.md","formal/lake-manifest.json",
            "formal/lakefile.toml","formal/lean-toolchain",
            "formal/Axioms.lean","formal/Erdos910.lean",
            "formal/Erdos910/Bookkeeping.lean",
            "formal/Erdos910/Connectivity.lean",
            "formal/Erdos910/Counting.lean","formal/Erdos910/Dimension.lean",
            "formal/Erdos910/Forest.lean","formal/Erdos910/Tests.lean",
            "formal/Erdos910/Transport.lean",
            "formal/ci/install-lean.sh", "formal/ci/check.sh", "formal/ci/axioms.py"}
seen = set()
for line in (p / "SHA256SUMS").read_text().splitlines():
    digest, filename = line.split("  ", 1)
    if filename not in required or filename in seen:
        sys.exit("Unexpected or repeated path: " + filename)
    if hashlib.sha256((p / filename).read_bytes()).hexdigest() != digest:
        sys.exit("Hash mismatch: " + filename)
    seen.add(filename)
if seen != required:
    sys.exit("Missing manifest entries")
s = (p / "paper.tex").read_text()
labels = re.findall(r"\\label\{([^}]+)\}", s)
refs = re.findall(r"\\(?:eq)?ref\{([^}]+)\}", s)
bib = re.findall(r"\\bibitem\{([^}]+)\}", s)
cites = [k.strip() for c in re.findall(r"\\cite(?:\[[^\]]+\])?\{([^}]+)\}", s)
         for k in c.split(",")]
if len(set(labels)) != len(labels) or not set(refs) <= set(labels):
    sys.exit("Bad cross reference")
if len(set(bib)) != len(bib) or set(cites) != set(bib):
    sys.exit("Unexpected bibliography")
if r"\href{https://github.com/Javilop/erdos-910-connected-sets}" not in s:
    sys.exit("Missing project link")
if (p / "paper.pdf").exists():
    sys.exit("paper.pdf is not tracked: CI builds it from paper.tex (artifact paper-pdf)")
print(f"{len(seen)} hashes, {len(refs)} references and {len(bib)} citations checked.")
