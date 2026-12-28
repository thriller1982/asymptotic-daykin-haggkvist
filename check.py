"""Check the common definitions, both statement signatures and the Lean axiom log."""
import json
import re
import sys
from pathlib import Path

config = json.loads(Path("comparator.json").read_text())
challenge = Path("Challenge.lean").read_text()
solution = Path("Solution.lean").read_text()
assert config["theorem_names"] == ["Daykin.integral", "Daykin.asymptotic_daykin_haggkvist"]
assert challenge.split("namespace Daykin")[1].split("theorem integral")[0] == (
    solution.split("namespace Daykin")[1].split("theorem integral")[0])
assert challenge.count("sorry") == 2
assert "import Challenge" not in solution

def signatures(source):
    return re.findall(r"^theorem (.+?) := by$", source, re.M)

assert signatures(solution) == signatures(challenge) == [
    "integral : Cor16 (3/4)",
    "asymptotic_daykin_haggkvist : LatinCompletable (1/4)",
]
print("Both statements and their shared definitions match.")
if len(sys.argv) == 2:
    report = Path(sys.argv[1]).read_text()
    allowed = {"propext", "Quot.sound", "Classical.choice"}
    assert set(config["permitted_axioms"]) == allowed
    for thm in config["theorem_names"]:
        m = re.search(re.escape(thm) + r"' depends on axioms:\s*\[([^\]]*)\]", report)
        assert m and set(re.split(r",\s*", m[1].strip())) <= allowed, report
    print("Both conclusions use only standard axioms.")
