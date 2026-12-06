"""Use an existing Mathlib build read-only. Write transcripts only inside Round 6."""
import os
from pathlib import Path
import re
import subprocess
import sys

base = Path(__file__).resolve().parent
root = Path(os.environ.get("ROUND6_MATHLIB",str(Path.home()/".cache/lean-research/4.35.0/mathlib4")))
lean = Path(os.environ.get("ROUND6_LEAN",str(Path.home()/".elan/toolchains/leanprover--lean4---v4.35.0/bin/lean")))
paths = [base/"build", root/".lake/build/lib/lean",*(p for p in (root/".lake/packages").glob("*/.lake/build/lib/lean"))]
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,paths)), TMPDIR=str(base/"build"))
names = sys.argv[1:] or ["Core.lean", "Chart.lean", "Counting.lean", "Incidence.lean",
                         "DenseMoment.lean", "Construction.lean", "Packed.lean", "Quartic.lean"]
for name in names:
    path = base / name
    path.resolve().relative_to(base)
    content = path.read_text()
    if any(token in content.split() for token in ("sorry","admit","axiom","native_decide")):
        raise ValueError("unchecked declaration or tactic")
    run = subprocess.run([str(lean),"-DwarningAsError=true","-o",str(base/"build"/(path.stem+".olean")),str(path)],cwd=base,env=env,
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    log = base/"results"/(path.stem+"-lean.log")
    log.write_text(run.stdout)
    axioms = {a.strip() for group in re.findall(r"depends on axioms: \[([^\]]+)\]",run.stdout)
              for a in group.split(",")}
    if run.returncode or axioms-{"propext","Classical.choice","Quot.sound"}:
        print(run.stdout)
        sys.exit(run.returncode or 1)
    print(name, "passed", len(run.stdout.splitlines()), "transcript lines")
