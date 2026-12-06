"""Check the Round 7 modules with the locally installed Lean/Mathlib, keeping all outputs here."""
import os
from pathlib import Path
import re
import subprocess
import sys

base=Path(__file__).resolve().parent
library=Path(os.environ.get("ROUND7_MATHLIB",Path.home()/".cache/lean-research/4.35.0/mathlib4"))
lean=Path(os.environ.get("ROUND7_LEAN",Path.home()/".elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"))
deps=[base/"build",library/".lake/build/lib/lean",*(library/".lake/packages").glob("*/.lake/build/lib/lean")]
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,deps)),TMPDIR=str(base/"build"))
for name in sys.argv[1:] or ["Compression","Layers","Transfer","Packing","Buffer","Jets","Incidence","Alternant"]:
    if not name.isidentifier(): raise ValueError(name)
    source=base/(name+".lean")
    content=source.read_text()
    if re.search(r"\b(sorry|admit|axiom|native_decide)\b",content): raise ValueError(source.name)
    run=subprocess.run([str(lean),"-DwarningAsError=true","-o",str(base/"build"/(name+".olean")),str(source)],
                       cwd=base,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (base/"results"/(name+"-lean.log")).write_text(run.stdout)
    ax={x.strip() for group in re.findall(r"depends on axioms: \[([^\]]*)\]",run.stdout) for x in group.split(",")}
    declared=set(re.findall(r"^theorem\s+(\w+)",content,re.M))
    inspected=set(re.findall(r"^'[^']+\.(\w+)' (?:depends on axioms:|does not depend on any axioms)",run.stdout,re.M))
    if run.returncode or inspected != declared or ax-{"propext","Classical.choice","Quot.sound"}:
        print(run.stdout)
        if inspected != declared: print("Unmatched declarations:", sorted(inspected ^ declared))
        sys.exit(1)
    print(name, "passed", len(run.stdout.splitlines()), "checked declarations",flush=True)
