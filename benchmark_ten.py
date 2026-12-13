"""Compare the six proof declarations for order eight in fresh Lean processes.

Run from a Git checkout with the baseline commit available, after lake build:
    lake env python3 benchmark_ten.py
This measures Lean's heartbeat counter, not wall time or the entire project.
"""
from pathlib import Path
import re
import subprocess


BASE = "0f7ef2f8f98317ab5e91f9f65a95ff647ac75048"
FILE = "Conjectures/TenSmall.lean"
ROOT = Path(__file__).resolve().parent
PROOFS = ("endsShape", "small8", "order8", "suffix8", "ranksTenOfCut", "tenEight")


def measure(source):
    body = source[source.index("namespace HT.Stable"):]
    # Use one common budget. A doc comment cannot precede a command wrapper.
    body = body.replace("set_option maxHeartbeats 3000000 in", "").replace("/--", "/-")
    for name in PROOFS:
        body, changes = re.subn(rf"^(?:private )?theorem {name} ",
                                lambda m: "#count_heartbeats in\n"+m.group(), body, flags=re.M)
        if changes != 1:
            raise ValueError(f"expected exactly one declaration for {name}")
    lean = ("import Lean.Util.Heartbeats\n" + source[:source.index("namespace HT.Stable")]
            + "set_option Elab.async false\nset_option maxHeartbeats 3000000\n" + body)
    run = subprocess.run(["lean", "-j1", "--stdin"], cwd=ROOT, input=lean, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if run.returncode:
        raise SystemExit(run.stdout)
    counts = [int(x) for x in re.findall(r"Used (\d+) heartbeats", run.stdout)]
    if len(counts) != len(PROOFS):
        raise ValueError("no complete heartbeat report")
    return counts


def main():
    before = subprocess.check_output(["git", "show", f"{BASE}:{FILE}"], cwd=ROOT, text=True)
    after = (ROOT / FILE).read_text()
    imports = "\n".join(line for line in after.splitlines() if line.startswith("import "))
    if imports != "\n".join(line for line in before.splitlines() if line.startswith("import ")):
        raise ValueError("the two files must use the same imports")
    a, b = measure(before), measure(after)
    print("declaration        before     after")
    for name, old, new in zip(PROOFS, a, b):
        print(f"{name:<16} {old:>8} {new:>9}")
    print(f"{'total':<16} {sum(a):>8} {sum(b):>9}")


if __name__ == "__main__":
    main()
