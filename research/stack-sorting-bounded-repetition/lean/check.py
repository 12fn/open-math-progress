"""Check the proof from source, inspect dependencies and test one bad statement."""
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE / "StackWords.lean"


def lean(*args):
    return subprocess.run([str(HERE / "run-lean.sh"), *args], cwd=HERE,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)


def main():
    version = lean("--version")
    print(version.stdout, end="", flush=True)
    if version.returncode or "version 4.33.1," not in version.stdout:
        raise RuntimeError("unexpected toolchain")
    source = PROOF.read_text()
    if re.search(r"\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b", source):
        raise RuntimeError("forbidden token in Lean source")
    result = lean("-DwarningAsError=true", PROOF.name)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    names = {"one_pass_iff", "emitted_iff", "tortoise_iff", "hare_iff", "last_max_iff", "minimal_iff"}
    for name in names:
        report = f"'StackWords.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if report not in result.stdout.splitlines():
            raise RuntimeError(f"missing or unexpected dependencies for {name}")
    target = "¬ HasRepeat m w :=\n  (scan_inv hm w).criterion"
    if source.count(target) != 1:
        raise RuntimeError("theorem mutation target changed")
    mutant = source.replace(target, target.replace("HasRepeat m", "HasRepeat (m+1)"))
    with tempfile.TemporaryDirectory(dir=HERE) as directory:
        path = Path(directory) / "Mutant.lean"
        path.write_text(mutant)
        bad = lean(str(path.relative_to(HERE)))
        if bad.returncode == 0 or "type mismatch" not in bad.stdout.lower() or "criterion" not in bad.stdout:
            raise RuntimeError("expected a type mismatch in the mutated proof\n" + bad.stdout)
    print("Expected rejection of off-by-one theorem by Lean")


if __name__ == "__main__":
    main()
