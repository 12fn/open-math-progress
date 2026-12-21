"""Negative controls, with both positive controls and in-memory corruptions."""
from pathlib import Path
import check
import binary


def first(o, w):
    check.check(o, w, verbose=False)


def second(o, w):
    binary.audit(o, w, quiet=True)


def damage(name, o, w):
    for verifier in (first, second):
        try:
            verifier(o, w)
        except ValueError as exc:
            print(name, verifier.__name__, "rejected", str(exc))
        else:
            raise RuntimeError(name+" accepted by "+verifier.__name__)


if __name__=="__main__":
    orbit = Path("orbits.txt").read_text()
    word = Path("words.txt").read_text()
    first(orbit, word)
    second(orbit, word)
    damage("missing orbit", orbit.split("\n",1)[1], word)
    damage("collision", orbit.replace("2 63 29","3 63 29"), word)
    damage("zero form", orbit.replace("0 1 0","0 0 0"), word)
    damage("form bit", orbit.replace("2 63 29","2 62 29"), word)
    damage("permuted forms", orbit.replace("2 63 29","2 33 96").replace(
        "3 33 96","3 63 29"), word)
    for i,line in enumerate(word.splitlines()):
        vals = line.split()
        vals[1] = str(int(vals[1])^2)
        damage("logical "+str(i+3), orbit, word.replace(line, " ".join(vals)))
    print("PASS both controls and all mutations")
