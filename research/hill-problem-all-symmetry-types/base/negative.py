"""Reject an altered derivative, an invalid center and an empty denominator."""
import sys
sys.dont_write_bytecode = True
import count
import enclose
import samples


def reject(action, error, marker):
    try:
        action()
    except error as exc:
        if str(exc) != marker:
            raise
        print("rejected as expected", marker, flush=True)
    else:
        raise ArithmeticError(f"accepted invalid test {marker}")


def main():
    for method in [samples.ascending, samples.descending]:
        print(method.__name__, flush=True)
        rows = samples.read_table()
        rows[0][16] += 10
        reject(lambda: samples.verify(method,rows),ValueError,"sample 829, entry 16")
    # Move the entire first entry of F, preserving consistency with F_h.
    rows = samples.read_table()
    for row in rows:
        row[0] += 10**14
    reject(lambda: enclose.center(rows),ValueError,"center crossing")
    reject(lambda: count.certify(392),ArithmeticError,"no witness for 392")
    print("PASS negative controls")


if __name__ == "__main__":
    main()
