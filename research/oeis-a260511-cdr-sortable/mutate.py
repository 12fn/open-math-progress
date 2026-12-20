"""Run under ./run python3 mutate.py [truth.bin] after building ./check."""
import pathlib
import subprocess
import sys
import tempfile


def rejected(case, expected, *files):
    result = subprocess.run(["./check", *files], text=True, capture_output=True)
    if result.returncode != 1 or result.stderr.strip() != "REJECT: " + expected:
        raise SystemExit(f"mutation {case} did not fail as expected: {result}")
    print(case, result.stderr.strip(), flush=True)


lines = pathlib.Path("counts.txt").read_text().splitlines()
with tempfile.TemporaryDirectory(dir=".") as folder:
    path = pathlib.Path(folder) / "bad.txt"
    # Change two cells so that neither the row sum nor the length sum changes.
    index = next(j for j, line in enumerate(lines) if line.startswith("P 7 1 2 "))
    row = lines[index].split()
    original = int(row[5])
    row[5] = str(original + 1)
    row[6] = str(int(row[6]) - 1)
    assert int(row[6]) >= 0
    bad = lines.copy()
    bad[index] = " ".join(row)
    path.write_text("\n".join(bad) + "\n")
    rejected("balanced change", f"length 7, expected {original}, read {original+1}", path)

    if len(sys.argv) == 2:
        # Corrupt one real sign decision. The test requires a mismatch at
        # this byte, so missing data later cannot count as a rejection.
        from math import factorial
        start = sum(factorial(n) * max(1, (1 << n)//8) for n in range(1, 9))
        offset = start + 12345 * 64 + 19
        with open(sys.argv[1], 'rb') as stream:
            data = bytearray(stream.read(offset + 1))
        data[offset] ^= 32
        path.write_bytes(data)
        rejected("truth bit", "truth byte at length 9, permutation rank 12345, byte 19",
                 "counts.txt", path)

        # Flip the identity itself at n=7. Include all of that layer
        # since local.py reads the layer before testing any equation.
        end = start - factorial(8)*32
        data[end - factorial(7)*16] ^= 1
        path.write_bytes(data[:end])
        result = subprocess.run([sys.executable, "local.py", "counts.txt", path],
                                text=True, capture_output=True)
        if result.returncode != 1 or result.stderr.strip() != (
            "REJECT: local equation n=7, row=[0, 1, 2, 3, 4, 5, 6]"
        ):
            raise SystemExit(f"bad local mutation result: {result}")
        print("identity bit", result.stderr.strip(), flush=True)

    last = lines[-1].split()
    assert last[:2] == ["T", "10"]
    total = int(last[2])
    path.write_text("\n".join(lines[:-1] + [f"T 10 {total-1}"]) + "\n")
    rejected("final total", f"length 10, expected {total}, read {total-1}", path)
