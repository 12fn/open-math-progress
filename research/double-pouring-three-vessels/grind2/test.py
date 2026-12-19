"""Rebuild the verifiers, check all certificates, then require mutation rejections."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def exercise(command, name, alter, expected, directory):
    path = Path(name + ".txt")
    subprocess.run([*command, path], check=True)
    lines = path.read_text().splitlines(keepends=True)
    alter(lines)
    damaged = directory / path.name
    damaged.write_text("".join(lines))
    result = subprocess.run([*command, damaged], capture_output=True, text=True)
    if result.returncode != 1 or expected not in result.stderr:
        raise SystemExit(f"Mutation test failed for {name}: {result}")
    print(f"Mutation rejected for {name}: {result.stderr.strip()}", flush=True)


def change_count(lines):
    lines[0] = "exact 3 9\n"


def omit_last_family(lines):
    lines.pop()


def remove_large_families(lines):
    lines.clear()


def drop_case(lines):
    lines[:] = [line for line in lines if not line.startswith("5 ")]


def truncate_edge(lines):
    del lines[10:]


def remove_extra_offsets(lines):
    lines.clear()


def drop_size_eight_case(lines):
    lines[:] = [line for line in lines if not line.startswith("12 ")]


def drop_size_sixteen_case(lines):
    lines[:] = [line for line in lines if not line.startswith("1 ")]


def drop_size_thirty_two_case(lines):
    lines[:] = [line for line in lines if not line.startswith("6 ")]


def drop_size_sixty_four_case(lines):
    lines[:] = [line for line in lines if not line.startswith("15 ")]


def drop_size_128_case(lines):
    lines[:] = [line for line in lines if not line.startswith("10 ")]


def drop_size_256_case(lines):
    lines[:] = [line for line in lines if not line.startswith("1 ")]


def duplicate_vessel(lines):
    lines[0] = "42 3 3\n"


def move_two_units(lines):
    # This neighbor first ties at the depth limit (48).
    a, b, c = map(int, lines[0].split())
    lines[0] = f"{a} {b+2} {c-2}\n"


def crossing_formulas():
    from check_five import common_formulas

    # Both candidates give 321*U/64+32 at M=35, despite disjoint tuples.
    try:
        common_formulas([{(320, 32 + 2**29, 3)}, {(321, 32, 3)}])
    except ValueError as error:
        if str(error) != "unseparated affine formulas":
            raise
        print(f"Mutation rejected for crossing: {error}", flush=True)
    else:
        raise SystemExit("Accepted affine crossing at the minimum U")


def touching_intervals():
    from fractions import Fraction
    from check_powers import possible_common

    midpoint = Fraction(21, 4)
    try:
        possible_common([set(), set()], [{(5, midpoint)}, {(midpoint, 6)}], 4096, 1 << 38)
    except ValueError as error:
        if str(error) != "overlapping error intervals":
            raise
        print(f"Mutation rejected for touching intervals: {error}", flush=True)
    else:
        raise SystemExit("Accepted closed error intervals meeting at an endpoint")


def bounded_lifts():
    from check_four import incompatible

    # Starting at 2 mod 6, the first joint lift is 32 mod 90.
    groups = [[(9, 5)], [(5, 2)]]
    if (not incompatible(groups, 2, 6, 32)
            or incompatible(groups, 2, 6, 33)
            or incompatible(groups, 2, 6)):
        raise SystemExit("Incorrect cutoff at the first simultaneous lift")
    print("Verified the exclusive bound for exponent lifts", flush=True)


def build(directory, name):
    exe = directory / name
    subprocess.run(["g++", "-std=c++20", "-O3", "-pthread", "-Wall", "-Wextra",
                    "check_" + name + ".cpp", "-o", exe], check=True)
    return exe


if __name__ == "__main__":
    os.chdir(Path(__file__).resolve().parent)
    crossing_formulas()
    touching_intervals()
    bounded_lifts()
    with tempfile.TemporaryDirectory(dir=Path.cwd()) as temp:
        directory = Path(temp)
        os.environ["TMPDIR"] = temp
        exercise([build(directory, "n49")], "n49", move_two_units, "possible tie", directory)
        for name, mutation, message in (
                ("divisor", change_count, "Rejected divisor certificate"),
                ("chains", omit_last_family, "uncovered q = 1438594603")):
            exercise([build(directory, name)], name, mutation, message, directory)
        exercise([directory / "chains", "--more", "chains.txt"],
                 "more", remove_large_families, "uncovered large q = 5368983043", directory)
        exercise([directory / "chains", "--last", "chains.txt", "more.txt"],
                 "last", remove_large_families, "uncovered large q = 687200855947", directory)
        exercise([sys.executable, "-B", "check_four.py", directory / "chains"],
                 "affine", drop_case, "uncovered affine case 5", directory)
        exercise([sys.executable, "-B", "check_edge.py", directory / "chains"],
                 "edge", truncate_edge, "uncovered endpoint offset 1", directory)
        exercise([sys.executable, "-B", "check_edge.py", directory / "chains",
                  "edge.txt", build(directory, "offsets")],
                 "wide", remove_extra_offsets, "uncovered endpoint offset 445457", directory)
        exercise([sys.executable, "-B", "check_five.py", directory / "chains"],
                 "five", drop_size_eight_case, "uncovered size-8 case 12", directory)
        exercise([sys.executable, "-B", "check_six.py", directory / "chains"],
                 "six", drop_size_sixteen_case, "uncovered size-16 case 1", directory)
        exercise([sys.executable, "-B", "check_seven.py", directory / "chains"],
                 "seven", drop_size_thirty_two_case, "uncovered size-32 case 6", directory)
        exercise([sys.executable, "-B", "check_eight.py", directory / "chains"],
                 "eight", drop_size_sixty_four_case, "uncovered size-64 case 15", directory)
        exercise([sys.executable, "-B", "check_nine.py", directory / "chains",
                  build(directory, "reversals")],
                 "nine", drop_size_128_case, "uncovered size-128 case 10", directory)
        exercise([sys.executable, "-B", "check_ten.py", directory / "chains",
                  directory / "reversals", build(directory, "prefixes")],
                 "ten", drop_size_256_case, "uncovered size-256 case 1 at t = 0", directory)
        exercise([sys.executable, "-B", "check_small.py"], "small",
                 duplicate_vessel, "failed at n = 42", directory)
