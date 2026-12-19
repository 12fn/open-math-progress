"""Finite inputs for the uniform sharpness argument in AUDIT.md."""
import csv
from fractions import Fraction as Fr

from counts import HERE, product
from tables import determinant
from infinity import at_infinity, counts_on_progression


def multiply(x, matrix):
    return [sum(r*c for r,c in zip(x,column))%7 for column in zip(*matrix)]


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable checks")
    leading = []
    for k in (1,3):
        p = counts_on_progression(k)[1:7]
        factor = 7**((k+1)//2)
        assert len(p) == 6 and all(n%factor == 0 for n in p)
        leading.append([(n//factor)%7 for n in p])
    first,third = leading
    assert third == [2*x%7 for x in first] and first[0] == 2
    six = [v[1:] for v in at_infinity(0,6)]
    print("det of the six first positive q rows at block 0:",determinant(six))
    assert determinant(six)%7
    print("k=1 and k=3, first six coefficients after dividing by the target power mod 7:",leading)
    # Optional independent matrix check of the eigenvector relation.
    with (HERE/"sample.csv").open() as f:
        u = {(int(t["a"]),int(t["i"]),int(t["b"]),int(t["j"])):Fr(t["u"])
             for t in csv.DictReader(f)}

    def reduce(x):
        return x.numerator*pow(x.denominator,-1,7)%7

    def mat(a,b):
        return [[reduce(u[a,i,b,j] / 7**b) for j in range(1,7)] for i in range(1,7)]

    x = [1,4,1,4,2,0]
    assert multiply(x,six) == first
    y = multiply(x,mat(0,1))
    z = multiply(y,mat(1,0))
    assert z == [(2*v)%7 for v in x] and multiply(z,six) == third
    print("Normalized leading vectors, blocks 0 -> 1 -> 0:",x,y,z)
    # Test a further odd level outside the range used in the proof.
    n5 = 4*7**5 - 1
    seq = product([(2,1),(7,2),(4,1),(56,1),(1,-2),(14,-1),(8,-1),(28,-1)],n5)
    assert seq[n5] % 7**4 == (2**3 * 7**3) % 7**4
    print(f"Extra pentagonal-series check: P({n5}) mod {7**4} = {seq[n5]%7**4}")


if __name__ == "__main__":
    main()
