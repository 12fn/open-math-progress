"""Standalone exact verification from the binomial signs via Krawtchouk polynomials."""
import json
import sys
from math import comb


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def verify(rows):
    targets = [(r, n) for r in range(4, 9)
               for n in range(3*2**(r-1), 401, 2**r)]
    require(isinstance(rows, list) and len(rows) == len(targets), 'coverage')
    count = 0
    for row, (r, n) in zip(rows, targets):
        a, b, winner, nums = row
        require((a, b) == (r, n) and len(nums) == n+1, 'index')
        require(all(type(i) is int for i in [a, b, winner, *nums]), 'type')
        k = 2**(r-1)+1
        signs = [(-1)**comb(t, k) for t in range(n+1)]
        require(signs == signs[::-1], 'symmetry')
        # Compute coefficients of the symmetric overlap, including multiplicity.
        sums = [0]*(n+1)
        for t, sign in enumerate(signs):
            factor = sign*comb(n, t)
            last, now = 0, 1
            for m in range(n+1):
                sums[m] += factor*now
                nxt, rem = divmod((n-2*t)*now - (n-m+1)*last, m+1)
                require(rem == 0, 'recurrence')
                last, now = now, nxt
        for m in range(n+1):
            require(sums[m] == nums[m]*comb(n, m), f'coefficient {n} {m}')
            if m % 2:
                require(sums[m] == 0, 'parity')
            elif 0 < m < n:
                require(2*abs(sums[m]) < 2**n * comb(n//2, m//2), 'interior')
        expect = n if (n // 2**r) % 2 else 0
        require(winner == expect and nums[winner] > 2**(n-1), 'winner')
        require(nums[0]+nums[n] == 2**n, 'endpoint sum')
        count += len(nums)
    print(f'Krawtchouk PASS, {len(targets)} states, {count} coefficients')


if __name__ == "__main__":
    try:
        with open(sys.argv[1], encoding='ascii') as f:
            verify(json.load(f))
    except (ValueError, IndexError, TypeError) as err:
        sys.exit('REJECT ' + str(err))
