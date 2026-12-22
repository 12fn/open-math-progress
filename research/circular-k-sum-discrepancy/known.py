"""Which of the 316 base pairs with t <= 16 had a known value before?

Each pair goes to the first source in the list that covers it. The ranges and
rows were typed in from the papers. Pairs with k = 11 or more in the last
source are the coprime rows of its Table 3.
"""
from collections import Counter
from math import gcd

def inverse(a, n):
    r = pow(a, -1, n)
    return min(r, n-r)

# Stefanovic (2010), pp. 31-39: values searched for all n up to these limits.
thesis = {5: 37, 6: 39, 7: 31, 8: 33, 9: 23, 10: 18}

# Bogdanovic, Maksimovic, Simic, Milosevic (2017), Table 3, p. 131.
table = {8: [35, 37], 9: [25, 29, 31, 34, 35], 10: [23, 27, 33],
         11: [23, 24, 25, 27, 29, 31, 34, 35, 39], 12: [29, 31],
         13: [27, 28, 29, 31, 33, 35, 37], 14: [31, 33, 39],
         15: [31, 32, 37], 16: [35, 39], 17: [35, 36, 37, 39],
         19: [39, 40]}
assert all(gcd(n, k) == 1 for k in table for n in table[k])
assert sum(map(len, table.values())) == 42

count, left = Counter(), []
for t in range(2, 17):
    for n in range(2*t+1, 6*t+1):
        if gcd(n, t) > 1:
            continue
        k = inverse(t, n)
        one = n % k in (1, k-1)
        if k == 2:
            s = 'Anstee, Ferguson, Griggs, Theorem 3 (k = 2)'
        elif k == 3:
            s = 'Anstee, Ferguson, Griggs, Theorems 4 and 11 (k = 3)'
        elif k % 2 == 0 and one:
            s = 'Anstee, Ferguson, Griggs, Corollary 12 (even k)'
        elif n <= thesis.get(k, 0):
            s = 'Stefanovic, tables'
        elif n in table.get(k, []):
            s = 'Bogdanovic, Maksimovic, Simic, Milosevic, Table 3'
        elif one and k % 3 == 0 and n % 2 == 0:
            s = 'deduction: odd multiple of 3, even n'
        elif n in (2*k+1, k*k+1):
            s = 'deduction from Yang and Zhang'
        else:
            s = 'not found'
            left.append((n, k))
        count[s] += 1
for s, m in count.items():
    print(m, s)
direct = sum(m for s, m in count.items() if s[0] in 'ASB')
print('all', sum(count.values()), 'directly in the first five', direct,
      'with the two deductions', sum(count.values())-count['not found'])
assert {(30, 11), (34, 13), (36, 11)} <= set(left)
