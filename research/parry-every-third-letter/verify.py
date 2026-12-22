"""Independent greedy division, using integer digits (also for alphabets above ten)."""
count = 0
for a in range(2, 33):
    b = a-1
    U = [1, a+1, a*(a+2)]
    U.append(a*U[2] + b*U[1] + 1)
    for n in range(4, 130):
        U.append(a*U[-1] + b*U[-2] + a*U[-4])
    ends = [[a], [b,a], [b,b,2], [b,b,1,a]]
    for n, v in enumerate(U):
        assert (v % a == 0) == (n >= 2)
        if n < 2:
            continue
        q,r = divmod(n-3,4)
        expected = [1,1] if n == 2 else [1,0]+[b,b,1,b]*q+ends[r]
        rem = v//a
        assert U[n-1] <= rem < U[n]
        digits = []
        for place in reversed(U[:n]):
            d,rem = divmod(rem,place)
            digits.append(d)
        assert digits == expected and not rem
        if a == 3 and n <= 10:
            print(n, v, v//a, ''.join(map(str,digits)))
        count += 1
print(count, 'cases passed')
