"""Scale of the fluctuations in Kipping sections 4.2 and 4.3."""
import math
import json

with open("certificate.json") as stream:
    data = json.load(stream)
p = float(data["percent"])/100
n = 10000
se = math.sqrt(p*(1-p)/n)
z = (.953-p)/se
# Scale relative probabilities by the modal term to avoid underflow.
mode = int((n+1)*p)
weights = [0.]*(n+1)
weights[mode] = 1.
for k in range(mode, n):
    weights[k+1] = weights[k]*(n-k)*p/((k+1)*(1-p))
for k in range(mode, 0, -1):
    weights[k-1] = weights[k]*k*(1-p)/((n-k+1)*p)


def two_sided(k):
    return math.fsum(t for j,t in enumerate(weights) if abs(j-n*p) >= k-n*p)/math.fsum(weights)


tails = [100*two_sided(k) for k in (9530, 9525)]
rate = 1_000_000/101_163_869
volume = 81*(8+6*math.sqrt(2))*rate
sd = volume * math.sqrt((1-rate)/1_000_000)
assert round(100*se, 2) == .22 and round(z,1) == 2.2
assert 3 < tails[0] < 4 and 5 < tails[1] < 6
assert round(volume,3) == 13.199 and round(sd,3) == .013
print(f"Simulation comparison: z={z:.2f}, two-sided tails {tails[0]:.2f}% and {tails[1]:.2f}%, volume {volume:.5f} +/- {sd:.5f}.")
