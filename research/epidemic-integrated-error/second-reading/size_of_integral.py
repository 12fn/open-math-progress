"""Test of 5(f) in ../small-seeds.md: I - (1/w - 1/lambda) log(1/c_0) stays bounded.
Prints this difference for seeds from c_0 = 0.95 down to e^-100000. A dash means that the seed is not
admissible. Floating point, not a proof."""
from networks import NETWORKS, Network, one_node

ELL = (.05, .7, 3, 20, 59, 1000, 1e5)
print("I minus the main term. Columns: log(1/c_0) = " + ", ".join(f"{e:g}" for e in ELL))
largest = 0
for name, (weights, rates) in NETWORKS.items():
    print(name)
    for eps in (1e-1, 1e-2, 1e-3, 1e-4):
        net = Network(weights, rates, eps)
        for label, shape in (("parallel", None), ("first node", one_node(net.n, 0)),
                             ("last node", one_node(net.n, net.n - 1))):
            row = []
            for ell in ELL:
                result = net.run(ell, shape)
                if result is None:
                    row.append("      -")
                else:
                    difference = result["I"] - result["main"]
                    largest = max(largest, abs(difference))
                    row.append(f"{difference:7.4f}")
                    assert abs(result["quadrature"]) < 1e-5 * (1 + result["main"])
            print(f"  R_0-1 = {eps:.0e}  {label:10s} " + " ".join(row))
print(f"largest size: {largest:.4f}")
assert largest < 1

net = Network(*NETWORKS["path, curing rates 1, 1.7, 0.6"], 1e-3)
one, two = net.run(59.9), net.run(59.9, skip=50)
print(f"exact linear start against plain integration: {abs(one['I'] - two['I']):.1e}")
assert abs(one["I"] - two["I"]) < 1e-6
