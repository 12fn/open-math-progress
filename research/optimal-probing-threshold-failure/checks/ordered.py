"""Generate unnormalized strict-TP2 weights, in increasing success order."""
import json
w = [2,497,2,497,2]
# Exponents shifted by a row constant for nonnegativity.
print(json.dumps([[w[j]*100000**((i-2)*(j-2)+2*abs(i-2))
                   for j in range(5)] for i in range(5)],indent=2))
