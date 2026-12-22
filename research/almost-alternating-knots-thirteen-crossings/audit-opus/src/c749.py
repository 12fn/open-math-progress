import json,regina as R,snappy
D=json.load(open('own_rows.json'))
for k in ('12n_749','7_1','13n_4295'):
    p=json.loads(D[k]['pd_notation']);L=R.Link.fromPD(p);M=R.Link(L);M.reflect()
    print(k,'\n  J',L.jones(),'\n  AZ',L.homflyAZ(),'\n  LM',L.homflyLM(),'\n  mirror J',M.jones(),'\n  mirror AZ',M.homflyAZ(),'\n  KI homfly',D[k]['homfly_polynomial_vector'],'\n  KI kauff',D[k]['kauffman_polynomial_vector'],'\n  vol',snappy.Link(p).exterior().volume(), snappy.Link(p).signature() if 0 else '')
