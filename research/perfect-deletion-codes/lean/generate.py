from pathlib import Path
print('import Verify\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000')
for f in sorted(Path('../cert').glob('[45]-*')):
    n,q,m=f.name.split('-')
    name=f'code_{n}_{q}_{m}'
    words=[list(map(int,l.split())) for l in f.read_text().splitlines()]
    print(f'def {name} : List Word := {words}')
    print(f'theorem ok_{name} : Perfect {n} {q} {m} {name} := by\n  apply sound\n  decide +kernel')
    print(f'#print axioms ok_{name}')
    if n=='4':
        print(f'example : check {n} {q} {m} ({name}.set 0 [0,0,0,0]) = false := by decide +kernel')
