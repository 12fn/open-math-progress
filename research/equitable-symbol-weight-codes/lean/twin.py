from pathlib import Path
W=[list(map(int,r.split())) for r in Path('cert/D25.txt').read_text().splitlines()]
B=[[[i for i,w in enumerate(W) if w[c]==r] for r in range(25)] for c in (0,25)]
E=[[i for i,w in enumerate(W) if w[c]==0] for c in range(50,124)]
Path('lean/TwinData.lean').write_text(f"""import Frame
namespace Twin
open Fr
def B : List (List Block) := {B}
def E : List Block := {E}
end Twin
""")
