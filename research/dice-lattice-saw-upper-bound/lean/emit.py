"""Encode small.cert and cache coordinate lookups. Both are checked by Lean."""
def rot(v):
    x,y = v
    return -y,x+y

def points():
    ring = []
    for r in range(1,7):
        a = [(r-i,i) for i in range(r)]
        for _ in range(6):
            ring.extend(a)
            a = list(map(rot,a))
    return ring+[(0,0)]

def emit_moves():
    board = points()
    with open('lean/Moves.lean','w') as f:
        print('import Verify\nnamespace Dice\n\nabbrev Pt := ℤ × ℤ\n',file=f)
        print('def board : List Pt := [',file=f)
        print(',\n'.join('  '+', '.join(map(str,board[k:k+6])) for k in range(0,127,6))+']',file=f)
        print('\ndef pt (i : Nat) : Pt := board.getD i (0,0)\n',file=f)
        moves = []
        for d in range(6):
            for v in [(d+1)%6,(d-1)%6]:
                if d == 3 or (d,v) == (2,3):
                    continue
                a,b = board[d]
                c,e = board[v]
                code = 0
                for j,(x,y) in enumerate(board[:126]):
                    image = a*(1+x)+c*y,b*(1+x)+e*y
                    code += (board.index(image) if image in board else 127) << (7*j)
                moves.append(f'  ⟨{len(moves)}, {d}, {v}, 0x{code:x}⟩')
        print('def moves : List Move := [\n'+',\n'.join(moves)+']\n\nend Dice',file=f)

def emit_cert():
    rows=[]
    for line in open('small.cert'):
        mask,w,*edges = line.split()
        mem = [j for j in range(126) if int(mask,16)>>j&1]
        edgeword = sum(max(0,int(e)-1) << (16*i) for i,e in enumerate(edges))
        rows.append(f'.leaf ⟨{mem}, {w}, 0x{edgeword:x}⟩')
    def tree(a,indent='  '):
        if len(a)==1:
            return a[0]
        j='\n'+indent
        return '.node'+j+'('+tree(a[::2],indent+' ')+')'+j+'('+tree(a[1::2],indent+' ')+')'
    with open('lean/Certificate.lean','w') as f:
        print('import Limit\nimport Mutations\nnamespace Dice\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 4096',file=f)
        for i in range(64):
            print(f'def part{i} : Tree :=\n  '+tree(rows[i::64]),file=f)
        print('def witness : Tree :=\n  '+tree([f'part{i}' for i in range(64)]),file=f)
        print('def top : Nat := 2799798 ^ 2 - 1\ndef bot : Nat := 10^12',file=f)
        step = 256
        for lo in range(0,len(rows),step):
            size = min(step,len(rows)-lo)
            print(f'theorem run{lo} : block moves witness 3447 top bot {lo} {size} := by decide +kernel',file=f)
        print("""
theorem all_rows : Correct witness 3447 top bot := by
  refine ⟨by decide, by decide +kernel, ?_⟩
  intro i hi""",file=f)
        for lo in range(0,len(rows),step):
            if lo+step<len(rows):
                print(f'  by_cases h{lo} : i < {lo+step}\n  · exact of_block run{lo} (by omega) (by omega)',file=f)
            else:
                print(f'  exact of_block run{lo} (by omega) (by omega)',file=f)
        print("""
theorem broken : valid moves (damage witness) 3447 top bot 0 = false := by decide +kernel
#print axioms broken

theorem dice_upper : mu < (2799798 : ℝ) / 1000000 := by
  apply mu_lt all_rows (by decide +kernel) (by decide +kernel) (by norm_num)
  norm_num [top,bot]

theorem target : mu < (2801160 : ℝ) / 1000000 :=
  dice_upper.trans (by norm_num)

#print axioms connective_limit
#print axioms dice_upper
#print axioms target
end Dice""",file=f)
if __name__=='__main__':
    emit_moves()
    emit_cert()
