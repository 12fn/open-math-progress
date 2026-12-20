"""Generate separate Lean modules so that a full check fits the memory limit."""
from pathlib import Path
import sys

out = Path("lean/Big")
out.mkdir(exist_ok=True)
def emit(name,body):
    (out / (name+".lean")).write_text(body+'\nend Dice.Big\n')

def tree(rows, offset='  '):
    if isinstance(rows[0],int) and len(rows)<=8:
        word = sum(a << (320*i) for i,a in enumerate(rows))
        return f'.pack 0x{word:x}'
    if len(rows)==1:
        return rows[0]
    s='\n'+offset
    return '.node'+s+'('+tree(rows[::2],offset+' ')+')'+s+'('+tree(rows[1::2],offset+' ')+')'

def joins(items):
    if len(items)==1:
        return items[0]
    h = len(items)//2
    return '(joinSeg '+joins(items[:h])+' '+joins(items[h:])+')'

def data(src):
    rows=[]
    for line in open(src):
        mask,w,*edges=line.split()
        mem = [j for j in range(126) if int(mask,16)>>j&1]
        word = sum(max(0,int(e)-1) << (16*i) for i,e in enumerate(edges))
        code = len(mem) + sum(x << (4+7*i) for i,x in enumerate(mem))
        rows.append(code + (int(w)<<128) + (word<<176))
    if len(rows)!=48000:
        raise ValueError("wrong row count")
    for i in range(32):
        body = 'import Verify\nnamespace Dice.Big\nnoncomputable section\n'
        for j in range(i,1024,32):
            body+=f'def t{j} : Tree :=\n  '+tree(rows[j::1024])+'\n'
        body+=f'def u{i} : Tree :=\n  '+tree([f't{j}' for j in range(i,1024,32)])+'\nend\n'
        emit(f'Data{i}',body)

def proofs(num):
    prefix = 'import Moves\n'+''.join(f'import Big.Data{i}\n' for i in range(32))
    emit('Table',prefix+'namespace Dice.Big\nnoncomputable def table : Tree :=\n  '+
         tree([f'u{i}' for i in range(32)])+f"""
def p : Nat := {num} ^ 2 - 1
def q : Nat := 10^12

def Seg (a b : Nat) : Prop :=
  ∀ i, a ≤ i → i < b → valid moves table 48000 p q i

theorem joinSeg {{a b c : Nat}} (l : Seg a b) (r : Seg b c) : Seg a c := by
  intro i lo hi
  by_cases h : i < b
  · exact l i lo h
  · exact r i (by omega) hi

theorem singleSeg {{a : Nat}} (h : block moves table 48000 p q a 250) : Seg a (a+250) :=
  fun _ lo hi => of_block h lo hi
""")
    for i in range(32):
        a=i*1500
        body = 'import Big.Table\nnamespace Dice.Big\nset_option maxRecDepth 4096\nset_option maxHeartbeats 4000000\n'
        for j in range(a,a+1500,250):
            body+=f'theorem b{j} : block moves table 48000 p q {j} 250 := by decide +kernel\n'
        body+=f'theorem s{i} : Seg {a} {a+1500} :=\n  '+joins([f'(singleSeg b{j})' for j in range(a,a+1500,250)])+'\n'
        emit(f'Check{i}',body)
    prefix = 'import Limit\n'+''.join(f'import Big.Check{i}\n' for i in range(32))
    emit('Result',prefix+'namespace Dice.Big\n\ntheorem whole : Seg 0 48000 :=\n  '+
         joins([f's{i}' for i in range(32)])+f"""
theorem certified : Correct table 48000 p q := by
  exact ⟨by decide, by decide +kernel, fun i hi => whole i (Nat.zero_le _) hi⟩

theorem dice_upper : mu < ({num} : ℝ) / 1000000 := by
  apply mu_lt certified (by decide +kernel) (by decide +kernel) (by norm_num)
  norm_num [p,q]

theorem target : mu < (2801160 : ℝ) / 1000000 :=
  dice_upper.trans (by norm_num)

#print axioms connective_limit
#print axioms dice_upper
#print axioms target""")

if __name__ == '__main__':
    data(sys.argv[1])
    proofs(int(sys.argv[2]))
