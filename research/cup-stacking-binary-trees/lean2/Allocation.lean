import Fingerprint
import Donor
namespace Cup.Rows
open Multiset Large

structure Vec where
  size : ℕ
  value : ℕ

def vec (p : Multiset ℕ) : Vec := ⟨p.card,code p⟩

def tag (n a : ℕ) : Vec := ⟨n,n*bin a⟩
def plus (x y : Vec) : Vec := ⟨x.size+y.size,x.value+y.value⟩
def mul (n : ℕ) (x : Vec) : Vec := ⟨n*x.size,n*x.value⟩
def nil : Vec := ⟨0,0⟩

@[simp] lemma vec_zero : vec 0 = nil := by simp [vec,nil]
@[simp] lemma vec_add (a b) : vec (a+b) = plus (vec a) (vec b) := by simp [vec,plus]
@[simp] lemma vec_mul (n : ℕ) (a) : vec (n • a) = mul n (vec a) := by simp [vec,mul,code_scale]
@[simp] lemma vec_rep (n a) : vec (replicate n a) = tag n a := by simp [vec,tag,code_rep]
@[simp] lemma plus_nil (x : Vec) : plus x nil = x := by simp [plus,nil]
@[simp] lemma nil_plus (x : Vec) : plus nil x = x := by simp [plus,nil]

def same (x y : Vec) := x.value == y.value && x.size == y.size && decide (x.size < B)

lemma same_sound {p q} (h : same (vec p) (vec q) = true) : p = q := by
  simp only [same,vec,Bool.and_eq_true,beq_iff_eq] at h
  exact code_inj (of_decide_eq_true h.2) (by rw [← h.1.2];exact of_decide_eq_true h.2) h.1.1

lemma Packed.add {w p q r s} (a : Packed w p r) (b : Packed w q s) :
    Packed w (p+q) (r+s) := by
  induction a with
  | nil => simpa using b
  | put t x h _ ih =>
    rw [add_assoc,cons_add]
    exact .put t x h ih

lemma batch {w x : ℕ} {p : Multiset ℕ} (n : ℕ) (h : x + Multiset.sum p = w) :
    Packed w (n • p) (replicate n x) := by
  induction n with
  | zero => simp;exact .nil
  | succ n ih =>
    rw [succ_nsmul,replicate_succ,add_comm]
    exact .put p x h ih

/-- A packet list in 16-bit fields (8 each for size and count).
A batch has a preload byte, a 32-bit multiplicity and a byte giving
the number of distinct packet sizes, followed by those fields. -/
def parts : ℕ → ℕ → ℕ × Vec
  | 0,_ => (0,nil)
  | k+1,z =>
    let t := parts k (z >>> 16)
    let a := z % 256
    let n := (z >>> 8) % 256
    (n*a+t.1,plus (tag n a) t.2)

lemma parts_sound (k z : ℕ) :
    ∃ p : Multiset ℕ, parts k z = (p.sum,vec p) := by
  induction k generalizing z with
  | zero => exact ⟨0,by simp [parts]⟩
  | succ k ih =>
    obtain ⟨p,hp⟩ := ih (z >>> 16)
    refine ⟨replicate ((z >>> 8) % 256) (z%256)+p,?_⟩
    simp [parts,hp]

structure Result where
  ok : Bool
  packets : Vec
  receivers : Vec

def run (w : ℕ) : List ℕ → Result
  | [] => ⟨true,nil,nil⟩
  | z :: zs =>
    let t := run w zs
    let k := (z >>> 40) % 256
    let a := parts k (z >>> 48)
    let x := z % 256
    let n := (z >>> 8) % 4294967296
    ⟨x+a.1 == w && t.ok, plus (mul n a.2) t.packets, plus (tag n x) t.receivers⟩

lemma run_sound (w : ℕ) (zs : List ℕ) (h : (run w zs).ok = true) :
    ∃ p r, Packed w p r ∧ (run w zs).packets = vec p ∧ (run w zs).receivers = vec r := by
  induction zs with
  | nil => exact ⟨0,0,.nil,by simp [run],by simp [run]⟩
  | cons z zs ih =>
    obtain ⟨p,hp⟩ := parts_sound ((z >>> 40) % 256) (z >>> 48)
    simp only [run,hp,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨q,r,t,hq,hr⟩ := ih h.2
    have b := batch ((z >>> 8) % 4294967296) (p := p) h.1
    refine ⟨_,_,Packed.add b t,?_,?_⟩ <;> simp only [run,hp,hq,hr,vec_add,vec_rep,vec_mul]

def check (w : ℕ) (p r : Vec) (zs : List ℕ) :=
  let t := run w zs
  t.ok && same t.packets p && same t.receivers r

lemma check_sound {w p r zs} (h : check w (vec p) (vec r) zs = true) :
    Packed w p r := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨q,s,b,hq,hs⟩ := run_sound w zs h.1.1
  rwa [← same_sound (hq ▸ h.1.2 : same (vec q) (vec p) = true),
    ← same_sound (hs ▸ h.2 : same (vec s) (vec r) = true)]

end Cup.Rows
