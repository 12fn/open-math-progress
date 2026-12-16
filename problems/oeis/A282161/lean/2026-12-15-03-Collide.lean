import SumG
namespace A282161.Box
open Finset
abbrev Triple := ℕ × ℕ × ℕ
abbrev Two := Triple × Triple
def W (v : Triple) := 6*v.1^4+9*v.2.1^2+45*v.2.2^2

def diff (x y : ℕ) := ((x:ℤ)-y).natAbs
def orient (x y : ℕ) : ℤ := if x < y then -((x:ℤ)+y) else (x:ℤ)+y
lemma reconstruct {x y x' y' : ℕ} (hd : diff x y = diff x' y')
    (he : orient x y = orient x' y') : x=x' ∧ y=y' := by
  unfold diff at hd
  unfold orient at he
  split_ifs at he <;> omega

lemma line_eq (x y : ℕ) : (diff x y:ℤ)*orient x y=(x:ℤ)^2-y^2 := by
  unfold diff orient
  split
  · rw [show (↑((x:ℤ)-y).natAbs:ℤ)=(y:ℤ)-x by omega]
    ring
  · rw [show (↑((x:ℤ)-y).natAbs:ℤ)=(x:ℤ)-y by omega]
    ring

def A (v : Two) := 9*diff v.1.2.1 v.2.2.1
def B (v : Two) := 45*diff v.1.2.2 v.2.2.2
def U (v : Two) := orient v.1.2.1 v.2.2.1
def V (v : Two) := orient v.1.2.2 v.2.2.2
def G (v : Two) := (A v).gcd (B v)
def first (v : Two) := v.1.1
def second (v : Two) := v.2.1

lemma recover {i j : Two} (hf : first i=first j) (hs : second i=second j)
    (ha : A i=A j) (hb : B i=B j) (hu : U i=U j) (hv : V i=V j) : i=j := by
  unfold A at ha
  unfold B at hb
  obtain ⟨h₁,h₂⟩ := reconstruct (Nat.eq_of_mul_eq_mul_left (by decide : 0<9) ha) hu
  obtain ⟨h₃,h₄⟩ := reconstruct (Nat.eq_of_mul_eq_mul_left (by decide : 0<45) hb) hv
  exact Prod.ext (Prod.ext hf (Prod.ext h₁ h₃)) (Prod.ext hs (Prod.ext h₂ h₄))

lemma equation (v : Two) (h : W v.1=W v.2) :
    (A v:ℤ)*U v+(B v:ℤ)*V v=6*((second v:ℤ)^4-(first v:ℤ)^4) := by
  unfold A B U V first second
  push_cast
  rw [mul_assoc,mul_assoc (45:ℤ),line_eq,line_eq]
  unfold W at h
  zify at h
  linarith

lemma allowed (v : Two) (h : W v.1=W v.2) : roots (G v) (second v) (first v) := by
  unfold roots
  rw [← equation v h]
  exact dvd_add (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)) _)
    (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)) _)

lemma diag (v : Two) (h : W v.1=W v.2) (hg : G v=0) : v.1=v.2 := by
  have ha := Nat.gcd_dvd_left (A v) (B v)
  have hb := Nat.gcd_dvd_right (A v) (B v)
  unfold G at hg
  rw [hg,zero_dvd_iff] at ha hb
  unfold A diff at ha
  unfold B diff at hb
  have he : v.1.2=v.2.2 := Prod.ext (by omega) (by omega)
  unfold W at h
  rw [he] at h
  have h' : v.1.1^4=v.2.1^4 := by omega
  exact Prod.ext (Nat.pow_left_injective (by decide : 4≠0) h') he

def fits (R L : ℕ) (v : Triple) : Prop :=
  v.1<R ∧ 9*v.2.1 ≤ L ∧ 45*v.2.2 ≤ L

lemma limits {R L : ℕ} (v : Two) (h₁ : fits R L v.1) (h₂ : fits R L v.2) :
    A v ≤ L ∧ B v ≤ L ∧ -(L:ℤ) ≤ U v ∧ U v ≤ L ∧ -(L:ℤ) ≤ V v ∧ V v ≤ L := by
  unfold fits at *
  unfold A B diff U V orient
  split_ifs <;> omega

lemma gcd_bound {R L : ℕ} (v : Two) (h₁ : fits R L v.1) (h₂ : fits R L v.2) :
    G v ≤ L := by
  obtain ⟨ha,hb,-⟩ := limits v h₁ h₂
  unfold G
  by_cases h : A v=0
  · simpa [h] using hb
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.gcd_dvd_left _ _)).trans ha
end A282161.Box
