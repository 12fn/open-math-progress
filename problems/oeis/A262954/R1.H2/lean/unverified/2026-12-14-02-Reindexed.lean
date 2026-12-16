import KeyShape
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}
variable {z₃ z₄ : Index} {h₀ : ℤ} {G : ℕ} {F₀ : Finset ℤ}
variable {z z' : Index × Index}
variable {J₀ : ℕ × ℕ × ℤ} {R₀ : Finset (Index × Index)}

def grouped (n D W G : ℕ) (t : ℝ) (F : Finset ℤ) :=
  let R := surviving n D W G t F
  ∑ J∈R.image pairKey, signedKey n D R J

def keyPressure (n w : ℕ) :=
  ∃ d ∈ transition (spanT n), ∃ z ∈ tones d (windowAt n w),
    ∀ F : Finset ℤ, F.card≤detCap (bits n) w →
      2*marginAt w^2 < grouped n d (windowAt n w) (smallG (bits n) w) (freq z) F

theorem pressure_of (hs : shallow n (2*spanT n)) (hp : detPersistent n w) :
    keyPressure n w := by
  obtain ⟨d,hd,z,hz,h⟩ := hp
  have hl := (mem_Icc.mp hd).2
  have hh : shallow n d := fun p hp h => hs p hp (h.trans hl)
  refine ⟨d,hd,z,hz,fun F hf => ?_⟩
  unfold grouped
  exact (h F hf).trans_eq (by_keys hh (filter_subset ..))

theorem pressure_case (hc : candidate n) (hw : 512≤rankBits n) :
    n∈flaggedAll (bits n) (rankBits n) ∨
    (n∈strong (bits n) (rankBits n) ∧ keyPressure n (rankBits n)) := by
  have h := coupled_of hc hw
  refine h.imp_right fun he => And.intro he.1 ?_
  have hs := hc.2.2.1
  exact pressure_of hs (det_persist (make_large (n:=n) (by omega)) hw rfl hs he.2)

def flaggedInput (n : ℕ) := n∈flaggedAll (bits n) (rankBits n)
def longNegative (n : ℕ) := n∈strong (bits n) (rankBits n)
def obstruction (n : ℕ) := Twist.emptyCase n ∨ Twist.loneCase n

theorem reduceCases {f g u : ℕ → Prop}
    (hp : ∀ n, candidate n → 512≤rankBits n → f n ∨ (g n ∧ u n)) :
    (∀ n : ℕ, 3000<n → GoalAt n) ↔
    (∀ n : ℕ, 100000000<n → candidate n → rankBits n<512 → ¬obstruction n) ∧
    (∀ n : ℕ, 100000000<n → candidate n → 512≤rankBits n → f n → ¬obstruction n) ∧
    (∀ n : ℕ, 100000000<n → candidate n → 512≤rankBits n → ¬f n →
      g n → u n → ¬obstruction n) := by
  rw [reduced]
  constructor
  · intro h
    exact ⟨fun n hn hc _ => h n hn hc,fun n hn hc _ _ => h n hn hc,
      fun n hn hc _ _ _ _ => h n hn hc⟩
  rintro ⟨h₁,h₂,h₃⟩ n hn hc
  rcases lt_or_ge (rankBits n) 512 with hw|hw
  · exact h₁ n hn hc hw
  refine Classical.byCases (p:=f n) (fun h => ?_) (fun h => ?_)
  · apply h₂ n hn hc hw
    assumption
  have ht := hp n hc hw
  apply h₃ n hn hc hw
  · assumption
  · exact (ht.resolve_left h).1
  · exact (ht.resolve_left h).2

theorem reduceKeys :
    (∀ n : ℕ, 3000<n → GoalAt n) ↔
    (∀ n : ℕ, 100000000<n → candidate n → rankBits n<512 → ¬obstruction n) ∧
    (∀ n : ℕ, 100000000<n → candidate n → 512≤rankBits n → flaggedInput n → ¬obstruction n) ∧
    (∀ n : ℕ, 100000000<n → candidate n → 512≤rankBits n → ¬flaggedInput n →
      longNegative n → keyPressure n (rankBits n) → ¬obstruction n) :=
    reduceCases (f:=flaggedInput) (g:=longNegative) (u:=fun n => keyPressure n (rankBits n))
      (fun _ hc hw => pressure_case hc hw)

end
end A262954.Window

