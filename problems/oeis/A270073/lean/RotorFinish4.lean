import RotorReduce4
namespace FourSquareRefinement.Rotor
open Quaternion
variable {p n m : ℕ}
variable {w v t a b : ℍ[ℤ]} {s r : ℤ}

structure Terminal (n : ℕ) (s : ℤ) (u : ℤ × ℍ[ℤ]) : Prop where
  positive : 0<u.1
  upper : u.1≤ s
  divides : u.1 ∣ (n:ℤ)
  norm : normSq u.2=(n:ℤ)*u.1

theorem finish {s : ℤ} {t : ℍ[ℤ]} (hs : 0<s) (ht : normSq t=(n:ℤ)*s) :
    Terminal n s (reduce n s t) := by
  by_cases hd : s ∣ (n:ℤ)
  · rw [stop hd]
    exact ⟨hs,le_rfl,hd,ht⟩
  obtain ⟨hl,hu⟩ := strict hs ht hd
  rw [step hs ht hd]
  have h := finish hl (next_norm hs ht)
  exact ⟨h.positive,h.upper.trans hu.le,h.divides,h.norm⟩
termination_by s.toNat
decreasing_by omega

theorem retains {s : ℤ} {t b : ℍ[ℤ]} (hw : normSq w=n) (hs : 0<s) (ht : normSq t=(n:ℤ)*s)
    (he : t=w*b) : ∃ e : ℍ[ℤ], (reduce n s t).2=w*e := by
  by_cases hd : s ∣ (n:ℤ)
  · rw [stop hd]
    exact ⟨b,he⟩
  obtain ⟨hl,hu⟩ := strict hs ht hd
  rw [step hs ht hd]
  exact retains hw hl (next_norm hs ht) (keep hw he s)
termination_by s.toNat
decreasing_by omega

lemma extraction (hn : 0<n) (hw : normSq w=n) (hs : 0<s) (ht : normSq t=(n:ℤ)*s)
    (he : t=w*b) :
    ∃ e : ℍ[ℤ], normSq e=(reduce n s t).1 ∧
      (reduce n s t).2*star e=(reduce n s t).1 • w := by
  obtain ⟨e,hee⟩ := retains hw hs ht he
  have h := (finish hs ht).norm
  rw [hee,map_mul,hw] at h
  have heq := mul_left_cancel₀ (show (n:ℤ)≠0 by positivity) h
  exact ⟨e,heq,by rw [hee,mul_assoc,self_mul_star,heq,mul_coe_eq_smul]⟩


end FourSquareRefinement.Rotor
