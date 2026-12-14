import salvage
open OMA.S_oeis_a262954
namespace A262954

namespace DivSum

theorem pell_norm {d r u w : ℕ} (ho : d%2 = 1) (hc : d.Coprime r)
    (he : d*r+u^2=2*w^2) : d%8 = 1 ∨ d%8 = 7 := by
  induction d using Nat.strong_induction_on generalizing u w with
  | h d ih =>
    by_cases ha : Allowed d 7
    · exact no_35 ha (by omega)
    unfold Allowed at ha
    push Not at ha
    obtain ⟨p,hp,hd,h₁,h₂⟩ := ha
    have hop := odd_dvd ho hd
    have hp' : Fact p.Prime := ⟨hp⟩
    have hn : ¬ IsSquare (2 : ZMod p) := by
      rw [ZMod.exists_sq_eq_two_iff (by omega)]
      tauto
    have he' := congrArg (Nat.cast : ℕ → ZMod p) he
    push_cast at he'
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul, zero_add] at he'
    have hw : (w : ZMod p) = 0 := by
      by_contra hw
      apply hn
      refine ⟨(u : ZMod p)/w, ?_⟩
      field_simp
      linear_combination -he'
    have hu : (u : ZMod p) = 0 := by simpa [hw] using he'
    obtain ⟨a,rfl⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hu
    obtain ⟨b,rfl⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hw
    have hd' : p^2 ∣ d*r := by
      apply (Nat.dvd_add_iff_left (show p^2 ∣ (p*a)^2 by rw [mul_pow]; exact dvd_mul_right ..)).mpr
      rw [he,mul_pow]
      exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
    obtain ⟨k,rfl⟩ := ((hc.of_dvd_left hd).pow_left 2).dvd_of_dvd_mul_right hd'
    have hk := odd_dvd ho (show k ∣ p^2*k from dvd_mul_left ..)
    have hlt : k < p^2*k := by
      simpa using Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ hp.one_lt (by decide : 2 ≠ 0)) (show 0 < k by omega)
    have hh := ih k hlt hk hc.coprime_mul_left (u := a) (w := b) (by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
      linear_combination he)
    have hs : p^2%8=1 := by have := square_cases p; omega
    rwa [Nat.mul_mod,hs,one_mul,Nat.mod_mod]


theorem pell_eight {u v t : ℕ} (he : u^2+v^2 = 8*t^2+1) (hv : v%2 = 0) : 8 ∣ v := by
  have h₁ := square_cases u
  have h₂ := square_cases v
  by_contra hn
  have hm : v%8=4 := by omega
  have hc : (v+1).Coprime (v-1) := by
    apply Nat.coprime_of_dvd
    intro p hp hd hd'
    have hd₂ : p ∣ 2 := by
      convert Nat.dvd_sub hd hd' using 1
      omega
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd₂
    subst p
    omega
  have h : (v+1)*(v-1)+u^2=2*(2*t)^2 := by
    have h₃ : v-1+1=v := by omega
    nlinarith
  have := pell_norm (by omega) hc h
  omega

def bright (z : Pt) := (8:ℤ) ∣ z.1 ∨ (8:ℤ) ∣ z.2

def lights (m : ℕ) := {z ∈ reps 1 m | bright z}

theorem pell_lights (t : ℕ) : lights (8*t^2+1) = reps 1 (8*t^2+1) := by
  ext z
  refine ⟨fun h => h.1, fun hz => ⟨hz,?_⟩⟩
  have h := quad_nat hz
  rw [one_mul] at h
  have := square_cases z.1.natAbs
  have := square_cases z.2.natAbs
  by_cases he : z.2.natAbs%2 = 0
  · exact .inr (Int.natCast_dvd.mpr (pell_eight h he))
  · rw [add_comm] at h
    exact .inl (Int.natCast_dvd.mpr (pell_eight h (by omega)))


theorem lights_size {m : ℕ} (hm : m%2 = 1) :
    (lights m).ncard = 2*(oriented m).ncard := by
  let s := Prod.swap '' oriented m
  have he : s = {z ∈ reps 1 m | (8:ℤ) ∣ z.1} := by
    ext z
    have h : z.swap ∈ reps 1 m ↔ z ∈ reps 1 m := by
      simp [reps,quad,add_comm]
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨h.mp hw.1,hw.2⟩
    · rintro ⟨hz,hw⟩
      exact ⟨z.swap,⟨h.mpr hz,hw⟩,rfl⟩
  have hd : Disjoint s (oriented m) := by
    rw [he,Set.disjoint_left]
    rintro z ⟨hz,hu⟩ ⟨_,hv⟩
    have h := quad_nat hz
    have hu' := (Int.natCast_dvd (m := 8)).mp hu
    have hv' := (Int.natCast_dvd (m := 8)).mp hv
    have h₁ := square_cases z.1.natAbs
    have h₂ := square_cases z.2.natAbs
    omega
  have hs : lights m = s ∪ oriented m := by
    rw [he]
    ext z
    simp [lights,oriented,bright,and_or_left]
  have hf : (oriented m).Finite := (reps_fin (by decide) _).subset fun _ h => h.1
  rw [hs,Set.ncard_union_eq hd (hf.image _) hf, two_mul]
  unfold s
  rw [Set.ncard_image_of_injective _ Prod.swap_injective]

theorem oriented_full (t : ℕ) :
    ((oriented (8*t^2+1)).ncard : ℤ) = 2*sigma 1 (8*t^2+1) := by
  have h := lights_size (show (8*t^2+1)%2=1 by omega)
  rw [pell_lights] at h
  have he := formula (.inl rfl) (show (8*t^2+1)%2=1 by omega)
  simp only [g, if_true] at he
  omega


theorem mod_five_pair {m : ℕ} (hm : m%8 = 5) {z : Pt} (hz : z ∈ reps 1 m) :
    (z.1%2=1 ∧ z.2%4=2) ∨ (z.2%2=1 ∧ z.1%4=2) := by
  obtain ⟨d,_,h⟩ := odd_swap hm hz
  cases d
  · exact .inl h
  · exact .inr h

theorem toggle {p m : ℕ} (hp : p%8 = 5) (hm : m%8 = 5) {a b : ℤ}
    (he : (a,b) ∈ reps 1 p) {z : Pt} (hz : z ∈ reps 1 m) :
    bright (act 1 a b z) ↔ ¬bright (act 1 a (-b) z) := by
  have h₁ := mod_five_pair hp he
  have h₂ := mod_five_pair hm hz
  have hmul {a b : ℤ} (ha : a%2=1) (hb : b%2=1) : a*b%2=1 := by
    rw [Int.mul_emod,ha,hb]
    decide
  have hmul' {a b : ℤ} (ha : a%4=2) (hb : b%4=2) : a*b%2=0 := by
    rw [Int.mul_emod,show a%2=0 by omega,zero_mul]; decide
  have hmul'' {a b : ℤ} (ha : a%4=2) (hb : b%2=1) : a*b%4=2 := by
    rw [mul_comm]; exact mod_four hb ha
  simp only [bright,act,Nat.cast_one,one_mul,neg_mul] at *
  rcases h₁ with ⟨ha,hb⟩|⟨hb,ha⟩ <;> rcases h₂ with ⟨hu,hv⟩|⟨hv,hu⟩
  · have := hmul ha hu
    have := hmul' hb hv
    have := mod_four ha hv
    have := hmul'' hb hu
    omega
  · have := hmul ha hv
    have := hmul' hb hu
    have := mod_four ha hu
    have := hmul'' hb hv
    omega
  · have := hmul hb hu
    have := hmul' ha hv
    have := mod_four hb hv
    have := hmul'' ha hu
    omega
  · have := hmul hb hv
    have := hmul' ha hu
    have := mod_four hb hu
    have := hmul'' ha hv
    omega


theorem light_common {p m : ℕ} (hp : p.Prime) (ho : p%2=1) :
    ({z ∈ reps 1 (p*m) | common p z} ∩ {z | bright z}).ncard =
      if p ∣ m then (lights (m/p)).ncard else 0 := by
  have hp' : (p:ℤ) ≠ 0 := by have := hp.pos; positivity
  have hc : Nat.Coprime 8 p := by
    exact (show Nat.Coprime 2 p from Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 3
  have hb (v : ℤ) : (8:ℤ) ∣ p*v ↔ (8:ℤ) ∣ v := by
    rw [show (8:ℤ) = ((8:ℕ):ℤ) by rfl, Int.natCast_dvd,Int.natAbs_mul,
      Int.natAbs_natCast,hc.dvd_mul_left,Int.natCast_dvd]
  have hb' (z : Pt) : bright (scale p z) ↔ bright z := by simp only [bright,scale,hb]
  have h (z : Pt) : scale p z ∈ reps 1 (p*m) ↔ (p:ℤ)*quad 1 z = m := by
    change ((p:ℤ)*z.1)^2 + (↑(1:ℕ):ℤ)*((p:ℤ)*z.2)^2 = ↑(p*m) ↔ _
    rw [Nat.cast_mul,show ((p:ℤ)*z.1)^2+(↑(1:ℕ):ℤ)*((p:ℤ)*z.2)^2 = p*(p*quad 1 z)
      by unfold quad; ring]
    exact mul_right_inj' hp'
  split
  · rename_i hd
    have h₁ (w : Pt) : scale p w ∈ reps 1 (p*m) ↔ w ∈ reps 1 (m/p) := by
      rw [h]
      change (p:ℤ)*quad 1 w = m ↔ quad 1 w = ↑(m/p)
      have he : (p:ℤ)*↑(m/p:ℕ) = m := by exact_mod_cast Nat.mul_div_cancel' hd
      rw [← mul_right_inj' hp' (b := quad 1 w) (c := ↑(m/p:ℕ)),he]
    have he : {z ∈ reps 1 (p*m) | common p z} ∩ {z | bright z} = scale p '' lights (m/p) := by
      ext z
      constructor
      · rintro ⟨⟨hz,⟨u,hu⟩,⟨v,hv⟩⟩,hs⟩
        have he : scale p (u,v) = z := Prod.ext hu.symm hv.symm
        exact ⟨_,⟨(h₁ (u,v)).mp (by rwa [he]),(hb' (u,v)).mp (by rw [he]; exact hs)⟩,he⟩
      · rintro ⟨w,⟨hw,hs⟩,rfl⟩
        exact ⟨⟨(h₁ w).mpr hw,dvd_mul_right ..,dvd_mul_right ..⟩,(hb' w).mpr hs⟩
    rw [he,Set.ncard_image_of_injective _ (scale_inj hp.pos)]
  · rename_i hd
    have he := common_size (c := 1) (m := m) hp
    rw [if_neg hd,Set.ncard_eq_zero ((reps_fin (by decide) _).subset (fun _ h => h.1))] at he
    simp [he]


theorem lights_rec {p m : ℕ} (hp : p.Prime) (hp₅ : p%8=5) (hm : m%8=5) :
    (lights (p*m)).ncard + (if p ∣ m then (lights (m/p)).ncard else 0) = g 1 m := by
  obtain ⟨a,b,he,ha⟩ := split_sign (.inl rfl) hp (by omega) (by simp [valid,hp₅])
  let L := {z | bright z}
  let A (v : ℤ) := reps 1 m ∩ act 1 a v ⁻¹' L
  have hf (v) : (A v).Finite := (reps_fin (by decide) _).subset fun _ h => h.1
  have hd : Disjoint (A b) (A (-b)) := by
    rw [Set.disjoint_left]
    exact fun _ hu hv => (toggle hp₅ hm he hu.1).mp hu.2 hv.2
  have hu : A b ∪ A (-b) = reps 1 m := by
    ext z
    refine ⟨fun h => h.elim (fun h => h.1) (fun h => h.1),fun hz => ?_⟩
    by_cases h : bright (act 1 a (-b) z)
    · exact .inr ⟨hz,h⟩
    · exact .inl ⟨hz,(toggle hp₅ hm he hz).mpr h⟩
  have h := Set.ncard_union_add_ncard_inter (act 1 a b '' A b)
    (act 1 a (-b) '' A (-b)) ((hf b).image _) ((hf (-b)).image _)
  rw [Set.ncard_image_of_injective _ (act_inj hp.pos he),
    Set.ncard_image_of_injective _ (act_inj hp.pos (by rwa [neg_sq] :
      a^2+↑(1:ℕ)*(-b)^2 = (p:ℤ))),← Set.ncard_union_eq hd (hf _) (hf _), hu] at h
  unfold A at h
  rw [Set.image_inter_preimage, Set.image_inter_preimage,
    ← Set.union_inter_distrib_right,← Set.inter_inter_distrib_right,
    split_union hp he ha,split_inter hp (by omega) he ha,light_common hp (by omega)] at h
  exact h

theorem oriented_rec {p m : ℕ} (hp : p.Prime) (hp₅ : p%8=5) (hm : m%8=5) :
    ((oriented (p*m)).ncard:ℤ) + (if p ∣ m then ((oriented (m/p)).ncard:ℤ) else 0)
      = 2*sigma 1 m := by
  have ho : (p*m)%2=1 := by rw [Nat.mul_mod,show p%2=1 by omega,show m%2=1 by omega]
  have h := lights_rec hp hp₅ hm
  have hh := formula (.inl rfl) (show m%2=1 by omega)
  rw [if_pos rfl] at hh
  rw [lights_size ho] at h
  split
  · rename_i hd
    rw [if_pos hd,lights_size (odd_dvd (by omega : m%2=1) (Nat.div_dvd_of_dvd hd))] at h
    omega
  · rename_i hd
    rw [if_neg hd] at h
    omega


theorem oriented_sharp {m : ℕ} (hm : m%8=1) :
    |((oriented m).ncard:ℤ) - sigma 1 m| ≤ sigma 2 m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have ho : m%2=1 := by omega
    by_cases hf : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p%8=5
    · obtain ⟨p,hp,⟨a,rfl⟩,hp₅⟩ := hf
      have ha : a%8 = 5 := by rw [Nat.mul_mod,hp₅] at hm; omega
      have h₁ := oriented_rec hp hp₅ ha
      have h₂ := sigma_rec hp (by omega) (show a%2=1 by omega) 1
      have h₃ := sigma_rec hp (by omega) (show a%2=1 by omega) 2
      simp [chi,valid,hp₅] at h₂ h₃
      by_cases hd : p ∣ a
      · simp only [if_pos hd] at h₁ h₂ h₃
        have hlt : a < p*a := by nlinarith [hp.two_le,show 0 < a by omega]
        have he : a/p%8=1 := by
          have hh : p*(a/p)%8=5 := by rw [Nat.mul_div_cancel' hd,ha]
          rw [Nat.mul_mod,hp₅] at hh
          omega
        have hh := ih _ (lt_of_le_of_lt (Nat.div_le_self ..) hlt) he
        rw [abs_le] at hh ⊢
        omega
      · simp only [if_neg hd] at h₁ h₂ h₃
        rw [abs_le]
        omega
    · push Not at hf
      have h₁ := compare_sigma ho hf
      have h₂ := lights_size ho
      have h₃ := Set.ncard_le_ncard (show lights m ⊆ reps 1 m from fun _ h => h.1)
        (reps_fin (by decide) _)
      have h₄ := formula (.inl rfl) ho
      simp only [g,if_true] at h₄
      rw [abs_le]
      omega

end DivSum
end A262954
