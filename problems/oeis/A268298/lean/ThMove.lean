import ThIsolate
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma th_row_index {k m : ℕ} (r : TmRow k m) {f g : ℕ} (hf : 1<f) (he : f*g=r.M) :
    ∃ j, r.x j=min (3^(k+1)*g) f := by
  have h : (f,g) ∈ tmTerms r.M :=
    mem_erase.mpr ⟨fun h => hf.ne' (congrArg Prod.fst h),
      Nat.mem_divisorsAntidiagonal.mpr ⟨he,(Nat.zero_lt_of_lt r.large).ne'⟩⟩
  obtain ⟨j,hj⟩ := r.e.surjective ⟨_,h⟩
  exact ⟨j,by rw [TmRow.x,hj]⟩

lemma th_move {k m p : ℕ} (r : TmRow k m) (hp : p.Prime) (hd : p∣r.M)
    (j : Fin m) (hj : p<r.x j) : ∃ l, r.x j ≤ p*r.x l ∧ p*r.x l ≤ r.y j := by
  let f := (r.e j).val.1
  let g := (r.e j).val.2
  let t := 3^(k+1)
  have he : f*g=r.M := (tm_row_props r j).2.2
  have hj' : p<f := hj.trans_le (min_le_right _ _)
  have hp' := hp.pos
  change ∃ l, min (t*g) f ≤ p*r.x l ∧ p*r.x l ≤ max (t*g) f
  rw [←he] at hd
  rcases hp.dvd_mul.mp hd with hf|hg
  · obtain ⟨u,hu⟩ := hf
    have hu' : 1<u := (Nat.mul_lt_mul_left hp').mp (by rw [mul_one,←hu];exact hj')
    obtain ⟨l,hl⟩ := th_row_index (g:=p*g) r hu' (by rw [←he,hu];ring)
    refine ⟨l,?_⟩
    rw [hl,mul_min,←hu,show p*(3^(k+1)*(p*g))=p*p*(t*g) by unfold t;ring]
    exact ⟨min_le_min (Nat.le_mul_of_pos_left _ (by positivity)) le_rfl,
      (min_le_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨u,hu⟩ := hg
  obtain ⟨l,hl⟩ := th_row_index (f:=p*f) (g:=u) r
    (hp.one_lt.trans (hj'.trans_le (Nat.le_mul_of_pos_left _ hp'))) (by rw [←he,hu];ring)
  refine ⟨l,?_⟩
  rw [hl,mul_min,show p*(3^(k+1)*u)=t*g by unfold t;rw [hu];ring]
  exact ⟨min_le_min le_rfl ((Nat.le_mul_of_pos_left f hp').trans (Nat.le_mul_of_pos_left _ hp')),
    (min_le_left _ _).trans (le_max_left _ _)⟩
