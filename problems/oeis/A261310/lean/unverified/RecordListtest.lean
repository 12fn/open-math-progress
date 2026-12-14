import SmallAlphabet
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

inductive Records (u : ℕ) : ℕ → List ℕ → Prop
  | start : Records u u []
  | idle {t : ℕ} {l : List ℕ} (h : Records u t l) (hg : g t = 1) : Records u (t+1) l
  | hit {t : ℕ} {l : List ℕ} (h : Records u t l) (hg : 1 < g t) : Records u (t+1) (g t :: l)

namespace Records
variable {u t : ℕ} {l x y : List ℕ}

theorem le (h : Records u t l) : u ≤ t := by
  induction h <;> omega

theorem size (h : Records u t l) : J t = J u+l.length := by
  induction h with
  | start => simp
  | @idle t l h hg ih => rw [J.eq_2 t,if_neg (by omega),ih,add_zero]
  | @hit t l h hg ih => rw [J.eq_2 t,if_pos hg,ih,List.length_cons,add_assoc]

theorem cut (h : Records u t l) (he : l = x++y) :
    ∃ v, Records u v y ∧ Records v t x := by
  induction h generalizing x with
  | start =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he.symm
    exact ⟨u,.start,.start⟩
  | idle _ hg ih =>
    obtain ⟨v,h1,h2⟩ := ih he
    exact ⟨v,h1,h2.idle hg⟩
  | @hit t l h hg ih =>
    cases x with
    | nil =>
      simp at he
      subst y
      exact ⟨t+1,h.hit hg,.start⟩
    | cons r x =>
      obtain ⟨rfl,hh⟩ := List.cons.inj he
      obtain ⟨v,h1,h2⟩ := ih hh
      exact ⟨v,h1,h2.hit hg⟩

theorem block (h : Records u t l) (hs : Word.segmentOf x l) :
    ∃ i j, u ≤ i ∧ j ≤ t ∧ Records i j x := by
  obtain ⟨a,b,rfl⟩ := hs
  obtain ⟨i,h1,h2⟩ := h.cut rfl
  obtain ⟨j,h3,h4⟩ := h2.cut rfl
  exact ⟨i,j,h1.le,h4.le,h3⟩

theorem mem (h : Records u t l) {r : ℕ} (hr : r ∈ l) :
    ∃ i, u ≤ i ∧ i < t ∧ 1 < g i ∧ r = g i := by
  induction h with
  | start => simp at hr
  | idle _ _ ih =>
    obtain ⟨i,h1,h2,h3,h4⟩ := ih hr
    exact ⟨i,h1,by omega,h3,h4⟩
  | @hit t l h hg ih =>
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨t,h.le,by omega,hg,rfl⟩
    obtain ⟨i,h1,h2,h3,h4⟩ := ih hr
    exact ⟨i,h1,by omega,h3,h4⟩
end Records


theorem Cycle.record_word {b n u t : ℕ} (h : Cycle b n) (hu : b < u)
    (ht : u ≤ t) (hi : t ≤ n) : ∃ l, Records u t l ∧ Word (C t) l := by
  induction t,ht using Nat.le_induction with
  | base => exact ⟨[],.start,.nil _⟩
  | succ t ht ih =>
    obtain ⟨l,hr,hw⟩ := ih (by omega)
    have hs := h.advance (hu.trans_le ht) hi
    have hg := h.pos_g (hu.trans_le ht) hi
    by_cases he : 1 < g t
    · have hx : (X t).Coprime 10 := by rw [X,add_comm,Nat.coprime_add_mul_left_left];decide
      have hd : g t ∣ X t := Nat.gcd_dvd_right _ _
      have hv : g t ∣ a (t+1) :=
        (Nat.dvd_add_iff_left (dvd_refl (g t))).mpr
          (hs.symm ▸ (Nat.gcd_dvd_left (a t) (X t) : g t ∣ a t))
      refine ⟨g t::l,hr.hit he,Word.link he (by unfold C X; omega) ?_ (hx.of_dvd_left hd) ?_⟩
      · rw [show C (t+1)-10=X t+10*a (t+1) by unfold C X; omega]
        exact dvd_add hd (dvd_mul_of_dvd_right hv _)
      · rwa [show C (t+1)+10*(g t-1)=C t by unfold C X; omega]
    · exact ⟨l,hr.idle (by omega),(show C t = C (t+1) by unfold C X; omega) ▸ hw⟩

end ZeroSpacing

