import GridCut
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word


variable {L E B i j : ℕ}

theorem grid_bin (he : 0 < E) (s : ℕ)
    (hb : i*s % L / E = j*s % L / E) :
    Grid L E (j-i) (fun x => j*x/L - i*x/L) s := by
  have hu := Nat.div_add_mod (i*s%L) E
  have hv := Nat.div_add_mod (j*s%L) E
  rw [hb] at hu
  have ha := Nat.mod_lt (i*s%L) he
  have hc := Nat.mod_lt (j*s%L) he
  have := Nat.div_add_mod (i*s) L
  have := Nat.div_add_mod (j*s) L
  unfold Grid
  dsimp only
  rw [Nat.mul_sub,Nat.sub_mul]
  omega

theorem grid_dirichlet (S : Finset ℕ) (hb : 0 < B) (hE : E = B^S.card) :
    ∃ M y, 0 < M ∧ M ≤ E ∧ ∀ s ∈ S, Grid (B*E) E M y s := by
  have he : 0 < E := hE ▸ Nat.pow_pos hb
  let f : Fin (E+1) → (S → Fin B) := fun a t =>
    ⟨a.val*t.val%(B*E)/E,(Nat.div_lt_iff_lt_mul he).mpr (Nat.mod_lt _ (Nat.mul_pos hb he))⟩
  have hh : Fintype.card (S → Fin B) < Fintype.card (Fin (E+1)) := by
    rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,Fintype.card_fin,hE];omega
  obtain ⟨i,j,hn,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hh
  have key (u v : Fin (E+1)) (hu : u < v) (hv : f u = f v) :
      ∃ M y, 0 < M ∧ M ≤ E ∧ ∀ s ∈ S, Grid (B*E) E M y s := by
    refine ⟨v.val-u.val,fun x => v.val*x/(B*E)-u.val*x/(B*E),Nat.sub_pos_of_lt hu,by omega,?_⟩
    intro s hs
    apply grid_bin he
    exact congrArg Fin.val (congrFun hv ⟨s,hs⟩)
  rcases lt_or_gt_of_ne hn with hu|hu
  · exact key i j hu hf
  · exact key j i hu hf.symm

def gridSize (d A : ℕ) : ℕ := ((2^d+2^d*A)+2^d+1)^d

theorem size_grid {A c : ℕ} {l : List ℕ} (h : Word c l)
    (S : Finset ℕ) (ha : ∀ s ∈ l, s ∈ S)
    (hm : ∀ r ∈ S, gridSize S.card A < r)
    (hr : ∀ r ∈ S, ∀ t ∈ S, t ≤ A*r) : l.length < 2^S.card := by
  let N := 2^S.card
  let B := (N+N*A)+N+1
  let E := B^S.card
  have hb : 0 < B := Nat.succ_pos _
  have he : 0 < E := Nat.pow_pos hb
  obtain ⟨M,y,hM,hE,hg⟩ := grid_dirichlet S hb (show E=B^S.card from rfl)
  have hp (r) (h₁ : r ∈ S) : 0 < r ∧ 0 < y r := by
    have hu : E < r := hm r h₁
    have hh := (hg r h₁).2
    have := Nat.le_mul_of_pos_left r hM
    by_contra! hv
    rw [show y r=0 by have := hv (by omega);omega,mul_zero] at hh;omega
  have hv : (N+N*A)*E+M*N < B*E := by
    unfold B
    rw [Nat.succ_mul,add_mul (N+N*A) N]
    have := Nat.mul_le_mul_right N hE
    rw [mul_comm E] at this
    omega
  have hw : GridCover S A N (B*E) E M y := ⟨hg,hp,hr,hv⟩
  exact hw.length_bound h ha le_rfl

end ZeroSpacing.Word

