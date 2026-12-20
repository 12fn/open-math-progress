import Base
/-! Decode the triple rows into four independent outputs and four zeros. -/
noncomputable section
namespace Pentagon

def H (u : Ket) (b : Bit) : ℂ := u.val false + sign b true * u.val true

def row (F : Col → Term) (a b c : Bit) (i : Col) : ℂ :=
  (F i).A.val a * H (F i).B b * (F i).C.val c

def evenR (F : Col → Term) (j : Pair) := row F j.1 (j.1 != j.2) j.2

def oddR (F : Col → Term) (j : Pair) := row F (!j.1) (!(j.1 != j.2)) (!j.2)

theorem antipodes (F : Col → Term) (j k : Pair) (i : Col) :
    evenR F j i * oddR F j i = evenR F k i * oddR F k i := by
  suffices h : ∀ p : Pair, evenR F p i * oddR F p i = (F i).A.val false *
      (F i).A.val true * H (F i).B false * H (F i).B true *
      (F i).C.val false * (F i).C.val true by rw [h j, h k]
  rintro ⟨a,c⟩
  cases a <;> cases c <;> simp [evenR, oddR, row] <;> ring

def probe (F : Col → Term) (d e : Bit) : (Col → ℂ) →ₗ[ℂ] ℂ where
  toFun x := ∑ i, x i * (F i).w * (F i).D.val d * (F i).E.val e
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_assoc]

theorem probe_row {F : Col → Term} (h : Represents F ring5) (a b c d e : Bit) :
    probe F d e (row F a b c) =
      ring5 a false c d e + sign b true * ring5 a true c d e := by
  rw [← h, ← h, Finset.mul_sum, ← Finset.sum_add_distrib]
  change (∑ i, row F a b c i * (F i).w * (F i).D.val d * (F i).E.val e) = _
  apply Finset.sum_congr rfl
  intro i _
  unfold row Term.eval H
  ring

def decode (F : Col → Term) : (Col → ℂ) →ₗ[ℂ] (Pair → ℂ) where
  toFun x j := (probe F false false x + sign j.1 true * probe F false true x +
      sign j.2 true * probe F true false x -
      sign j.1 true * sign j.2 true * probe F true true x) / 8
  map_add' x y := by ext1 j; simp only [map_add, Pi.add_apply]; ring
  map_smul' c x := by ext1 j; simp only [map_smul, Pi.smul_apply, smul_eq_mul,
    RingHom.id_apply]; ring

theorem decode_row {F : Col → Term} (h : Represents F ring5) (a b c : Bit) (j : Pair) :
    decode F (row F a b c) j =
      if b = (a != c) ∧ j = (a,c) then 1 else 0 := by
  simp only [decode, LinearMap.coe_mk, AddHom.coe_mk, probe_row h]
  rcases j with ⟨d,e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
    norm_num [ring5, sign]

theorem read_even {F : Col → Term} (h : Represents F ring5) (j k : Pair) :
    decode F (evenR F j) k = if k = j then 1 else 0 := by
  simp [evenR, decode_row h]

theorem read_odd {F : Col → Term} (h : Represents F ring5) (j : Pair) :
    decode F (oddR F j) = 0 := by
  funext k
  rcases j with ⟨a,c⟩
  cases a <;> cases c <;> simp [oddR, decode_row h]

theorem onto {F : Col → Term} (h : Represents F ring5) :
    Function.Surjective (decode F) := by
  intro y
  refine ⟨∑ j, y j • evenR F j, ?_⟩
  funext k
  simp [map_sum, Finset.sum_apply, read_even h]

theorem odd_line {F : Col → Term} (h : Represents F ring5) :
    ∃ (v : Col → ℂ) (l : Pair → ℂ), ∀ j i, oddR F j i = l j * v i := by
  have dim := (decode F).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (onto h), finrank_top, Module.finrank_pi,
    Module.finrank_pi] at dim
  have le : Module.finrank ℂ (LinearMap.ker (decode F)) ≤ 1 := by
    change 4 + _ = 5 at dim
    omega
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp le
  have lift (j : Pair) := hv ⟨oddR F j, LinearMap.mem_ker.mpr (read_odd h j)⟩
  choose l hl using lift
  refine ⟨v.val, l, ?_⟩
  intro j i
  exact congrFun (congrArg Subtype.val (hl j).symm) i

end Pentagon
