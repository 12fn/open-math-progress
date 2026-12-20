import Blocks
import Tail

noncomputable section
namespace Gasket
open Real Finset Filter Topology

variable {α : Type} [DecidableEq α] [Fintype α]

/-- Partition sum before assigning probabilities to the junctions. -/
def raw : List (α × α) → (α → ℕ → ℝ) → ℝ
  | [], f => ∏ i, f i 0
  | e :: es, f => raw es f + raw es (turn e f)

lemma raw_pos (es : List (α × α)) (f : α → ℕ → ℝ) (hf : ∀ i k, 0 < f i k) :
    0 < raw es f := by
  induction es generalizing f with
  | nil => exact prod_pos fun i _ => hf i 0
  | cons e es ih =>
    rw [raw]
    apply add_pos (ih f hf)
    apply ih
    intro i k
    unfold turn
    split <;> apply hf

def prob (r : ℝ) := r^2/(1+r^2)

def weight (N : ℕ) (r : ℝ) (k : ℕ) := invCount (N-k) / (invCount N * r^k)

lemma rescale {r : ℝ} (hr : 0 < r) (es : List (α × α))
    (he : ∀ e ∈ es, e.1 ≠ e.2)
    (c : α → ℝ) (f g : α → ℕ → ℝ)
    (h : ∀ i k, f i k = c i * r^k * g i k) :
    raw es f = (∏ i, c i) * (1+r^2)^es.length * avg (prob r) es g := by
  induction es generalizing c f g with
  | nil => simp [raw, avg, h, prod_mul_distrib]
  | cons e es ih =>
    have ht : ∀ e ∈ es, e.1 ≠ e.2 := fun u hu => he u (List.mem_cons_of_mem _ hu)
    have hn := he e (by simp)
    let d := fun i => if i = e.1 ∨ i = e.2 then r else 1
    have hd : (∏ i, d i) = r^2 := by
      rw [pairprod hn d]
      have hz : ∏ i ∈ (univ.erase e.1).erase e.2, d i = 1 := by
        apply prod_eq_one
        intro i hi
        simp at hi
        simp [d, hi]
      simp [hz, d, sq]
    have hs : ∀ i k, turn e f i k = c i*d i * r^k * turn e g i k := by
      intro i k
      by_cases h' : i = e.1 ∨ i = e.2
      · simp only [turn, d, if_pos h', h, pow_succ]
        ring
      · simp [turn, d, h', h]
    rw [raw, ih ht c f g h, ih ht (fun i => c i*d i) _ _ hs,
      prod_mul_distrib, hd, avg, List.length_cons, pow_succ]
    unfold mix prob
    have hd' : 0 < 1 + r^2 := by positivity
    field_simp
    ring

lemma degrees (es : List (α × α)) (he : ∀ e ∈ es, e.1 ≠ e.2) :
    ∑ i, deg es i = 2*es.length := by
  induction es with
  | nil => simp [deg]
  | cons e es ih =>
    have hn := he e (by simp)
    have hl := ih (fun u hu => he u (List.mem_cons_of_mem _ hu))
    have ha : ∀ i, deg (e::es) i =
        deg es i + (if i = e.1 then 1 else 0) + (if i = e.2 then 1 else 0) := by
      intro i
      by_cases hi : i = e.1
      · simp [deg, hi, hn]
      · by_cases hj : i = e.2 <;> simp [deg, hi, hj, hn.symm]
    simp [ha, sum_add_distrib, hl]
    omega

def base (N : ℕ) (r : ℝ) := 2*log (invCount N) + N*log (1+r^2)
def lo (N : ℕ) (r : ℝ) := 2*bin (prob r) N (fun k => log (weight N r k))
def hi (N : ℕ) (r : ℝ) := log (bin (prob r) N (fun k => weight N r k ^ 2))
def closed (N : ℕ) (es : List (α × α)) := raw es (fun _ k => invCount (N-k))

theorem finite_bound (N : ℕ) {r : ℝ} (hr : 0 < r)
    (es : List (α × α)) (he : ∀ e ∈ es, e.1 ≠ e.2) (hd : ∀ i, deg es i = N) :
    (Fintype.card α : ℝ) * (base N r + lo N r) ≤ 2 * log (closed N es) ∧
    2 * log (closed N es) ≤ (Fintype.card α : ℝ) * (base N r + hi N r) := by
  have hp : 0 < prob r := by unfold prob; positivity
  have hq : prob r < 1 := by unfold prob; rw [div_lt_one (by positivity)]; linarith
  have hg : ∀ k, 0 < weight N r k :=
    fun k => div_pos (inv_pos _) (mul_pos (inv_pos _) (pow_pos hr k))
  have hc := comparison hp hq es he N hd _ hg
  have ha := (exp_pos _).trans_le (lower hp hq es (fun _ => weight N r) (fun _ => hg))
  have hs := rescale hr es he (fun _ => invCount N)
      (fun _ k => invCount (N-k)) (fun _ => weight N r) (by
        intro i k
        unfold weight
        rw [mul_div_cancel₀ _ (mul_pos (inv_pos _) (pow_pos hr k)).ne'])
  have hn := inv_pos N
  have hdg : (Fintype.card α : ℝ) * N = 2 * (es.length : ℝ) := by
    have h := degrees es he
    simp [hd] at h
    exact_mod_cast h
  unfold closed base lo hi
  rw [hs, prod_const, card_univ, log_mul (by positivity) ha.ne',
    log_mul (by positivity) (by positivity), log_pow, log_pow]
  constructor <;> linarith [congrArg (fun z : ℝ => z * log (1+r^2)) hdg]

/-- Stage index s here means stage s+1 in the paper. -/
structure Model (N : ℕ) where
  big : 1 < (N : ℝ)
  M : ℕ → ℝ
  nonempty : ∀ s, 1 ≤ M s
  restrict : ∀ s, M (s+1) ≤ M s ^ N
  edges : (s : ℕ) → List (Fin (2*N^s) × Fin (2*N^s))
  distinct : ∀ s, ∀ e ∈ edges s, e.1 ≠ e.2
  regular : ∀ s i, deg (edges s) i = N
  glue : ∀ s, (M s / 2^N)^2 ≤ closed N (edges s) ∧ closed N (edges s) ≤ M s ^ 2

namespace Model
variable {N : ℕ} (G : Model N)

def scaled (s : ℕ) := log (G.M s) / (N : ℝ)^s
def limit := ⨅ s, G.scaled s
def entropy := 2 * G.limit / (N : ℝ)^2

lemma pos (s : ℕ) : 0 < G.M s := lt_of_lt_of_le zero_lt_one (G.nonempty s)

theorem scaled_tends : Tendsto G.scaled atTop (𝓝 G.limit) := by
  have hn : 0 < (N : ℝ) := zero_lt_one.trans G.big
  apply tendsto_atTop_ciInf
  · apply antitone_nat_of_succ_le
    intro s
    have h := log_le_log (G.pos _) (G.restrict s)
    rw [log_pow] at h
    unfold scaled
    rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ (N : ℝ)^s by positivity)]
  · refine ⟨0, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact div_nonneg (log_nonneg (G.nonempty s)) (by positivity)

theorem entropy_tends :
    Tendsto (fun s : ℕ => log (G.M s) / (((N : ℝ)^(s+2)+N)/2)) atTop
      (𝓝 G.entropy) := by
  have hn : 0 < (N : ℝ) := zero_lt_one.trans G.big
  have h := (tendsto_const_nhds (x := (N : ℝ))).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt G.big)
  have hv := h.const_add ((N : ℝ)^2)
  rw [add_zero] at hv
  refine ((G.scaled_tends.const_mul 2).div hv (by positivity)).congr' ?_
  filter_upwards with s
  simp only [Pi.div_apply]
  unfold scaled
  rw [pow_add]
  field_simp

theorem squeeze {r : ℝ} (hr : 0 < r) :
    base N r + lo N r ≤ (N : ℝ)^2 * G.entropy ∧
    (N : ℝ)^2 * G.entropy ≤ base N r + hi N r := by
  have hn : 0 < (N : ℝ) := zero_lt_one.trans G.big
  have step (s : ℕ) :
      base N r + lo N r ≤ 2 * G.scaled s ∧
      2 * G.scaled s - 2 * log (2^N) / (N : ℝ)^s ≤ base N r + hi N r := by
    have hf := finite_bound N hr (G.edges s) (G.distinct s) (G.regular s)
    simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at hf
    have hl := log_le_log (pow_pos (div_pos (G.pos s) (by positivity)) 2) (G.glue s).1
    have hu := log_le_log (show 0 < closed N (G.edges s) from
      raw_pos _ _ (fun i k => inv_pos _)) (G.glue s).2
    rw [log_pow, log_div (G.pos s).ne' (by positivity), Nat.cast_ofNat] at hl
    rw [log_pow, Nat.cast_ofNat] at hu
    unfold scaled
    constructor <;> field_simp <;> linarith
  have hv := (tendsto_const_nhds (x := 2 * log (2^N))).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt G.big)
  have h₁ := G.scaled_tends.const_mul 2
  have h₂ := h₁.sub hv
  rw [sub_zero] at h₂
  rw [entropy, mul_div_cancel₀ _ (by positivity)]
  exact ⟨ge_of_tendsto h₁ (Eventually.of_forall fun s => (step s).1),
    le_of_tendsto h₂ (Eventually.of_forall fun s => (step s).2)⟩

end Model
end Gasket
#print axioms Gasket.finite_bound
#print axioms Gasket.Model.entropy_tends
#print axioms Gasket.Model.squeeze
