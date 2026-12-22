import Region

/- Bounds for the inflated recursion. No hypotheses about optimality. -/
namespace Global
open Region
set_option maxHeartbeats 800000

lemma contract {z k M : ℝ} (hk : k < 1) (hM : 0 < M)
    (h : ∀ n : ℕ, z ≤ M*k^n) : z ≤ 0 := by
  by_contra! hz
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hz hM) hk
  rw [lt_div_iff₀ hM] at hn
  nlinarith only [hn,h n]

variable {a r w b : ℝ} {B : ℝ → ℝ}
variable (h : Model a r w b B)
include h

lemma split (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) :
    (∃ u, 0 ≤ u ∧ u < 1 ∧ x = b*u ∧ B x = w*B u) ∨
    (∃ u, 0 ≤ u ∧ u < 1 ∧ x = b+r*b*u ∧ B x = w+(1-w)*B u) := by
  obtain ⟨hr,hb,_,_⟩ := facts h
  rcases lt_or_ge x b with e|e
  · left
    have e0 := div_nonneg hx hb.le
    have e1 := (div_lt_one hb).mpr e
    have ee : b*(x/b) = x := mul_div_cancel₀ _ hb.ne'
    exact ⟨_, e0,e1,ee.symm, by simpa only [ee] using h.low _ e0 e1.le⟩
  · right
    let u := (x-b)/(r*b)
    have u0 : 0 ≤ u := div_nonneg (by linarith) (by positivity)
    have u1 : u < 1 := (div_lt_one (by positivity : 0 < r*b)).mpr
      (by linarith [h.inflation,h.beta])
    have ee : b+r*b*u = x := by unfold u; rw [mul_div_cancel₀ _ (by positivity)]; ring
    exact ⟨_,u0,u1,ee.symm,by simpa only [ee] using h.high u u0 (ee.trans_lt hx1)⟩

variable (pos : ∀ x, 0 ≤ x → 0 ≤ B x)
include pos

lemma loss {M : ℝ} (hm : 0 ≤ M) (hl : b*(b-w) ≤ (1-w)*M)
    (hh : b-w ≤ w*M) (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) :
    w*x-b*B x ≤ w*M := by
  obtain ⟨hr,hb,hb1,hw,hw1,hwb⟩ := facts h
  have hbw : 0 ≤ b-w := by nlinarith [h.inflation]
  have hq : 0 < 1-w := by linarith
  have sub := h.subfair
  have step (z N : ℝ) (hz : 0 ≤ z) (hz1 : z < 1) (hn : 0 ≤ N)
      (ih : ∀ u, 0 ≤ u → u < 1 → b*(u-B u) ≤ M+N) :
      w*z-b*B z ≤ w*(M+N) ∧ b*(z-B z) ≤ M+w*N := by
    rcases split h z hz hz1 with ⟨u,u0,u1,e,be⟩|⟨u,u0,u1,e,be⟩
    · have H : w*z-b*B z ≤ w*(M+N) := by
        rw [be,e]
        nlinarith only [mul_le_mul_of_nonneg_left (ih u u0 u1) hw.le]
      have zb : z ≤ b := by nlinarith
      exact ⟨H,by nlinarith only [H,hl,mul_le_mul_of_nonneg_left zb hbw]⟩
    · have H : w*z-b*B z ≤ (1-w)*(M+N) := by
        rw [be,e]
        nlinarith only [mul_le_mul_of_nonneg_left (ih u u0 u1) hq.le,
          mul_le_mul_of_nonneg_right sub (show 0 ≤ b*u by positivity)]
      have E := mul_le_mul_of_nonneg_right (show 1-w ≤ w by linarith [h.prob]) hn
      constructor
      · nlinarith only [H,E,mul_le_mul_of_nonneg_right
          (show 1-w ≤ w by linarith [h.prob]) hm]
      · nlinarith only [H,E,hh,mul_le_mul_of_nonneg_left hz1.le hbw]
  have it (n : ℕ) (u : ℝ) (u0 : 0 ≤ u) (u1 : u < 1) : b*(u-B u) ≤ M+w^n := by
    induction n generalizing u with
    | zero =>
      rw [pow_zero]
      nlinarith [pos u u0,mul_nonneg hb.le (pos u u0)]
    | succ n ih =>
      rw [pow_succ']
      exact (step u _ u0 u1 (by positivity) ih).2
  have e (u : ℝ) (u0 : 0 ≤ u) (u1 : u < 1) : b*(u-B u) ≤ M+0 := by
    have H : b*(u-B u)-M ≤ 0 := contract hw1 zero_lt_one (fun n => by linarith [it n u u0 u1])
    linarith
  simpa using (step x 0 hx hx1 le_rfl e).1

lemma basicLoss (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) :
    (1-w)*(w*x-b*B x) ≤ w*(b-w) := by
  obtain ⟨_,_,hb1,hw,hw1,hwb⟩ := facts h
  have hwq : 1-w ≤ w := by linarith [h.prob]
  have hq : 0 < 1-w := by linarith
  have e : 0 ≤ b-w := by nlinarith [h.inflation]
  let M := (b-w)/(1-w)
  have hm : 0 ≤ M := div_nonneg e hq.le
  have H : (1-w)*M = b-w := mul_div_cancel₀ _ hq.ne'
  have L := loss h pos hm (by nlinarith [mul_le_mul_of_nonneg_right hb1.le e])
    (by nlinarith [mul_le_mul_of_nonneg_right hwq hm]) x hx hx1
  nlinarith only [mul_le_mul_of_nonneg_left L hq.le,congrArg (fun y => w*y) H]

lemma crossing (u : ℝ) (hu : 0 ≤ u) (hu1 : u < 1) (hc : r+r^2*u < 1) :
    w*(w*B (r+r^2*u)) ≤ (1-w)*(w+(1-w)*B u) := by
  obtain ⟨hr,hb,_,hw,hw1,hwb⟩ := facts h
  have hq : 0 < 1-w := by linarith
  have e : r*w ≤ 1-w := by linarith [h.subfair]
  have L := basicLoss h pos u hu hu1
  have U := bound h (r+r^2*u) (by positivity) hc
  have A : b*B (r+r^2*u) ≤ (1-w)*(1+r*u) := by
    have a1 : 0 < 1+r := by positivity
    apply le_of_mul_le_mul_left _ a1
    nlinarith only [U,congrArg (fun z => z*B (r+r^2*u)) h.beta,
      mul_le_mul_of_nonneg_right e (show 0 ≤ 1+r*u by positivity),
      mul_le_mul_of_nonneg_right (show w*r^2 ≤ r*(1-w) by nlinarith)
        (show 0 ≤ 1+r*u by positivity)]
  apply le_of_mul_le_mul_left _ hb
  nlinarith only [mul_le_mul_of_nonneg_left A (sq_nonneg w),
    mul_le_mul_of_nonneg_left L hq.le,
    mul_le_mul_of_nonneg_right e (show 0 ≤ w*(1-w)*u by positivity)]

lemma fairSmall (fair : w*(1+r)=1) (br : b ≤ r)
    (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) : x-a ≤ (1+a)*B x := by
  obtain ⟨hr,hb,_,hw,_,hwb⟩ := facts h
  have E : b = w*(1+a) := by
    nlinarith only [congrArg (fun z => w*z) h.beta,congrArg (fun z => z*b) fair]
  have W : 0 ≤ b-w := by nlinarith [h.inflation]
  let M := (b-w)/w
  have hm : 0 ≤ M := div_nonneg W hw.le
  have H : w*M = b-w := mul_div_cancel₀ _ hw.ne'
  have hl : b*(b-w) ≤ (1-w)*M := by
    nlinarith only [mul_le_mul_of_nonneg_right br W,congrArg (fun z => r*z) H,
      congrArg (fun z => z*M) fair]
  have L := loss h pos hm hl H.ge x hx hx1
  apply le_of_mul_le_mul_left _ hw
  nlinarith only [E, H, L,congrArg (fun z => z*B x) E]

lemma fairAll (fair : w*(1+r)=1) (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) :
    r*x-a ≤ r*(1+a)*B x := by
  obtain ⟨hr,hb,_,hw,_,hwb⟩ := facts h
  have E : b = w*(1+a) := by
    nlinarith only [congrArg (fun z => w*z) h.beta,congrArg (fun z => z*b) fair]
  have L := basicLoss h pos x hx hx1
  apply le_of_mul_le_mul_left _ (show 0 < w^2 by positivity)
  rw [show 1-w=w*r by linarith, E] at L
  nlinarith only [L]
end Global
