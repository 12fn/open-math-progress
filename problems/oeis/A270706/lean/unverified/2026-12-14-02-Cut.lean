import DivSplit
namespace A270706
open Real Finset
noncomputable section

def loss (s : ℕ) (w L : ℝ) := (2*s*w/L)^s

lemma loss_step {s : ℕ} {w W L b : ℝ} (hs : 0 < s) (hw : 0 ≤ w)
    (hl : 0 < L) (hb : 0 ≤ b) (h : w*(1+24*b/s) ≤ W) :
    (1+24*b)*loss s w L ≤ loss s W L := by
  have hh := one_add_mul_le_pow (a := 24*b/(s:ℝ)) (by
    exact le_trans (show (-2:ℝ) ≤ 0 by norm_num) (by positivity)) s
  rw [mul_div_cancel₀ _ (show (s:ℝ) ≠ 0 by positivity)] at hh
  refine (mul_le_mul_of_nonneg_right hh (show 0 ≤ loss s w L by unfold loss; positivity)).trans ?_
  unfold loss
  rw [←mul_pow,show (1+24*b/s)*(2*s*w/L) = 2*s*(w*(1+24*b/s))/L by ring]
  gcongr

lemma loss_shift {s : ℕ} {w L d : ℝ} (hs : 0 < s) (hw : 0 ≤ w)
    (hd : 0 ≤ d) (hl : 2*s*d < L) :
    loss s w (L-d) ≤ 2*loss s w L := by
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hL : 0 < L := by nlinarith
  have hld : 0 < L-d := by nlinarith
  have hh : 1 ≤ 2*((L-d)/L)^s := by
    have h0 : (s:ℝ)*(d/L) < 1/2 := by rw [←mul_div_assoc,div_lt_iff₀ hL]; linarith
    have h1 := one_add_mul_le_pow (a := -(d/L))
      (by rw [neg_le_neg_iff];exact (div_le_iff₀ hL).mpr (by linarith)) s
    rw [show (L-d)/L = 1 + -(d/L) by field_simp; ring]
    linarith
  refine le_trans (le_mul_of_one_le_left
    (show 0 ≤ loss s w (L-d) by unfold loss;positivity) hh) ?_
  rw [mul_assoc]
  apply le_of_eq
  unfold loss
  rw [←mul_pow]
  field_simp

lemma propagate {a b u v U V e E : ℝ} (hb : |a| ≤ b)
    (hv : 0 ≤ V) (hm : V ≤ 8*(U+a*V)) (he : 0 ≤ e)
    (hE : (1+24*b)*e ≤ E) (hu : |u-U| ≤ U*e) (hw : |v-V| ≤ V*(2*e)) :
    |(u+a*v)-(U+a*V)| ≤ (U+a*V)*E := by
  rw [show (u+a*v)-(U+a*V) = (u-U)+a*(v-V) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  apply (add_le_add hu (mul_le_mul_of_nonneg_left hw (abs_nonneg a))).trans
  have h0 : 0 ≤ U+a*V := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left hE h0)
  have h1 := mul_le_mul hb hm hv ((abs_nonneg a).trans hb)
  have h2 := mul_le_mul_of_nonneg_right (neg_le_abs a) hv
  have h3 : U+|a| *(V*2) ≤ (U+a*V)*(1+24*b) := by linarith
  convert mul_le_mul_of_nonneg_right h3 he using 1 <;> ring


structure Law (N : ℕ) (β f : ℕ → ℝ) : Prop where
  mult : multi f
  size : ∀ q ∈ heights N, |f q| ≤ β q
  local_pos : ∀ q ∈ heights N, 1/8 ≤ mass f q

lemma Law.restrict {n m : ℕ} {β f : ℕ → ℝ} (h : Law n β f) (hn : n ≠ 0)
    (hd : m ∣ n) : Law m β f := by
  have he : heights m ⊆ heights n := by
    intro q hq
    obtain ⟨⟨h1,_⟩,h2⟩ := mem_heights.mp hq
    exact mem_heights.mpr ⟨⟨h1.trans hd,hn⟩,h2⟩
  exact ⟨h.mult,fun q hq => h.size q (he hq),fun q hq => h.local_pos q (he hq)⟩

lemma Law.mass_pos {n : ℕ} {β f : ℕ → ℝ} (h : Law n β f) (hn : 0 < n) :
    0 < mass f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 1
    · simp [he,mass,h.mult.1]
    obtain ⟨p,k,r,hp,hc,rfl,_⟩ := top_power (show 1 < n by omega)
    have hr := Nat.pos_of_mul_pos_left hn
    have hlt := lt_mul_of_one_lt_left hr (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k))
    have hi := ih r hlt (h.restrict hn.ne' (dvd_mul_left ..)) hr
    have hq := h.local_pos _ (mem_heights.mpr ⟨⟨dvd_mul_right ..,hn.ne'⟩,p,k,hp,rfl⟩)
    rw [mass_pow h.mult hp hc hr]
    exact mul_pos (by linarith) hi


structure Control (N s : ℕ) (β W : ℕ → ℝ) : Prop where
  degree : 0 < s
  mono : ∀ {a b}, a ∣ b → b ∣ N → W a ≤ W b
  nonneg : ∀ m, m ∣ N → 0 ≤ W m
  pay : ∀ {m q}, m ∣ N → q ∈ heights m → log q ≤ W m
  step : ∀ {p k r : ℕ}, p.Prime → p.Coprime r → p^(k+1)*r ∣ N →
    (∀ a ∈ heights (p^(k+1)*r), a ≤ p^(k+1)) →
    W (p^k*r)*(1+24*β (p^(k+1))/s) ≤ W (p^(k+1)*r)
  sign : ∀ q ∈ heights N, 0 ≤ β q

def shortSupport (m s : ℕ) (W : ℕ → ℝ) (L : ℝ) (u : Finset ℕ) : Prop :=
  u ⊆ m.divisors ∧ (∀ d ∈ u, log d ≤ L) ∧
    ∀ d ∈ m.divisors, log d + 2*s*W m < L → d ∈ u

lemma short_branch {N p k r s : ℕ} {β W : ℕ → ℝ} {L : ℝ} {u v : Finset ℕ}
    (h : Control N s β W) (hp : p.Prime) (hr : 0 < r) (hd : p^(k+1)*r ∣ N)
    (hu : shortSupport (p^k*r) s W L u) (hv : shortSupport r s W (L-log (p^(k+1):ℕ)) v) :
    shortSupport (p^(k+1)*r) s W L (u ∪ v.image (p^(k+1)*·)) := by
  let q := p^(k+1)
  have hq : (q:ℝ) ≠ 0 := by have := hp.pos; unfold q; positivity
  have he (d : ℕ) (h : d ∈ r.divisors) : log ((q*d:ℕ):ℝ) = log q + log d := by
    rw [Nat.cast_mul,log_mul hq (by exact_mod_cast (Nat.pos_of_mem_divisors h).ne')]
  unfold shortSupport
  rw [top_decomp hp hr]
  refine ⟨union_subset_union hu.1 (image_mono _ hv.1),?_,?_⟩
  · intro d hd'
    rcases mem_union.mp hd' with hh|hh
    · exact hu.2.1 _ hh
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
    rw [he z (hv.1 hz)]
    exact (le_sub_iff_add_le'.mp (hv.2.1 z hz))
  · intro d hd' hl
    rcases mem_union.mp hd' with hh|hh
    · apply mem_union_left
      apply hu.2.2 _ hh
      exact lt_of_le_of_lt (by gcongr; exact h.mono (reduce_dvd ..) hd) hl
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
    rw [he z hz] at hl
    apply mem_union_right
    apply mem_image_of_mem
    refine hv.2.2 _ hz ?_
    have hw := mul_le_mul_of_nonneg_left (h.mono (dvd_mul_left r _) hd)
      (show 0 ≤ 2*(s:ℝ) by positivity)
    dsimp [q] at *
    linarith


def approximates (m s : ℕ) (β W : ℕ → ℝ) (L : ℝ) (u : Finset ℕ) :=
  ∀ f : ℕ → ℝ, Law m β f → |(∑ d ∈ u, f d)-mass f m| ≤ mass f m * loss s (W m) L

lemma approx_branch {N p k r s : ℕ} {β W : ℕ → ℝ} {L : ℝ} {u v : Finset ℕ}
    (hn : 0 < N) (h : Control N s β W) (hp : p.Prime) (hc : p.Coprime r)
    (hr : 0 < r) (hd : p^(k+1)*r ∣ N)
    (ht : ∀ a ∈ heights (p^(k+1)*r), a ≤ p^(k+1))
    (hl : 2*s*W (p^(k+1)*r) < L)
    (hs : u ⊆ (p^k*r).divisors) (ht' : v ⊆ r.divisors)
    (hu : approximates (p^k*r) s β W L u)
    (hv : approximates r s β W (L-log (p^(k+1):ℕ)) v) :
    approximates (p^(k+1)*r) s β W L (u ∪ v.image (p^(k+1)*·)) := by
  intro f hf
  let q := p^(k+1)
  have hq : 0 < q := pow_pos hp.pos _
  have hm := Nat.mul_pos hq hr
  have ha : q ∈ heights (p^(k+1)*r) :=
    mem_heights.mpr ⟨⟨dvd_mul_right ..,hm.ne'⟩,p,k,hp,rfl⟩
  have hb := h.sign q (mem_heights.mpr ⟨⟨dvd_trans (dvd_mul_right ..) hd,hn.ne'⟩,p,k,hp,rfl⟩)
  have h1 := hf.restrict hm.ne' (reduce_dvd p k r)
  have h2 := hf.restrict hm.ne' (dvd_mul_left ..)
  have hr' := h2.mass_pos hr
  have hw : 0 ≤ W (p^k*r) := h.nonneg _ ((reduce_dvd ..).trans hd)
  have hl0 : 0 < L := lt_of_le_of_lt (mul_nonneg (by positivity) (h.nonneg _ hd)) hl
  have hpay := mul_le_mul_of_nonneg_left (h.pay hd ha) (show 0 ≤ 2*(s:ℝ) by positivity)
  have hlog : 0 ≤ log q := log_nonneg (by exact_mod_cast hq)
  have h3 : mass f r ≤ 8*mass f (p^(k+1)*r) := by
    rw [mass_pow hf.mult hp hc hr]
    linarith [mul_le_mul_of_nonneg_right (hf.local_pos q ha) hr'.le]
  rw [sum_branch hf.mult hp hc hs ht',mass_step hf.mult hp hc hr]
  rw [mass_step hf.mult hp hc hr] at h3
  apply propagate (hf.size _ ha) hr'.le h3
    (by unfold loss; positivity) (loss_step h.degree hw hl0 hb (h.step hp hc hd ht)) (hu f h1)
  refine (hv f h2).trans (mul_le_mul_of_nonneg_left ?_ hr'.le)
  apply le_trans _ (loss_shift h.degree hw hlog (hpay.trans_lt hl))
  have hld : 0 < L-log q := by
    have h1s : (1:ℝ) ≤ s := by exact_mod_cast h.degree
    nlinarith [hpay.trans_lt hl]
  have hw0 := h.nonneg _ (show r ∣ N from dvd_trans (dvd_mul_left ..) hd)
  unfold loss
  gcongr
  exact h.mono (dvd_mul_left ..) ((reduce_dvd ..).trans hd)


theorem cut_induction {N s m : ℕ} {β W : ℕ → ℝ} {L : ℝ}
    (hn : 0 < N) (h : Control N s β W) (hd : m ∣ N) (hl : 0 < L) :
    ∃ u : Finset ℕ, shortSupport m s W L u ∧ approximates m s β W L u := by
  induction m using Nat.strong_induction_on generalizing L with
  | h m ih =>
    have hm := Nat.pos_of_dvd_of_pos hd hn
    by_cases h1 : m = 1
    · subst m
      refine ⟨{1},⟨by simp,by simp [hl.le],by simp⟩,?_⟩
      intro f hf
      have h0 := h.nonneg _ hd
      simp only [mass,Nat.divisors_one,sum_singleton,sub_self,abs_zero,hf.mult.1,one_mul]
      unfold loss
      positivity
    by_cases hb : L ≤ 2*s*W m
    · refine ⟨∅,⟨empty_subset _,by simp,?_⟩,?_⟩
      · intro d hmem he
        have hpos := Nat.pos_of_mem_divisors hmem
        linarith [log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hpos)]
      · intro f hf
        have hh := hf.mass_pos hm
        rw [sum_empty,zero_sub,abs_neg,abs_of_pos hh]
        exact le_mul_of_one_le_right hh.le
          (one_le_pow₀ ((one_le_div hl).mpr hb))
    obtain ⟨p,k,r,hp,hc,rfl,ht⟩ := top_power (show 1 < m by omega)
    have hr := Nat.pos_of_mul_pos_left hm
    have hlt := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt
      (Nat.lt_succ_self k)) hr
    have hltr := lt_mul_of_one_lt_left hr (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k))
    have hq : p^(k+1) ∈ heights (p^(k+1)*r) :=
      mem_heights.mpr ⟨⟨dvd_mul_right ..,hm.ne'⟩,p,k,hp,rfl⟩
    have hpay := h.pay hd hq
    have hld : 0 < L-log (p^(k+1):ℕ) := by
      have hs : (1:ℝ) ≤ s := by exact_mod_cast h.degree
      nlinarith [h.nonneg _ hd]
    obtain ⟨u,hu,eu⟩ := ih _ hlt ((reduce_dvd ..).trans hd) hl
    obtain ⟨v,hv,ev⟩ := ih _ hltr (dvd_trans (dvd_mul_left ..) hd) hld
    exact ⟨_,short_branch h hp hr hd hu hv,
      approx_branch hn h hp hc hr hd ht (lt_of_not_ge hb) hu.1 hv.1 eu ev⟩

theorem cut_positive {N s : ℕ} {β W : ℕ → ℝ} {L : ℝ}
    (hn : 0 < N) (h : Control N s β W) (hl : 4*s*W N < L) :
    ∃ u : Finset ℕ, shortSupport N s W L u ∧
      ∀ f : ℕ → ℝ, Law N β f → mass f N/2 ≤ ∑ d ∈ u, f d := by
  have hw := h.nonneg N dvd_rfl
  have h0 : 0 < L := lt_of_le_of_lt (by positivity) hl
  obtain ⟨u,hu,he⟩ := cut_induction hn h dvd_rfl h0
  refine ⟨u,hu,fun f hf => ?_⟩
  have hh : loss s (W N) L ≤ 1/2 := by
    have ht : 2*s*W N/L ≤ 1/2 := (div_le_iff₀ h0).mpr (by linarith)
    exact (pow_le_pow_of_le_one (by positivity) (ht.trans (by norm_num))
      (show 1 ≤ s from h.degree)).trans (by rwa [pow_one])
  linarith [(abs_le.mp (he f hf)).1,mul_le_mul_of_nonneg_left hh (hf.mass_pos hn).le]

end
end A270706

#print axioms A270706.cut_positive
