import Cut
namespace A270706
open Finset Real
noncomputable section

def topSize (m : ℕ) := (insert 1 (heights m)).sup id
def rate (β : ℕ → ℝ) (m : ℕ) :=
  1+log (topSize m) + ∑ q ∈ heights m, log q * β q

lemma topSize_one (m : ℕ) : 1 ≤ topSize m :=
  le_sup (f := id) (mem_insert_self ..)

lemma topSize_max {q m : ℕ} (hq : q ∈ heights m) : q ≤ topSize m :=
  le_sup (f := id) (mem_insert_of_mem hq)

lemma topSize_le {q m : ℕ} (hq : 1 ≤ q) (ht : ∀ a ∈ heights m, a ≤ q) :
    topSize m ≤ q := by
  apply Finset.sup_le_iff.mpr
  intro a ha
  rcases mem_insert.mp ha with rfl|h
  · exact hq
  · exact ht a h

lemma heights_sub {m n : ℕ} (hn : 0 < n) (h : m ∣ n) : heights m ⊆ heights n := by
  intro q hq
  obtain ⟨⟨hd,_⟩,hh⟩ := mem_heights.mp hq
  exact mem_heights.mpr ⟨⟨hd.trans h,hn.ne'⟩,hh⟩

lemma log_height {q m : ℕ} (hq : q ∈ heights m) : 0 ≤ log q :=
  log_nonneg (by exact_mod_cast Nat.pos_of_dvd_of_pos (mem_heights.mp hq).1.1 (Nat.pos_of_ne_zero (mem_heights.mp hq).1.2))

lemma log_topSize {m : ℕ} : 0 ≤ log (topSize m) :=
  log_nonneg (by exact_mod_cast topSize_one m)

lemma rate_base {m : ℕ} {β : ℕ → ℝ} (hb : ∀ q ∈ heights m, 0 ≤ β q) :
    1+log (topSize m) ≤ rate β m :=
  le_add_of_nonneg_right (sum_nonneg fun q hq => mul_nonneg (log_height hq) (hb q hq))

lemma rate_mono {n m : ℕ} {β : ℕ → ℝ} (hn : 0 < n) (hd : m ∣ n)
    (hb : ∀ q ∈ heights n, 0 ≤ β q) : rate β m ≤ rate β n := by
  have hs := heights_sub hn hd
  have hh : topSize m ≤ topSize n :=
    topSize_le (topSize_one _) (fun _ h => topSize_max (hs h))
  have hm := topSize_one m
  unfold rate
  apply add_le_add (add_le_add_right (Real.log_le_log (by positivity) (by exact_mod_cast hh)) _)
  exact sum_le_sum_of_subset_of_nonneg hs fun q hq _ => mul_nonneg (log_height hq) (hb q hq)

lemma rate_add {m n q : ℕ} {β : ℕ → ℝ} (hn : 0 < n) (hd : m ∣ n)
    (hb : ∀ q ∈ heights n, 0 ≤ β q) (hq : q ∈ heights n) (hm : q ∉ heights m) :
    rate β m + log q * β q ≤ rate β n := by
  have hs := heights_sub hn hd
  have hh : topSize m ≤ topSize n :=
    topSize_le (topSize_one _) (fun _ h => topSize_max (hs h))
  have h0 := topSize_one m
  have hi : insert q (heights m) ⊆ heights n := insert_subset hq hs
  unfold rate
  rw [add_assoc,add_comm (∑ a ∈ heights m, log a * β a),←sum_insert (f := fun a : ℕ => log a * β a) hm]
  apply add_le_add (add_le_add_right (Real.log_le_log (by positivity) (by exact_mod_cast hh)) _)
  exact sum_le_sum_of_subset_of_nonneg hi fun a ha _ => mul_nonneg (log_height ha) (hb a ha)


theorem rate_control {N s : ℕ} {β : ℕ → ℝ} (hN : 0 < N) (hs : 0 < s)
    (hb : ∀ q ∈ heights N, 0 ≤ β q)
    (hc : ∀ m, m ∣ N → 1 < m → 24*rate β m ≤ s*log (topSize m)) :
    Control N s β (rate β) := by
  have hn {m} (hm : m ∣ N) := Nat.pos_of_dvd_of_pos hm hN
  have hb' {m} (hm : m ∣ N) : ∀ q ∈ heights m, 0 ≤ β q :=
    fun q hq => hb q (heights_sub hN hm hq)
  refine ⟨hs,fun hd hm => rate_mono (hn hm) hd (hb' hm),?_,?_,?_,hb⟩
  · intro m hm
    exact le_trans (by linarith [log_topSize (m := m)]) (rate_base (hb' hm))
  · intro m q hm hq
    have h1 := Nat.pos_of_dvd_of_pos (mem_heights.mp hq).1.1 (hn hm)
    have hh := log_le_log (by positivity : (0:ℝ) < q) (by exact_mod_cast topSize_max hq :
      (q:ℝ) ≤ topSize m)
    linarith [rate_base (hb' hm)]
  · intro p k r hp hpr hd ht
    let q := p^(k+1)
    have hq : 1 < q := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)
    have hr := Nat.pos_of_mul_pos_left (hn hd)
    have hm : 1 < q*r := lt_of_lt_of_le hq (Nat.le_mul_of_pos_right _ hr)
    have he : q ∈ heights (q*r) :=
      mem_heights.mpr ⟨⟨dvd_mul_right ..,(hn hd).ne'⟩,p,k,hp,rfl⟩
    have h1 := rate_add (hn hd) (reduce_dvd ..) (hb' hd) he
      (fun h => top_missing hp hpr (mem_heights.mp h).1.1)
    have h2 := hc _ hd hm
    rw [le_antisymm (topSize_le hq.le ht) (topSize_max he)] at h2
    have h3 := rate_mono (hn hd) (reduce_dvd ..) (hb' hd)
    have h4 : 24*rate β (p^k*r) ≤ s*log q := by linarith
    rw [mul_add,mul_one]
    apply le_trans _ h1
    apply add_le_add_right
    rw [←mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ)<s)]
    linarith [mul_le_mul_of_nonneg_right h4 (hb' hd q he)]


theorem mass_lower {N m s : ℕ} {β W f : ℕ → ℝ} (hn : 0 < N)
    (h : Control N s β W) (hw : 1 ≤ W 1)
    (hd : m ∣ N) (hf : Law m β f) : 1 ≤ mass f m*(W m)^s := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm := Nat.pos_of_dvd_of_pos hd hn
    by_cases he : m = 1
    · subst m
      simpa [mass,hf.mult.1] using one_le_pow₀ (n := s) hw
    obtain ⟨p,k,r,hp,hc,rfl,ht⟩ := top_power (show 1 < m by omega)
    have hr := Nat.pos_of_mul_pos_left hm
    have hlt := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt
      (Nat.lt_succ_self k)) hr
    have hd' := (reduce_dvd p k r).trans hd
    have hi := ih _ hlt hd' (hf.restrict hm.ne' (reduce_dvd p k r))
    let q := p^(k+1)
    have hq : q ∈ heights (q*r) :=
      mem_heights.mpr ⟨⟨dvd_mul_right ..,hm.ne'⟩,p,k,hp,rfl⟩
    have hb := hf.size q hq
    have hv := (hf.restrict hm.ne' (dvd_mul_left ..)).mass_pos hr
    have hu := hf.mass_pos hm
    have hv' : mass f r ≤ 8*mass f (q*r) := by
      rw [mass_pow hf.mult hp hc hr]
      linarith [mul_le_mul_of_nonneg_right (hf.local_pos q hq) hv.le]
    have hb0 := (abs_nonneg _).trans hb
    have hu' : mass f (p^k*r) ≤ mass f (q*r)*(1+24*β q) := by
      have hx := mul_le_mul_of_nonneg_right ((abs_le.mp hb).1) hv.le
      have hy := mul_le_mul_of_nonneg_left hv' hb0
      have ht' := mass_step (k := k) hf.mult hp hc hr
      change mass f (q*r) = mass f (p^k*r) + f q*mass f r at ht'
      linarith [mul_nonneg hu.le hb0]
    have hW := h.nonneg _ hd'
    have hs := h.degree
    have hh := one_add_mul_le_pow (a := 24*β q/(s:ℝ))
      (le_trans (show (-2:ℝ) ≤ 0 by norm_num) (by positivity)) s
    rw [mul_div_cancel₀ _ (show (s:ℝ) ≠ 0 by positivity)] at hh
    apply hi.trans
    apply (mul_le_mul_of_nonneg_right hu' (pow_nonneg hW s)).trans
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hu.le
    apply (mul_le_mul_of_nonneg_right hh (pow_nonneg hW s)).trans
    rw [←mul_pow,mul_comm _ (W _)]
    exact pow_le_pow_left₀ (by positivity) (h.step hp hc hd ht) s

end
end A270706
#print axioms A270706.mass_lower
