
def pool (b u v : ℕ) := (Ico u v).filter (fun i => B b < g i)

theorem mem_pool {i b u v : ℕ} : i ∈ pool b u v ↔ (u ≤ i ∧ i < v) ∧ B b < g i := by
  simp [pool]

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem pool_grow {u v : ℕ} (hu : b < u) (huv : u ≤ v) (hv : v ≤ n) :
    H v ≤ H u + 11*(v-u)+(J v-J u)*B b + ∑ i ∈ pool b u v, g i := by
  induction v, huv using Nat.le_induction with
  | base => simp [pool]
  | succ v huv ih =>
    specialize ih (by omega)
    have hs := (h.hstep (hu.trans_le huv) hv).1
    have hj := jmono huv
    have hB : 1 ≤ B b := Nat.le_sqrt.mpr (by omega)
    have hmem : v ∉ pool b u v := by simp [pool]
    rw [J]
    by_cases hg : B b < g v
    · have hp : pool b u (v+1) = insert v (pool b u v) := by
        ext i
        rw [mem_pool, mem_insert, mem_pool]
        by_cases he : i=v
        · subst i; omega
        · omega
      rw [hp,sum_insert hmem,if_pos (by omega : 1 < g v),
        show J v+1-J u=J v-J u+1 by omega, Nat.add_mul, one_mul]
      omega
    · have hp : pool b u (v+1) = pool b u v := by
        ext i
        rw [mem_pool, mem_pool]
        by_cases he : i=v
        · subst i; omega
        · omega
      rw [hp]
      split
      · rw [show J v+1-J u=J v-J u+1 by omega, Nat.add_mul, one_mul]
        omega
      · rw [Nat.add_zero (J v)]
        omega


theorem pool_inside {Q N i j x y : ℕ} (lo : b < i) (ij : i < j) (hi : j < n)
    (hq : 65536 ≤ Q) (hc : Q^N * cost b n ≤ X b)
    (hx : Heavy b Q x i) (hy : Heavy b Q y j) (hxy : x+y+1 ≤ N) :
    1024 * X b < Q^(x+y+1) * ∑ w ∈ pool b (i+1) j, g w := by
  let D := H j - (H i + g i)
  have hp : 0 < X b := by unfold X; omega
  have hm : X b ≤ 12 * Q^(x+y) * D := by
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      _ ≤ Q^x * g i * (Q^y * g j) := Nat.mul_le_mul hx.2 hy.2
      _ = Q^(x+y) * (g i * g j) := by rw [pow_add]; ring
      _ ≤ Q^(x+y) * (12*X b * D) :=
        Nat.mul_le_mul_left _ ((h.separation lo ij hi).trans
          (Nat.mul_le_mul_right _ (h.size lo (ij.trans hi).le).2))
      _ = X b * (12 * Q^(x+y) * D) := by ring

  have hh := h.pool_grow (u := i+1) (v := j) (by omega) ij hi.le
  have hh' := cost_interval (b := b) (u := i+1) (by omega) ij hi.le
  have hj := (h.hstep lo (ij.trans hi)).1
  let S := ∑ w ∈ pool b (i+1) j, g w
  have hd : D ≤ cost b n + S := by unfold D S; omega
  have hw := (Nat.mul_le_mul_right (cost b n)
    (Nat.pow_le_pow_right (show 0 < Q by omega) hxy)).trans hc
  have h1 : Q*X b ≤ 12*(Q^(x+y+1)*(cost b n+S)) := by
    calc
      _ ≤ Q*(12*Q^(x+y)*D) := Nat.mul_le_mul_left Q hm
      _ = 12*(Q^(x+y+1)*D) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)
  rw [Nat.mul_add] at h1
  have := Nat.mul_le_mul_right (X b) hq
  change 1024 * X b < Q^(x+y+1) * S
  omega


set_option maxHeartbeats 800000 in
theorem dense_divide {Q N : ℕ} (hq : 65536 ≤ Q) (hc : Q^N*cost b n ≤ X b) (M : ℕ)
    {i j x y : ℕ} (lo : b < i) (ij : i < j) (hi : j < n)
    (hx : Heavy b Q x i) (hy : Heavy b Q y j) :
    L b i + ((triangle M N x y).card+1) ≤ L b j := by
  induction len : j-i using Nat.strong_induction_on generalizing i j x y with
  | h len ih =>
    by_cases hxy : x+y+1 ≤ N
    · have hm := h.pool_inside lo ij hi hq hc hx hy hxy
      rcases band (show 16 ≤ Q by omega) g (pool b (i+1) j) hm with ⟨u,hu,hg⟩ | ⟨t,_,ht⟩
      · obtain ⟨⟨hil,huj⟩,hbu⟩ := mem_pool.mp hu
        have hhu : Heavy b Q (x+y+1) u := ⟨hbu,hg⟩
        have hl := ih (u-i) (by omega) lo hil (huj.trans hi) hx hhu rfl
        have hr := ih (j-u) (by omega) (by omega) huj hi hhu hy rfl
        have := tri_size M N x y
        omega
      · let z := x+y+1+t
        let R := (triangle M N z z).card+1
        let S := level Q (X b) z g (pool b (i+1) j)
        have members (u : ℕ) (hu : u ∈ S) : i < u ∧ u < j ∧ Heavy b Q z u := by
          obtain ⟨hp,hg⟩ := mem_filter.mp hu
          obtain ⟨⟨h1,h2⟩,h3⟩ := mem_pool.mp hp
          exact ⟨h1,h2,h3,hg⟩
        have hgap : ∀ u ∈ S, ∀ v ∈ S, u < v → L b u+R ≤ L b v := by
          intro u hu v hv huv
          obtain ⟨h1,h2,h3⟩ := members u hu
          obtain ⟨h4,h5,h6⟩ := members v hv
          exact ih (v-u) (by omega) (lo.trans h1) huv (h5.trans hi) h3 h6 rfl
        obtain ⟨u,hu,v,hv,huv,hd⟩ := spread (L b) ht hgap
        obtain ⟨h1,h2,h3⟩ := members u hu
        obtain ⟨h4,h5,h6⟩ := members v hv
        have hl := ih (u-i) (by omega) lo h1 (h2.trans hi) hx h3 rfl
        have hr := ih (j-v) (by omega) (lo.trans h4) h5 hi h6 hy rfl
        have := pivot_budget M N x y t
        unfold R at hd
        unfold z at hd hl hr
        omega
    · rw [tri_empty (by omega : N < x+y+1), card_empty]
      have hh := mono_L b (show i+1 ≤ j from ij)
      rw [L, if_pos hx.1] at hh
      omega


theorem total_pool :
    X b ≤ cost b n + ∑ i ∈ pool b (b+1) n, g i := by
  have hs := h.pool_grow (u := b+1) (by omega) h.lt le_rfl
  have h0 : H (b+1) = 10 := by rw [H, reset h.pos h.start]; unfold X; omega
  have hn : X b ≤ H n := by have := h.lt; rw [H, h.stop]; unfold X; omega
  unfold cost K
  omega

theorem half {i : ℕ} (hi : i ∈ pool b (b+1) n) : 2*g i ≤ X b + cost b n := by
  obtain ⟨⟨hbi,hin⟩,_⟩ := mem_pool.mp hi
  have hs := (h.size hbi hin.le).1
  have ha := Nat.gcd_le_left (X i) (Nat.pos_of_ne_zero (h.mid i hbi hin))
  change g i ≤ a i at ha
  have hd : g i ∣ X i - g i := Nat.dvd_sub (Nat.gcd_dvd_right _ _) (dvd_refl _)
  have := Nat.le_of_dvd (by omega : 0 < X i-g i) hd
  unfold X cost at *
  omega

theorem top_pivots {Q M : ℕ} (hq : 65536 ≤ Q) (hc : Q^(5*M)*cost b n ≤ X b)
    (hm : 0 < M) :
    ∃ t, (if t = 0 then 1 else 64*8^t) <
      (level Q (X b) (1+t) g (pool b (b+1) n)).card := by
  let S := pool b (b+1) n
  have hp : 0 < X b := by unfold X; omega
  have hu : 65536*cost b n ≤ X b := (Nat.mul_le_mul_right _
    (hq.trans (by simpa using (Nat.pow_le_pow_right (by omega : 0 < Q)
      (by omega : 1 ≤ 5*M))))).trans hc
  have hall : X b ≤ cost b n + ∑ i ∈ S, g i := h.total_pool
  have h0 : 1024*X b < Q^1 * ∑ i ∈ S, g i := by
    rw [pow_one]
    have := Nat.mul_le_mul_right (∑ i ∈ S, g i) hq
    omega
  rcases band (show 16 ≤ Q by omega) g S h0 with ⟨i,hi,hgi⟩ | ⟨t,ht,hc'⟩
  · have hhalf := h.half hi
    have he := add_sum_erase S g hi
    have h1 : 1024*X b < Q^1 * ∑ j ∈ S.erase i, g j := by
      rw [pow_one]
      have := Nat.mul_le_mul_right (∑ j ∈ S.erase i, g j) hq
      omega
    rcases band (show 16 ≤ Q by omega) g (S.erase i) h1 with ⟨j,hj,hgj⟩ | ⟨t,ht,hc'⟩
    · refine ⟨0, ?_⟩
      rw [if_pos rfl, Nat.add_zero]
      exact one_lt_card.mpr ⟨j,mem_filter.mpr ⟨mem_of_mem_erase hj,hgj⟩,i,
        mem_filter.mpr ⟨hi,hgi⟩,(mem_erase.mp hj).1⟩
    · refine ⟨t,?_⟩
      rw [if_neg ht.ne']
      exact hc'.trans_le (card_le_card (filter_subset_filter _ (erase_subset _ _)))
  · exact ⟨t, by rw [if_neg ht.ne']; exact hc'⟩


omit h in
theorem many_fit (M t : ℕ) :
    M^2 ≤ 4*((if t=0 then 1 else 64*8^t)*
      ((triangle M (5*M) (1+t) (1+t)).card+1)) := by
  by_cases ht : t = 0
  · subst t
    rw [if_pos rfl,one_mul]
    exact (Nat.le_succ _).trans (tri_square M (5*M) (1+0) M le_rfl (by omega))
  rw [if_neg ht]
  let m := M/(t+1)
  have hml : (t+1)*m ≤ M := Nat.mul_div_le _ _
  have hmn : m ≤ M := Nat.div_le_self _ _
  have hsz : 2*(1+t+1)*m ≤ 5*M+1 := by nlinarith
  have hcard := tri_square M (5*M) (1+t) m hmn hsz
  have hlt : M < (t+1)*(m+1) := Nat.lt_mul_div_succ _ (by omega)
  have hh : (m+1)^2 ≤ 8*((triangle M (5*M) (1+t) (1+t)).card+1) := by
    have hq : 2*m ≤ m^2+1 := by cases m <;> nlinarith
    nlinarith only [hcard,hq]
  have hp : (t+1)^2 ≤ 8^t := by
    have h : t+1 ≤ 2^t := Nat.lt_two_pow_self
    refine (Nat.pow_le_pow_left h 2).trans ?_
    rw [← pow_mul, mul_comm t 2, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hm := (Nat.pow_le_pow_left hlt.le 2)
  rw [mul_pow] at hm
  exact hm.trans ((Nat.mul_le_mul hp hh).trans (by
    nlinarith only [Nat.zero_le (8^t*((triangle M (5*M) (1+t) (1+t)).card+1))]))

theorem absolute_quadratic {Q M : ℕ} (hq : 65536 ≤ Q)
    (hc : Q^(5*M)*cost b n ≤ X b) :
    M^2 ≤ 4*G b n := by
  by_cases hm : M = 0
  · simp [hm]
  obtain ⟨t,ht⟩ := h.top_pivots hq hc (Nat.pos_of_ne_zero hm)
  let S := level Q (X b) (1+t) g (pool b (b+1) n)
  let R := (triangle M (5*M) (1+t) (1+t)).card+1
  have members (i : ℕ) (hi : i ∈ S) : b < i ∧ i < n ∧ Heavy b Q (1+t) i := by
    obtain ⟨hp,hg⟩ := mem_filter.mp hi
    obtain ⟨⟨h1,h2⟩,h3⟩ := mem_pool.mp hp
    exact ⟨h1,h2,h3,hg⟩
  have gap : ∀ i ∈ S, ∀ j ∈ S, i < j → L b i+R ≤ L b j := by
    intro i hi j hj hij
    exact h.dense_divide hq hc M (members i hi).1 hij (members j hj).2.1
      (members i hi).2.2 (members j hj).2.2
  obtain ⟨i,hi,j,hj,_,hd⟩ := spread (L b) ht gap
  have := mono_L b (show b+1 ≤ i from (members i hi).1)
  have := mono_L b (members j hj).2.1.le
  have he := many_fit M t
  unfold R at hd
  unfold G
  omega


theorem fixed_bound (hc : ¬ (X n).Prime) :
    X b < 12*(65536^(10*((G b n).sqrt+1))*(12*K b n+31))^2 := by
  by_contra! hh
  have h0 := h.scale_cost hc hh
  rw [show 10*((G b n).sqrt+1)=5*(2*((G b n).sqrt+1)) by omega] at h0
  have h1 := h.absolute_quadratic (le_refl 65536) h0
  have hs := Nat.lt_succ_sqrt (G b n)
  nlinarith only [h1,hs]

end Cycle

