import OMAReductions.R_wp_is_509_203_the_lowest_riesel_number_R1

open OMA.R_wp_is_509_203_the_lowest_riesel_number_R1

/- Binary certificates for odd multipliers.
   A short exponent is covered by trial division using one gcd with a common multiple.
   For the other exponents, an iterated Chebyshev value of zero implies a lower
   bound on all prime divisors. For intermediate exponents we sieve the remaining
   factors in the two permitted residue classes. -/

namespace RieselBatch
open Polynomial

section Chebyshev
variable {F : Type} [Field F]

noncomputable def v (i : ℤ) (x : F) := (Chebyshev.C F i).eval x

theorem v_mul (a b : ℤ) (x : F) : v (a*b) x = v a (v b x) := by
  unfold v
  rw [Chebyshev.C_mul, eval_comp]

theorem v_prod (a b : ℤ) (x : F) :
    v a x * v b x = v (a+b) x + v (a-b) x := by
  unfold v
  rw [← eval_mul, Chebyshev.C_mul_C, eval_add]

@[simp] theorem v_zero (x : F) : v 0 x = 2 := by simp [v]
@[simp] theorem v_two (x : F) : v 2 x = x^2-2 := by simp [v, Chebyshev.C_two]

theorem v_odd (a : ℕ) : v (2 * (a : ℤ) + 1) (0 : F) = 0 := by
  induction a with
  | zero => simp [v]
  | succ a ih =>
    rw [show 2 * ((a+1 : ℕ) : ℤ) + 1 = 2 * (a : ℤ) + 1 + 2 by omega]
    unfold v at *
    rw [Chebyshev.C_add_two, eval_sub, eval_mul, eval_X, zero_mul, ih, sub_zero]

theorem v_separate (a b : ℤ) (x : F) :
    (v (a+b) x - 2) * (v (a-b) x - 2) = (v a x - v b x)^2 := by
  have h := v_prod (a+b) (a-b) x
  rw [show a+b+(a-b) = a+a by ring, show a+b-(a-b) = b+b by ring] at h
  have ha := v_prod a a x
  have hb := v_prod b b x
  rw [sub_self, v_zero] at ha hb
  linear_combination h - ha - hb + 2 * v_prod a b x

theorem v_bound (h2 : (2 : F) ≠ 0) (j t : ℕ) (x : F)
    (hx : v (2^j) x = 0) (ht : 0 < t) (he : v t x = 2) : 2^(j+2) ≤ t := by
  induction j using Nat.strong_induction_on generalizing t x with
  | h j ih =>
  have hz : v t (0 : F) = 2 := by
    rw [← hx, ← v_mul, mul_comm, v_mul, he]
    simp [v, Chebyshev.C_eval_two]
  obtain ⟨a, ha⟩ : ∃ a : ℕ, t = a * 2 := by
    by_cases hp : t % 2 = 0
    · exact ⟨t/2, by omega⟩
    · rw [show (t : ℤ) = 2 * (↑(t/2) : ℤ) + 1 by omega, v_odd] at hz
      exact (h2 hz.symm).elim
  subst t
  cases j with
  | zero =>
    by_contra h
    have : a = 1 := by norm_num at h; omega
    subst a
    norm_num [v_two] at hz
    exact (mul_ne_zero h2 h2) (by linear_combination -hz)
  | succ j =>
    rw [pow_succ, v_mul] at hx
    rw [Nat.cast_mul, Nat.cast_ofNat, v_mul] at he
    have hh := ih j (by omega) a (v 2 x) hx (by omega) he
    rw [pow_succ]
    omega

theorem v_card [Fintype F] (h2 : (2 : F) ≠ 0) (j : ℕ) (x : F)
    (hx : v (2^j) x = 0) : 2^(j+1)+1 ≤ Fintype.card F := by
  let D := Fin (2^(j+1)+1)
  let g : D → F := fun i => v i.val x
  have sep (a b : D) (hab : b < a) : g a ≠ g b := by
    intro eq
    have h := v_separate a.val b.val x
    change v a.val x = v b.val x at eq
    rw [eq, sub_self, zero_pow (by decide : 2 ≠ 0)] at h
    have hb : b.val < a.val := hab
    have ha := a.isLt
    rcases mul_eq_zero.mp h with h | h
    · have hh := v_bound h2 j (a.val + b.val) x hx (by omega)
        (by rw [Nat.cast_add]; exact sub_eq_zero.mp h)
      rw [pow_succ] at hh
      omega
    · have hh := v_bound h2 j (a.val - b.val) x hx (by omega)
        (by rw [Nat.cast_sub hb.le]; exact sub_eq_zero.mp h)
      rw [pow_succ] at hh
      omega
  have inj : Function.Injective g := by
    intro a b e
    rcases lt_trichotomy a b with h|h|h
    · exact (sep b a h e.symm).elim
    · exact h
    · exact (sep a b h e).elim
  simpa [D] using Fintype.card_le_of_injective g inj

end Chebyshev

/-- Iterated squaring with subtraction in the natural numbers. -/
def loop (m s : ℕ) : ℕ → ℕ
  | 0 => s
  | j+1 => let y := loop m s j; (y*y + m - 2) % m

theorem loop_mod (m s j p : ℕ) [Fact p.Prime] (hm : 2 ≤ m) (hd : p ∣ m) :
    (loop m s j : ZMod p) = v (2^j) (s : ZMod p) := by
  induction j with
  | zero => simp [loop, v]
  | succ j ih =>
    have cast (a : ℕ) : ((a % m : ℕ) : ZMod p) = a := by
      rw [← ZMod.natCast_mod (a % m), Nat.mod_mod_of_dvd _ hd, ZMod.natCast_mod]
    rw [loop, cast, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, ih,
      (ZMod.natCast_eq_zero_iff _ _).mpr hd, pow_succ', v_mul, v_two, add_zero,
      Nat.cast_ofNat, sq]

theorem loop_prime (m s j : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1)
    (hb : m < (2^(j+1)+1)^2) (ht : loop m s j = 0) : m.Prime := by
  by_contra hn
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : m ≠ 1)
  have hd : p ∣ m := Nat.minFac_dvd _
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have pe := le_antisymm (Nat.le_of_dvd (by decide) hdiv) hp.two_le
    rw [pe] at hd
    omega
  have hx := (loop_mod m s j p hm hd).symm
  rw [ht, Nat.cast_zero] at hx
  have hc := v_card h2 j _ hx
  rw [ZMod.card] at hc
  exact (Nat.not_le.mpr hb) ((Nat.pow_le_pow_left hc 2).trans
    (Nat.minFac_sq_le_self (by omega) hn))

/-- Each leaf contains the two possible prime residues modulo six. -/
def wheel : ℕ → ℕ → ℕ
  | 0, a => (6*a+1) * (6*a+5)
  | d+1, a => Nat.lcm (wheel d a) (wheel d (a+2^d))

theorem wheel_dvd (d a i : ℕ) (ha : a ≤ i) (hi : i < a+2^d) :
    (6*i+1) * (6*i+5) ∣ wheel d a := by
  induction d generalizing a with
  | zero =>
    have : a = i := by simp at hi; omega
    simp [wheel, this]
  | succ d ih =>
    rw [wheel]
    rw [pow_succ] at hi
    by_cases hl : i < a+2^d
    · exact (ih a ha hl).trans (Nat.dvd_lcm_left _ _)
    · exact (ih (a+2^d) (by omega) (by omega)).trans (Nat.dvd_lcm_right _ _)

def trial (d : ℕ) := 6 * wheel d 0

theorem trial_dvd (p d : ℕ) (hp : p.Prime) (hb : p < 6*2^d) : p ∣ trial d := by
  unfold trial
  by_cases h : p ∣ 6
  · exact dvd_mul_of_dvd_left h _
  have hor : p = 6*(p/6)+1 ∨ p = 6*(p/6)+5 := by
    have h2 : ¬2 ∣ p := fun hd => h (by rw [(Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd |>.symm]; decide)
    have h3 : ¬3 ∣ p := fun hd => h (by rw [(Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd |>.symm]; decide)
    omega
  have hw := wheel_dvd d 0 (p/6) (Nat.zero_le _) (by omega)
  apply dvd_mul_of_dvd_right _ _
  apply dvd_trans _ hw
  rcases hor with e|e
  · exact dvd_mul_of_dvd_left (dvd_of_eq e) _
  · exact dvd_mul_of_dvd_right (dvd_of_eq e) _

theorem trial_prime (m d : ℕ) (hm : 2 ≤ m) (hb : m < (6*2^d)^2)
    (ht : Nat.gcd m (trial d) = 1) : m.Prime := by
  by_contra hn
  have hp := Nat.minFac_prime (by omega : m ≠ 1)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < m) hn
  have hlt : m.minFac < 6*2^d := by
    by_contra! h
    exact (Nat.not_le.mpr hb) ((Nat.pow_le_pow_left h 2).trans hs)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd m) (trial_dvd _ _ hp hlt)
  rw [ht] at hd
  exact hp.ne_one (Nat.eq_one_of_dvd_one hd)
variable {F : Type} [Field F]
theorem v_dvd (h2 : (2 : F) ≠ 0) (j t : ℕ) (x : F)
    (hx : v (2^j) x = 0) (he : v t x = 2) : 2^(j+2) ∣ t := by
  induction j using Nat.strong_induction_on generalizing t x with
  | h j ih =>
  have hz : v t (0 : F) = 2 := by
    rw [← hx, ← v_mul, mul_comm, v_mul, he]
    simp [v, Chebyshev.C_eval_two]
  obtain ⟨a, ha⟩ : ∃ a : ℕ, t = a * 2 := by
    by_cases hp : t % 2 = 0
    · exact ⟨t/2, by omega⟩
    · rw [show (t : ℤ) = 2 * (↑(t/2) : ℤ) + 1 by omega, v_odd] at hz
      exact (h2 hz.symm).elim
  subst t
  cases j with
  | zero =>
    by_contra h
    have odd : a%2=1 := by norm_num at h; omega
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm, v_mul, v_two,
      show (a : ℤ) = 2 * (↑(a/2) : ℤ) + 1 by omega, v_odd, zero_pow (by decide : 2 ≠ 0),
      zero_sub] at hz
    exact (mul_ne_zero h2 h2) (by linear_combination -hz)
  | succ j =>
    rw [pow_succ, v_mul] at hx
    rw [Nat.cast_mul, Nat.cast_ofNat, v_mul] at he
    rw [pow_succ]
    exact mul_dvd_mul (ih j (by omega) a (v 2 x) hx he) dvd_rfl

theorem v_sum (a b : F) (hab : a*b = 1) (n : ℕ) : v n (a+b) = a^n+b^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [v]; ring
  | one => simp [v]
  | more n ih ih' =>
    unfold v at *
    rw [Nat.cast_add, Nat.cast_ofNat, Chebyshev.C_add_two, eval_sub, eval_mul,
      eval_X, ← Nat.cast_one (R := ℤ), ← Nat.cast_add, ih, ih', pow_succ a (n+1),
      pow_succ b (n+1), pow_succ, pow_succ]
    linear_combination (a^n + b^n)*hab

theorem v_frob (p : ℕ) [Fact p.Prime] (z : ZMod p) : v p z = z := by
  let L := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) L
  let t := f z
  have hm : f (v p z) = v p t := by
    unfold v
    rw [← aeval_algebraMap_apply_eq_algebraMap_eval, Chebyshev.aeval_C]
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (X^2 - C t * X + 1 : L[X]) (by
    rw [show degree (X^2 - C t * X + 1 : L[X]) = 2 by compute_degree!]
    decide)
  simp only [IsRoot.def, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] at ha
  have hab : a*(t-a) = 1 := by linear_combination -ha
  apply f.injective
  rw [hm]
  calc
    _ = v p (a+(t-a)) := by rw [add_sub_cancel]
    _ = (a+(t-a))^p := by rw [v_sum _ _ hab, add_pow_char]
    _ = f z := by rw [add_sub_cancel]; change (f z)^p = _; rw [← map_pow, ZMod.pow_card]

def factors (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => (q*(i+1)-1)*(q*(i+1)+1)*factors q i

theorem factors_dvd (q lim a p : ℕ) (ha : 1 ≤ a) (hb : a ≤ lim)
    (he : q*a = p+1 ∨ q*a = p-1) (hp : 1 < p) : p ∣ factors q lim := by
  induction lim with
  | zero => omega
  | succ lim ih =>
    rw [factors]
    by_cases h : a = lim+1
    · subst a
      apply dvd_mul_of_dvd_left
      rcases he with h|h
      · exact dvd_mul_of_dvd_left (dvd_of_eq (by omega)) _
      · exact dvd_mul_of_dvd_right (dvd_of_eq (by omega)) _
    · exact dvd_mul_of_dvd_right (ih (by omega)) _

theorem small_loop_prime (m s j lim : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1)
    (hb : m < (2^(j+2)*lim)^2) (ht : loop m s j = 0)
    (hg : Nat.gcd m (factors (2^(j+2)) lim) = 1) : m.Prime := by
  by_contra hn
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : m ≠ 1)
  have hd : p ∣ m := Nat.minFac_dvd _
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have pe := le_antisymm (Nat.le_of_dvd (by decide) hdiv) hp.two_le
    rw [pe] at hd
    omega
  have hx := (loop_mod m s j p hm hd).symm
  rw [ht, Nat.cast_zero] at hx
  have hh := v_separate p 1 (s : ZMod p)
  have h1 : v 1 (s : ZMod p) = s := by simp [v]
  rw [v_frob, h1, sub_self, zero_pow (by decide : 2 ≠ 0)] at hh
  have hpp := hp.one_lt
  have he : ∃ a, 2^(j+2)*a = p+1 ∨ 2^(j+2)*a = p-1 := by
    rcases mul_eq_zero.mp hh with h|h
    · obtain ⟨a, ha⟩ := v_dvd h2 j (p+1) _ hx (by push_cast; exact sub_eq_zero.mp h)
      exact ⟨a,.inl ha.symm⟩
    · obtain ⟨a, ha⟩ := v_dvd h2 j (p-1) _ hx (by
        rw [Nat.cast_sub hpp.le, Nat.cast_one]; exact sub_eq_zero.mp h)
      exact ⟨a,.inr ha.symm⟩
  obtain ⟨a, ha⟩ := he
  have hlt : p < 2^(j+2)*lim := by
    by_contra! h
    exact (Nat.not_le.mpr hb) ((Nat.pow_le_pow_left h 2).trans
      (Nat.minFac_sq_le_self (by omega) hn))
  have hlo : 1 ≤ a := by
    by_contra! h
    rw [show a = 0 by omega, mul_zero] at ha
    omega
  have hhi : a ≤ lim := by
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_left h (by positivity : 0 < 2^(j+2))
    omega
  have hdiv := Nat.dvd_gcd hd (factors_dvd _ _ _ _ hlo hhi ha hpp)
  rw [hg] at hdiv
  exact hp.ne_one (Nat.eq_one_of_dvd_one hdiv)

def limited : ℕ → ℕ
  | 0 => 0x1e
  | 2 => 0xd4c2086
  | 4 => 0xa038217fc22ff8881c06216ba74a72
  | 8 => 0x129fe547389646eb13572df76ef7d90c72ddd7047f93b4f6aae39d72a81416472e0a4f3fc9e94b26df110357015d33ac60bd3e4f3f9565a67536b1e210025c8f65e50fcf88b9f4ea6035a3fd11f1e3dbd0339d9198d3d8b523d37788d05412dec6a998d2ab0174cdab29907a7cdf114ff2d5c8c7ea3002b34bba00b08b3ddd3f14484b47142f13afc118803ed1af8c791932c5592902bacf8cbe93984f89acf9002b14a0e4b2af2cf47bfe910dbbe36e63ced251997652d065d17f798d9ea5a90e8c5561893f4cc97604ce938109b1e4bf762e06a7e93cfe67bc06a1db0a3743dea9f2ca5fb453702532378d99c5e35e1e90c8ecba9d1cf9eeb82ae0f2faf3cf2ad40fd7b47f8f534647a303f37cbfe5daf82
  | 12 => 0xea5e818be47940d32789758d0dafad621f16fbf63fb5b973e8ac84845895d90339211b7dbfe12519615abf76ded9b9a420d30a8cff7ac3b12433febe9b88dd747fda6a3bda19f78fc184aa533cba569c488ecf8b726a4039f3dd538ac1614e704bc4dec58d5b8c026586f545a49d7902e6ca47136482b5c2d2394c2bf6ee3475c24e061f693c925e9c80f0ca7b61902118121911fc9a00714cbe09262f5c63f1f13773615eba61e928e14105b50e23d2a37fa6621acda0500673f8f8b4dc7d9b1381e970cff25aa7ce3bb5b95f1e374e6f5212bc1982ad62b8625dc0ea35b72a51f52260e692a3871015872c84bdbdb7e6810857af5b7c6de519d62a4f017b29f61803855150c6860eec41ecba8c175d2268ccf79323ef3a19acfeed4f335870048e5a07d40a60f2ad853ced2e18a9f7dada88852cd3f91a9dcb5907f8fcd826901a6622c6bb80a392e08f1b2f12e2c2eebcbccd882ac6fcdfa788c9646992f980422ef9ddb3423574ea15f171917620a9f36acb58804b294c3c375206361ea436d62a510fd869de2f740dffd4306970afd0d6cc85bf2caf316dc5b8d09170628cd449e609b52fb9ccb4ca8f5dcaca72608e7de9e6d151ce941fc50cbcf8fd7e6df9bcc9c254a8b593d8634e0276468d08892bf517487013cdb1904e53a6be349d4f79dfffe10af9634ec18565ac68bb676c6cce96e57623b750d99b209a18708f23a4a95b459dd79bff9a340aa3207309ec892bfb4a52c38413b3b900451e1043580f3f35f0aaf3f7af88b901489a62594fc05b5878bbb3b16612f6626e6567d7b964042ee8f0d584bc0ecf583c5fb7d3fa4c2c5749ee363700c055e48b73be8326cad8a35dc7108ce93e2e234a4561fe04453a138378406213ef2bdc8a7c16ccafefb328279556083177f0ab5351e43ee4e91923b8c3bbb610d9c92684cc51dbc9e79faf6614dd756f906371b236716af49447f11dcf797c302d864e86bd9a0e8dd781df3be52dbc2387a5ddfa2a3eb693ab523a1a7a8a528b5a722146003b490527700d1fd07af5568ddef7a25835c532ebe87e64d01f9c789f73741e2b1312d87dbf916b37f4c2ecafc1422ddc6d23a5823f2d852e63e8172e7b6b034cdde2b2b1ae691f551097822af82f59b12698289c1ad48ea8a1abe3cddb3cada693dec21f91324637b72ec63bfb83f73d2964829d40613c3ad94c52dd9f48a5efecc685eb8efadcd8c6c32c00ad515c0716e39966110fb22fc0970341ffebcbfcfeb4d4dd9dec81146bf1962d17697a4afb41166d47f57682ab386e35f05ff79a69ccc8d750d2048a7b81757729b9402e84d66d177b5d87242c9d26a13bfa9da01d5079462732c6760bfebb7f8bffa74f12bbed1c19100a7fdcc9b30c55a6bfac09600482078ab4783f6e65c084324a8776d2c55e83a2168bfe98cb6d83d770824fff16ceb56790f9b6eba3983b99f0f153cba1c12da97b6cb32c46723532f9b91f4a954593da944c94642dacf466abf7af8733df7cdde333f126aab02a3271bfa2fdb72a8a4c6215cd720f594ab65d1ca663b14017601cf05b8ccd1ca6d2d00e7a13d1d021902473788317880508ab981b44ae2a73b678d113a7871a1a79f4b21700c18483c20c94729d4829e90916d3645b7a33d74ff02b938a2229518dd50e8d353c4f6d3ff80c2e389525bf07af24da0996945a6e8dc1ce15346c55387df07b5b27cd75ff77c89267928796b933e7b829b0fadf7765c84f49ed942af4608e6cba488dbc2119d3204ce177320265fd8336db4cc10ca4b6ffc9740775bed852ae705b7cc0b4f44ab493f26be8c87c3d122ed991d430aad038e05030ff8a065f00d444fc55a4596c651ea0fbc644de369f4d67ffbde7767f266673c7f8b3d9ac356d74911139328f6d3666027ee48373669d6f75676755c950e6737ff6d230bb22c8f026096ec9d2931531650c637cfe9f57098819e524d8cd42b94ea7e9ddd7ae359a9c27505729c05c04dccfbfd304c59e30e82e9bd3dc3f4f542443f415fa307143e66bfcfdbb5f9dbe86cabc6366b5fd6c4115acad9d1a4f9ce7d77e260f374050836a2434c7f95acb5325aa208f88fe7a9901a45d1355e70e1c80c4853674c91403aa8481caf330e59a940bdcc9823f7157bf077d17977605c4b0fe0a9b76eb75c5b182e7864ba7f2b3e1263383b45ac66b76d8719d4460c351d56cb50dfd1226323e50abfd23fc87883c4a0e724317134f362c3bc6227dbba1b6d5ecec2629918f15aad74992e5007b0f32684608505db7bd808f25b488bcef7c1cfbfbe69efb8ffb440f61286d782ee8fc987bc31d221a2df5c1bef1771f714526bce18d6cc5ad2546c1fc7b026853cf7343abf334588baa7f696f69abe8863d35c63491f856009442d8de188435751da3749ba7cd4f3bc523aef7230840986a88a6f251925c4fd9e23367b457c307fb617c44404d9d78195073feabb2fda0e630b0668a882a1f6d82c36bb159e4647d1aaa4fb792b5eaa05ed326ab4900dd7f44616d99de1cbd098681ba4ac6105b298ade24726b279ca0972006ac96dea5a6c58ad41f4d85bf38ebaa75268220aaf66b6c12b826effb3d29ef4e1617640288782ee7ccf4fabd47f9cf89498ddf9025b45c608eb47d81b494e83ddb311e09e43ec4b4f0fdea90ba0cb827830072313bc5993e31319e77446995d3776e0287520e47784fc176b86cc3b9033686c083f4ea5ccc3f8ae25e542ab69b3c4147b2d6564072c326b03ddb6a8c2f378b13cfe16ec9ee6d9dbb32314b2e4b21f53effa3e807e8dc0a991786accf874349a4977273ec69cc77cbeae442c27ed78119818515761dd164d0b68dc92aadf9700df7b96619269780dc9129773d89caeef5fe01ecb239ee2f41f7840a8127e0ae9806ad3e8f33784f8da43000c47dba666dd4155f126506d0468ff0eb14e4d195ae1c55ed29e430e37c3e276e9bd9ef50135149b8ebea3579811266e3cab8f7f8d381d837d9407bcccafcfafd3268f8ba9abd85a6346db0806d473e59b3b815aca1e21ad40e5845c7b95a49a26851aa855283216d2e1e32b4e99b821d7b967b42aec84d2e8c469994b04e670c5a4172b93de09d0c07945304898e8fbd51581235c5a17c01e5847da2e4630de74635546a59898269a71859f25b63654cddd6edce4a70b11877f5d827c7c69616879073f0911824257c3477b08e814fd6cc6a6a0354c8e8cbc6311a9c70a7d99ee94a0538d957e40fa96530accfe74d988ef6adfbd284d4d33917fce9904b398d1c9312523e89fd38f9addcaf26c564a01be54bd04bb14f0093fe877aad2b45f442f99e08e1c0b5616db7a225ffff24ce8515162b021224b9a2a36650d7a8da46b8777f8d4c46e562083d6c47acd2c3a8f76f3881561c350e1b7c4a6633faf3d63e3b37da107ebecd8843db5a75b378d4842e82f8711fa68f714f1f67fd2fb419038ba59601a6086149d062c5cfeabd18639752da2d6336e8080d8e97bc5d6db6ecc2a2aebab832197f9c723ab539913e696b3394162653eafde4c83d25dd0a389f4400f66c9c7a585578c8356070c6cb8f5f64ffa8ebab828ebc91a7219029b375eb9e73ea577085eac6839577ab6b9424a5870db81d75745d57e3c2c5aec6e45b624efea4d9a3b5dc895a0d95aa1d0346c93f7667388730e0308945aa1b42b97bee3e239d783f2465cc4c6be6ed4a7cf0141fcd8d2c440c441986e250e9eae3141686ca8ed7af89c9754ecc3f7cee3cc73c01d1e63a7d04a1ad790d2e4b2497dbd4611673821078f6ef8b0437c7d55d0ad1ff1fd8203d0bd18599ec79c0ef7a630723d7548a429dd1ae123a3581a2ba42d34dcc06990773ed272cb54d9c063d1269779ab230ac0d3b674c48b5bceb92235f37ec21725c641fa9c3698dd0f34681b59e7422d5a70c14b4bb64dbb42bed276b1b0fc942621616cb217e696099f6992887357d97c1f4295ef99c45af1a0083bfe764246e487043eeeaf33be05d9dc896dc3521b508db449633c49a117966035c2f204c7c286abdddcd5d865723b93948fbd56097bc2319f24b0da8bcb69038a264ef9157a682a7f39e32e6571be0fb5f00bc6513ae02cb4e2eb1b155af9467ae42890d29389c45b059eee302d9630cbf062d0a1f48a7482ac00919dcace7ee11670d44ac7d1523339a873f4531acf492855de14ac4a07d852548a16f39938d3537b699c4c61868327a65e98b93d65e84e25156a43882650f9e1890a38a9e38599fc4759678333bdfbac0d33d0234284376e827da4f77de6a0f70b93148a2ec8ab759a85840442eb9695dfb06b15a25bcb188188183a33b53e02ca47f9048e752c40063e3bbf053017cc31142a45b60e01e75e5d585b2c753e0f9f28ebd809d7f0b1637411eb93ebfa4ddd23c8a265479afe95330ef5ccaa9cd64f364e5cd8924fae0b8d6417b8a3afcf77f521f6862a94a4169bcb161e73550e95b6e418ca9318e063aea9f4062ad06c1fac3f72a50adf96b775c1e93d915f426471cd3bc4bb28051ce5d5e7125c621915f5d6306036b1ce7816e61bddb2e9caa091ea15d4396a8c6191db5f1c935493f68f645d040c985b2efc0edb328dcb1da41bd3e9fd57b2e011bd766648b88d32c0a00517626c932b4f6ac7d108e87155e8983091c9a99931e3b7c19a85adb464a3ab84f0975e86eee07951480d6144c01ea82f17ada19668587f53eb071816ff401b93d7eb2e7a9231c51e18596396063fb24b1124b18f87098e7f6e421a234162b7f93ff24ebf18f3639f732f898a939621375c3e240f8b5d95e8f2b24c0c7dcc39d24e17bf65ce94f008c65ab5c4cad39dcb076c35cff2f6492693dff6c99c6093da4ee0734b854fcf718e59a605d982677bf726863dfecf6f079555424dcbe9884bc1cab6a24ac91ceabf5baa7b9a693df8d166a67f0151ad45a1fea46c761e9f701473fce85a1a78ce42097b2ba80e3e6c46041982aaa2103385041f704fd7cf4ad41585f4f82745cab3936833e81db83b5a1d39e609974e8a3ffe0f2487ac358c5bbc5faa82a661e375a50d0e5e213c5b957221374885a62dc9e42ce965fe1414699c1c1ccd33022cdfeb8032d9479ac7c3f988f7186f8f52c38f7ab6c0f14ff48eb4f884956b2c836b7f4db24c6e5f8fb9450f810efb99668b7d81ab25108e799fbe7f46b877f430ddcaa086ee8bdb2103c57e2218bdb6ea581d4703b75507e02bc2b89551fcc021b1530facfaca76b8a14d3f00c41502818879762e5a131915d4c5516510a46bdbb581f70ada6150677591f660510168e598832767251a6b576f3ab5e9c1891ff76258f8ea817fd7500a827b3739aab42d71babd850e884ea7d2275a527265b0a34add1d972383b163a84220ca10823862a72fbe336aff4edb6345f81ac7f4913ad724db1a4de4acd4acc681ca0e1c840d06fde2d0721a909d807537fa5ad402d3009e430abc5d13850ff69781d8e115f680f86825af012af473a8dd553ac26dbff414afe45d12c6b8b34452549f50e43b4d5e0afc96d371c4b86f5ba550a4a34a4e2b960624a8f9c5b24ec6d80e2d509e27b9cff3e597f742aacea89a589a69b998fec0ff1dd5ff46698037e25e4bcd8ed7bbeaf71080f39e5cfb2727b692de815c54c09da4b2251f6de473054327c05029f1a2606fd5de09dce0113334dbe121d588040e89252e30b8582a74445bd757f41e9e661314c361dc1b926723429e534137012b677d3a89f05f4d4caa62ad2ed088e68d8a4460ad460c3bb13d2cfc674b84d0cb8497a1ec82ddf5051f3997784f75a3ee35b6433c518fb4364e35b2e7fa66a570bb41eb5167c7590e9f13f592d217dce40cdfe63cd33aff722771415cc55b517c40f441903cc18059997cddbd99ee45fd5381c290c9067bd3c1b42ba7082a158c05ab4ef3e6df67d8ee20053e8f75f9d70c2cc36f12f3a33fad8ec1b9d99df47fa03bd4c9974fcc9cdf3e89ee37cb892f27b51b2fc48318c7bef32dcb1cc397c96097e14c6e498ffbeb21407e5c3ec60c9cef6c7f32ae194cbe8017f98cdf713092a19f5fb6e5acc0ed48d3267420a4b91f720d2249ada078d8f9546f1b7ec26d089fe31b905fe68047c17a33b846f49efd6dec1ec91d0584d4d80276570dadb1f5dfb27a818a58287c8498e1c2a31d24978ad1a4a3c45d03d8188ed1de17a8e4e9365d164b12424668a06930b0e785c9f55439c86f867f2e1e926710b4f351f35562aee7ad07cd651cf6aca82beb7467bbfcb9b08112
  | _ => 0
def band (m : ℕ) : ℕ :=
  if m < 36 then 0 else if m < 576 then 2 else if m < 9216 then 4
  else if m < 2359296 then 8 else 12

set_option maxHeartbeats 0 in
theorem limited_eq (m : ℕ) : limited (band m) = trial (band m) := by
  unfold band
  split_ifs <;> decide +kernel

def ladder (m t k : ℕ) : ℕ → ℕ × ℕ
  | 0 => (2,t)
  | j+1 =>
    let z := ladder m t (k/2) j
    let a := z.1
    let b := z.2
    let c := (a*b+m-t)%m
    if k%2 = 0 then ((a*a+m-2)%m,c) else (c,(b*b+m-2)%m)

def test (k n t : ℕ) : Bool :=
  let m := k*2^n-1
  decide (1 ≤ n) && decide (2 ≤ m) &&
  (if n < 11 then
     (m == 3 || m == 5) ||
       (decide (m < (6*2^(band m))^2) && (Nat.gcd m (limited (band m)) == 1))
   else
     let s := (ladder m t k 19).1
     (m%2 == 1) && (loop m s (n-2) == 0) &&
       (if n < 21 then decide (m < (2^(n-2+2)*16)^2) &&
                         (Nat.gcd m (factors (2^(n-2+2)) 16) == 1)
        else decide (m < (2^(n-2+1)+1)^2)))

def Success (k : ℕ) := ∃ n : ℕ, 1 ≤ n ∧ (k * 2 ^ n - 1).Prime

theorem test_ok (k n t : ℕ) (h : test k n t = true) : Success k := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨n,h.1.1,?_⟩
  have hm := h.1.2
  have ht := h.2
  split at ht
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    rcases ht with (h|h)|⟨hb, he⟩
    · rw [h]; decide
    · rw [h]; decide
    · rw [limited_eq] at he
      exact trial_prime _ _ hm hb he
  · simp only [Bool.and_eq_true, beq_iff_eq] at ht
    have hs := ht.2
    split at hs
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
      exact small_loop_prime _ _ (n-2) 16 hm ht.1.1 hs.1 ht.1.2 hs.2
    · exact loop_prime _ _ (n-2) hm ht.1.1 (of_decide_eq_true hs) ht.1.2

def decode (r : ℕ) : ℕ × ℕ × ℕ :=
  if r%4 != 0 then (r%4,0,r/4) else
  if r/4%8 != 0 then (r/4%8+3,0,r/32) else
  let y := r/32%32
  let n := if y == 0 then r/1024%16384 else y+10
  let v := if y == 0 then r/16777216 else r/1024
  if v%4 == 0 then (n,v/4%64,v/256) else (n,v%4+2,v/4)

def run : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | j+1,k,mask,r =>
    let d := decode r
    (mask.testBit 0 || test k d.1 d.2.1) && run j (k+2) (mask/2) d.2.2

theorem run_ok (len k mask r i : ℕ) (h : run len k mask r = true)
    (hi : i < len) (hm : mask.testBit i = false) : Success (k+2*i) := by
  induction len generalizing k mask r i with
  | zero => omega
  | succ len ih =>
    rw [run, Bool.and_eq_true] at h
    cases i with
    | zero =>
      have he := h.1
      simp only [hm, Bool.false_or] at he
      simpa using test_ok _ _ _ he
    | succ i =>
      have hb : (mask/2).testBit i = false := by
        simpa only [Nat.testBit_add, pow_one] using hm
      rw [show k+2*(i+1) = k+2+2*i by omega]
      exact ih _ _ _ _ h.2 (by omega) hb

def Covers (mask start stop : ℕ) := ∀ i, start ≤ i → i < stop → mask.testBit i = false →
    Success (2*i+1)

theorem fromRun (mask start stop r : ℕ)
    (h : run (stop-start) (2*start+1) ((mask >>> start) % 2^(stop-start)) r = true) :
    Covers mask start stop := by
  intro i hl hu hm
  have hi : i-start < stop-start := by omega
  have eq : start+(i-start) = i := by omega
  have hb : ((mask >>> start) % 2^(stop-start)).testBit (i-start) = false := by
    simp [Nat.testBit_mod_two_pow, hi, Nat.testBit_shiftRight, eq, hm]
  rw [show 2*i+1 = 2*start+1+2*(i-start) by omega]
  exact run_ok _ _ _ _ _ h hi hb
theorem join {mask a b c : ℕ} (h : Covers mask a b) (g : Covers mask b c) :
    Covers mask a c := by
  intro i lo hi hm
  rcases lt_or_ge i b with e|e
  · exact h _ lo e hm
  · exact g _ e hi hm

def exceptions : List ℕ := [23669, 31859, 38473, 46663, 67117, 74699, 81041, 121889, 129007, 143047, 161669, 206231, 215443, 226153, 234343, 245561, 250027, 315929, 319511, 324011, 325123, 327671, 336839, 342847, 344759, 362609, 363343, 364903, 365159, 368411, 371893, 384539, 386801, 397027, 409753, 444637, 470173, 474491, 477583, 485557, 494743]
def remaining : List ℕ := [659, 1211, 2293, 3817, 8681, 9221, 10391, 10451, 11519, 13451, 14347, 14459, 16033, 16829, 19507, 22889, 24839, 24959, 25079, 25229, 25825, 26773, 27253, 29819, 30689, 33569, 34631, 36761, 37837, 39269, 40597, 41983, 42779, 43541, 43543, 44107, 44669, 46271, 46439, 46901, 48703, 50227, 50729, 50801, 52777, 57311, 57359, 58753, 59473, 63463, 63877, 64213, 64387, 65519, 65531, 69059, 69301, 71009, 76237, 77099, 79273, 81313, 81517, 82987, 83323, 85919, 85933, 86437, 86833, 89707, 90595, 93839, 93997, 94439, 94589, 95411, 95561, 96367, 97139, 97723, 97919, 98939, 103259, 103811, 104549, 104917, 105569, 105697, 107069, 107167, 107347, 108817, 109897, 110413, 111253, 111763, 111883, 113983, 114223, 114487, 115151, 115915, 116531, 122879, 123547, 124439, 124663, 125707, 126389, 126667, 129119, 130139, 130297, 131227, 131321, 131623, 132071, 132217, 132599, 133211, 136421, 137951, 138097, 139183, 140921, 141941, 142619, 144643, 144817, 146561, 148151, 148901, 149467, 149797, 150103, 150847, 152713, 152729, 156101, 157957, 159371, 159821, 162941, 162943, 164789, 164921, 164981, 165491, 166483, 168907, 169709, 170069, 170591, 171607, 175121, 175379, 177073, 177479, 178747, 179743, 180133, 182939, 183523, 184031, 185767, 186059, 189463, 190229, 190979, 191249, 192089, 192581, 192971, 194527, 194563, 194819, 195875, 196597, 201193, 204223, 204397, 205781, 206039, 207311, 207839, 209227, 209647, 212321, 212893, 213553, 213719, 215503, 217499, 217807, 217963, 218651, 220033, 220063, 220511, 220829, 220931, 222997, 224891, 225689, 227441, 228071, 228509, 230017, 233227, 233833, 234847, 235601, 236377, 236893, 237659, 239887, 241987, 244841, 245051, 245533, 245563, 246299, 246731, 247597, 248047, 250091, 252191, 253507, 254587, 256267, 260261, 261221, 262391, 263669, 264403, 266459, 267763, 273809, 275293, 275377, 277153, 278077, 278713, 279703, 281143, 281891, 282395, 283481, 285191, 288907, 288943, 289409, 290707, 291463, 293647, 295303, 296321, 297581, 299617, 299909, 300089, 300389, 300611, 300637, 301151, 301267, 302047, 302111, 303689, 304207, 305377, 306637, 306749, 307211, 307631, 308351, 309817, 310843, 312869, 313777, 314203, 315433, 317969, 318431, 318463, 320503, 320531, 321043, 322877, 323579, 323737, 325571, 325627, 325859, 326047, 328687, 329413, 331139, 332201, 335353, 338321, 341443, 342673, 343079, 345067, 345967, 347201, 348037, 348059, 350107, 350173, 350617, 352123, 353159, 353375, 353557, 353999, 355693, 357491, 357659, 358243, 358889, 359923, 360817, 362707, 363119, 363359, 364079, 364331, 367543, 368467, 369163, 370421, 370991, 372311, 373573, 375097, 376303, 376993, 379693, 381193, 382229, 382691, 384791, 385627, 387223, 391679, 392317, 392737, 392923, 393209, 397679, 398023, 398533, 399281, 400093, 401143, 401617, 401879, 401969, 402539, 403537, 404429, 404527, 406253, 406423, 408247, 410489, 410803, 412717, 414373, 415267, 415559, 416413, 417643, 417937, 419729, 420067, 420239, 423403, 424499, 424631, 428639, 430439, 431173, 434099, 435101, 435269, 437009, 438071, 438523, 439811, 443857, 444847, 447367, 449143, 450193, 450457, 453433, 453581, 456959, 457213, 458743, 459701, 460139, 461861, 462079, 462967, 463961, 464909, 465089, 465869, 466783, 467639, 467917, 468311, 469949, 471127, 471547, 477311, 478837, 482711, 483479, 483907, 484241, 485767, 485773, 486677, 487811, 489367, 491017, 497647, 499031, 500621, 501209, 502541, 502573, 502979, 504613, 505649, 507613, 508979]
theorem count_remaining : remaining.length = 442 := by decide +kernel
def marks : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< (x/2)) ||| marks xs

theorem marks_mem (xs : List ℕ) (i : ℕ) (ho : ∀ x ∈ xs, x % 2 = 1)
    (h : (marks xs).testBit i = true) : 2*i+1 ∈ xs := by
  induction xs with
  | nil => simp [marks] at h
  | cons x xs ih =>
    rw [marks, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · have hx := ho x (by simp)
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h
      exact List.mem_cons.mpr (.inl (by omega))
    · exact List.mem_cons.mpr (.inr (ih (fun y hy => ho y (by simp [hy])) h))

def gaps : ℕ := marks (exceptions ++ remaining)

theorem marks_eq : marks (exceptions ++ remaining) = gaps := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem odd_all : (exceptions ++ remaining).all (fun x => x % 2 == 1) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem admissible : remaining.all (fun x => decide (x < 509203) && decide (x ∉ exceptions)) = true := by
  decide +kernel

theorem reduced (hc : Covers gaps 0 254601) :
    H1 ↔ ∀ k ∈ remaining, Success k := by
  have ex : ∀ k, k ∈ exceptions ↔ k ∈ ({23669, 31859, 38473, 46663, 67117, 74699, 81041, 121889, 129007, 143047, 161669, 206231, 215443, 226153, 234343, 245561, 250027, 315929, 319511, 324011, 325123, 327671, 336839, 342847, 344759, 362609, 363343, 364903, 365159, 368411, 371893, 384539, 386801, 397027, 409753, 444637, 470173, 474491, 477583, 485557, 494743} : Finset ℕ) := by
    intro k
    simp only [exceptions, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton]
  have ha : ∀ x ∈ exceptions ++ remaining, x % 2 = 1 := by
    simpa only [List.all_eq_true, beq_iff_eq] using odd_all
  constructor
  · intro h k hk
    have hm := List.all_eq_true.mp admissible k hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    exact h k (Nat.odd_iff.mpr (ha k (List.mem_append.mpr (.inr hk)))) hm.1
      (fun he => hm.2 ((ex k).mpr he))
  · rintro h k ⟨i, rfl⟩ hb he
    by_cases hg : gaps.testBit i = true
    · rw [← marks_eq] at hg
      have hm := List.mem_append.mp (marks_mem _ _ ha hg)
      exact h _ (hm.resolve_left (fun hx => he ((ex _).mp hx)))
    · exact hc i (by omega) (by omega) (by simpa using hg)

/- The low bits are read first. Two bits encode 1 to 3, with zero as escape.
   The next three bits encode 4 to 10, then five bits encode 11 to 41.
   A further escape gives a 14-bit exponent. A zero exponent is used for an
   omitted index. Parameters for the ladder use two bits followed if needed
   by six more. No assertion about the generation of the data is required. -/
end RieselBatch

namespace RieselBatch

def smallChoice (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if test k (10-i) 0 then 10-i else smallChoice k i

def repack : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | j+1, k, r =>
    let n := smallChoice k 10
    if n == 0 then
      let a := if r%32 == 0 then 19 else 5
      let b := if (r >>> a)%4 == 0 then 8 else 2
      let w := a+b
      ((r%2^w) <<< 5) + (repack j (k+2) (r >>> w) <<< (w+5))
    else if n ≤ 3 then n + (repack j (k+2) r <<< 2)
    else (n-3)*4 + (repack j (k+2) r <<< 5)

end RieselBatch

namespace RieselBatch
def verify (k n s : ℕ) : Bool :=
  let m := k*2^n-1
  if n < 11 then test k n 0
  else if n < 21 then
    decide (2 ≤ m) && (m%2 == 1) && (loop m s (n-2) == 0) &&
      decide (m < (2^(n-2+2)*16)^2) && (Nat.gcd m (factors (2^(n-2+2)) 16) == 1)
  else
    let j := n/2+9
    decide (2 ≤ m) && (m%2 == 1) && (loop m s j == 0) && decide (m < (2^(j+1)+1)^2)

theorem verify_ok (k n s : ℕ) (h : verify k n s = true) : Success k := by
  unfold verify at h
  dsimp only at h
  split at h
  · exact test_ok _ _ _ h
  · split at h
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      exact ⟨n, by omega, small_loop_prime _ _ _ 16 h.1.1.1.1 h.1.1.1.2 h.1.2 h.1.1.2 h.2⟩
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      exact ⟨n, by omega, loop_prime _ _ _ h.1.1.1 h.1.1.2 h.2 h.1.2⟩

def prepare : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | j+1, k, r =>
    let d := decode r
    let n := d.1
    let rest := prepare j (k+2) d.2.2
    if n < 11 then n + (rest <<< 14) else
    let m := k*2^n-1
    let s := (ladder m d.2.1 k 19).1
    let t := if n < 21 then s else loop m s (n-2-(n/2+9))
    n + ((t + (rest <<< (n+19))) <<< 14)

def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | j+1,k,mask,r =>
    let n := r%16384
    let w := if n < 11 then 0 else n+19
    (mask.testBit 0 || verify k n ((r >>> 14) &&& (2^w-1))) &&
      scan j (k+2) (mask/2) (r >>> (w+14))

theorem scan_ok (len k mask r i : ℕ) (h : scan len k mask r = true)
    (hi : i < len) (hm : mask.testBit i = false) : Success (k+2*i) := by
  induction len generalizing k mask r i with
  | zero => omega
  | succ len ih =>
    rw [scan, Bool.and_eq_true] at h
    cases i with
    | zero =>
      have he := h.1
      simp only [hm, Bool.false_or] at he
      simpa using verify_ok _ _ _ he
    | succ i =>
      have hb : (mask/2).testBit i = false := by
        simpa only [Nat.testBit_add, pow_one] using hm
      rw [show k+2*(i+1) = k+2+2*i by omega]
      exact ih _ _ _ _ h.2 (by omega) hb

theorem certifiedScan (mask start stop r : ℕ)
    (h : scan (stop-start) (2*start+1) ((mask >>> start) % 2^(stop-start)) r = true) :
    Covers mask start stop := by
  intro i hl hu hm
  have hi : i-start < stop-start := by omega
  have eq : start+(i-start) = i := by omega
  have hb : ((mask >>> start) % 2^(stop-start)).testBit (i-start) = false := by
    simp [Nat.testBit_mod_two_pow, hi, Nat.testBit_shiftRight, eq, hm]
  rw [show 2*i+1 = 2*start+1+2*(i-start) by omega]
  exact scan_ok _ _ _ _ _ h hi hb

end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block0 : Covers gaps 0 16384 :=
  (join (join (join (join (join
    (certifiedScan gaps 0 512 (eval% prepare 512 1 (repack 512 1 0x2555116a242910a245006804c806e0588a01ac100780529101140808a00000000805e08e9941e052a0170114a407002154a16c860860a02381021408503880bd122)) (by decide +kernel))
    (certifiedScan gaps 512 1024 (eval% prepare 512 1025 (repack 512 1025 0x23ae5e9509f4080c2048b512242e14c01d012ae8ace22026010c48c9b2d242806004e911a01c8242b4c8d34286e5021408a7c684a592b4a805804900900451e8244d05125630f12900000013134455226c056d57a68cd61a2)) (by decide +kernel))) (join
    (certifiedScan gaps 1024 1536 (eval% prepare 512 2049 (repack 512 2049 0x132554851a140410226900c8042b9125403704948807c057190a0c20100c80992c440ec023488563b408602744a22a24434035402a026a3358c540320204402427573d042000000001a33438404142e3020730172024839a47ea65a3728aca8)) (by decide +kernel))
    (certifiedScan gaps 1536 2048 (eval% prepare 512 3073 (repack 512 3073 0x1f23403e020288100e81006a0788066050b5a574e485450d4a044812a140c202016810118000000025a96880c00432a02d754a00e4080f808af52424f212de6a80840648df2d5929122b68d62015024224685017012d725691d32841e30206b01137014d2a4402d02984d5042008d2a0ef019aa2c1a01a0100d80805a042808804048035)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 2048 2560 (eval% prepare 512 4097 (repack 512 4097 0x21202282c2140b80203a81528948502100814e040ea02e9a80660948a2b3802d021508d1122d034c1230a043811d5420302fa1590250099ba64287b604e9114976807e0ad48907007208046025a29d096112a24cb51a01a01346429d82039811b28aa22208d0d121402a0201e014b4)) (by decide +kernel))
    (certifiedScan gaps 2560 3072 (eval% prepare 512 5121 (repack 512 5121 0x5aa380082972e0508d06b00c5c465c8d5329a4803a810154087c40848a8c440370203702ba3402f0494e80de0406c02f82ba0a44680d208c8514442d101241318b4869102ac089f40be011201b81426450500b410d4b244919285e8a00e00f9f214039025404e02a9ac501a4121335405104744c622a43095415500760)) (by decide +kernel))) (join
    (certifiedScan gaps 3072 3584 (eval% prepare 512 6145 (repack 512 6145 0x2ec0270242a82950a248bd01300ad0a452aa0ad90d60164091621568a33dbd0116062e54202b827a02181627850d00ac09d00e40845e056a542c3c42e806e0225b0a2a94a806c042cd013c0805405b11d402583aa0168100bc0f15a0ca0101ac0806004480e808cc922c5d09a4440460215d09626)) (by decide +kernel))
    (certifiedScan gaps 3584 4096 (eval% prepare 512 7169 (repack 512 7169 0x10c940eb026429e543403a03792b10d8410c05040980255ae1420b8017c257411a2214a01901014409a6ad402d0394529023c0ba4e16ab13a01a021201c0200e8081b609080700a085c401b01035c1115202e8142042020a029023aa82e12ab64b64214037024c28d920398100bc0e153b6a81640ae8168086a12a04f0100ac10d0a54035042)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 4096 4608 (eval% prepare 512 8193 (repack 512 8193 0x103f00d5406012a1434ab131209420bc8212a8e810807a80a204aedb401d81aa01f02a4d45190134098f0031035405c0418eaa5ca4680ce0c49a125000000099329402d04443011c074965a026016a259051a0e301020014d014c0911494880fe044859214c850210109221868070071411474680b20849901480852202001125)) (by decide +kernel))
    (certifiedScan gaps 4608 5120 (eval% prepare 512 9217 (repack 512 9217 0x4c810a08709525402d03f408f0216480560405a0484280740403802345092a4628a42668d563680330225181e30449142c5ea14a373013a04034020160100b40d8340b30274d099aa405a0202f8124032812a8402c02245c702e488080058953a25aaa5c069016a77a84ec056a97a462f93274a952294a80660cadab8000000)) (by decide +kernel))) (join
    (certifiedScan gaps 5120 5632 (eval% prepare 512 10241 (repack 512 10241 0x8500d00ad0ac8480900402a0201d813b6a0a10a24039021407c02340bc04f508a326df2e0a692808a08682de078ae122ea0112150816404345b30410f0275a810c07b00600404a022830d7201601014c0e2b62468523a4c892ab402b020210192442aa1b9402e0236485b0000000469522c4ed501500e40000003646870a070810d944d1762)) (by decide +kernel))
    (certifiedScan gaps 5632 6144 (eval% prepare 512 11265 (repack 512 11265 0x1198a384967ad56c6145402a0384e781a6c90f140a62c018020ad40a90325a915a02e015a6948096068aad21f9011404e01bcf5280ec04c8058042b3011c12d01581516a7ec012234069022470d93240360402703445709e00d014d320880101f809d0a240ab00000000406f042410d02944e13a68036029403104283090a24ced423)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 6144 6656 (eval% prepare 512 12289 (repack 512 12289 0xad5a1403002a51b502940826008300600769e8475b29741c28056048fd03900d500c00c509d81756262414752d16a3431402946998a01d011204c013a846e9ba03e00906808c086820605c9d0a5810100c40da22142880415b013004033026828056050be25c5280920688a62440330201b018278880780fb3d01001152a05b0100b01654be88b502c8080d005d050a1402e02018012a396e9da069811c1)) (by decide +kernel))
    (certifiedScan gaps 6656 7168 (eval% prepare 512 13313 (repack 512 13313 0x411e0100e0105146403302bf302b201781b22405b04642806802c42540350235c9101c41190a034811ad448a6a05981faa435702c406d0201a01ca7409c05c42ce00ac080a20ae8a420238102c00919401a012ab4fc573750e50a14100780874091e91dc4438804744aa0a949d0020a3817cd6c810e054f602b5480b60c02f046000000088905150c582a50484106d49)) (by decide +kernel))) (join
    (certifiedScan gaps 7168 7680 (eval% prepare 512 14337 (repack 512 14337 0x7c820004c80640488524017021a654850ab46a90d44b092354a910e394951b28b21aa2e6b584c4480cc0828076040ea0401a81f203d8152f5300a2044a5222fc813444d700203582f219885d2540d2053429c026828458046806c04b007c0456d0a740370202a81012c0ce2202101a80000009a810e0404202017831cb804b04e40eb0344a58152e00000003d)) (by decide +kernel))
    (certifiedScan gaps 7680 8192 (eval% prepare 512 15361 (repack 512 15361 0x85125402e04144bd0564285c009c80900408004162f13a038027c58d0088040430348575da54539cc01c021ad48807a054000000101140b9720270108bc080540c2dd9214880700805b02440530407b8100c80a5a201e811446700c804036044802f0386e8080042809804280dc0578a00bc0808002412440340415e806005ac232145310f5c0d19ba44898394fc21a7845816480e0042ad120bf81d2b)) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 8192 8704 (eval% prepare 512 16385 (repack 512 16385 0x202a014224a8d34452853cc492101d013522d49297ae57055ae4066065403401229014c13a1202f81e21528200e8080b8044e53a3a7212b0774d52640930254e80c8091099a24c8d0a45291019c0a40000004668f0b0a814a04c8b42aae8a32340a7026969d4e8402f020570242d402c0225ec564c513324442851c06755011c08162051006c0)) (by decide +kernel))
    (certifiedScan gaps 8704 9216 (eval% prepare 512 17409 (repack 512 17409 0x2384858234cb99a146aa8a031032cc450070084e92a024025ae888582b6c8c2e040a60206a81127410a02f5a990a01d0174744994af2c440540100b80805a088890ac448e420170105ec08ec3182899aaa401121403a04a4b3212440340384a8e01680c9fa448a941615123428502242a104040d99ae48853a9403202018825a697523203781da9)) (by decide +kernel))) (join
    (certifiedScan gaps 9216 9728 (eval% prepare 512 18433 (repack 512 18433 0x20278100d408a7c1669102301006205351014008603e40898bb4909720168200c809a01080b500c4089b4017810b4551de20168272d5e9933748842a0403304884d500c010d4e2805b0405601cb25505120878100b8089dde409e02b6a5824e84902e572fc280fe098960a01b012b2404202029810148080ba0b5011204ce55cc54807c0403602dda8116690b9143a080b60402d020f80201140805e0caad1624882060)) (by decide +kernel))
    (certifiedScan gaps 9728 10240 (eval% prepare 512 19457 (repack 512 19457 0xcd8d486805c043110a4c281a0040d20401881b6a50486406302d5c8a0a64aa901fc09512340dc051909a32aae95a201e023a8407c0288aa0b03123c01e81844402f03856911a54886f0082de5a11c017a08581a25b48501880890a017010184135021009726042891205b813c754808a0b08501b010068073752c844891209b010dd41b200b4121011c080680ab005805a0000001b48248a84030042)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 10240 10752 (eval% prepare 512 20481 (repack 512 20481 0x21b10101a40891644099dd22c5202801149c0b25a2542a02b8100f80823206081ba075117a26f0d1778ab11a1422c022ccf5123e781011408b120869d82642806e040760236e80d0092910a8803502a96b900e00b225740e4041805003d4126026469613f9c80b00888a4495a92023810a1c1402e02840590448cd50a48052041a4b101341790ed00869215c8bd4054a101a008186041ca0201782143)) (by decide +kernel))
    (certifiedScan gaps 10752 11264 (eval% prepare 512 21505 (repack 512 21505 0x414f020d001d344280e00402e020f40090c8934e528a169888a0b88eb94af55356a7508515d0085ae0490e0a0490132a4f2100e00808e0488d1234ea90aa908925758ba0a2407305382a72b840780248b294a1be815c643096a481015a6928900f80ae2a0d58106d0085154809d542403505e40e4024c28096040540628a86422)) (by decide +kernel))) (join
    (certifiedScan gaps 11264 11776 (eval% prepare 512 22529 (repack 512 22529 0x100d01199a68a910cfc0a112394999a02981054409a2a08c8212e4a805a042485403902a4414f402e01619223888912844db028550593740ee02016811403b8101cc10060040430266ca1aa74064020a5011a01c821b6ba85a22404b04b65213ab404803b43ca02e55310800000086c542b758900f811901000a12c037823201581ec0218152170fe75b5a805e0402a020168113f4ad5142405904a4511010c08d120)) (by decide +kernel))
    (certifiedScan gaps 11776 12288 (eval% prepare 512 23553 (repack 512 23553 0x403b04884f14ac6d7100b410d121609e01d80854b4c2ee3a148910a4c1720ac4a815c0403d0475c9dd50428e0ad406e0202e8262bea010a640300162900dc080580809102023823a893092a0a1025a69e8db20c49212a813f04028015a05a8213682fab2646b51a24d954a28485c324885013416bf278f1500fc085fc041b5025f20100c40840000004a8900f004a953a01781222)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 12288 12800 (eval% prepare 512 24577 (repack 512 24577 0x4a8449445114a6409303a411b0344b3212256e61201e020a13f8100b40c91a342894c04b01541404a022415504d459105980805a08400000026a01882131435600c8191eab402c06017022a77eb5080000009f250a131013eb403b024551e14480610203002ba01b010800000047064255882020c70500ac08e00e008a722405600000000450500bc0813c05a78b65410b6054a01801027c0809c066e90da408b0656b363121114281211478ca57c1)) (by decide +kernel))
    (certifiedScan gaps 12800 13312 (eval% prepare 512 25601 (repack 512 25601 0xa100cc08a132449214f55807206aa15a154fd862405402019011a02801259488502480fe00b80896a8c2808809695920598142246cb2a340cc0436e851a050811308cd525244805e0951d521609f22d5e8501200c5349402b046b6fa011c18ab201d8100c81091445a8e01000aa0144080a809281bc05c8226000000008545e52a9da684806e04e8500c4084d20405804d43850364165ba034015b9)) (by decide +kernel))) (join
    (certifiedScan gaps 13312 13824 (eval% prepare 512 26625 (repack 512 26625 0x528a0a0403e0414059048549201440851dc41600254c812c04048029403d024688e220168101680b34a022826a2cc85c4242b9010409500d80851280000000c57295e80a004ca10a752b30b740380245a891a47309aa022011c7802b025405802866b11c02b018484484b00402f0201c81cc142805c04280a002444028811295c000000101b409e0c5472102f010084042811404ede0a01f8124f5d21a3f)) (by decide +kernel))
    (certifiedScan gaps 13824 14336 (eval% prepare 512 27649 (repack 512 27649 0x70851a2829daa4402c0204381b4015011202c028a18050022a89dcba807302442934a2490e363508e00e40bd00b808d00fc08098044e14a2404b0434cba12d42b17b944aebaf4047028405d0401e016a452c12c48cb6720210091281aa06a9d04d80879009725212051d84c851425b112a3402f029170100b408d4a34048056417a02744a52524283600)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 14336 14848 (eval% prepare 512 28673 (repack 512 28673 0x2d48807204ca500e413544e40aa026431d4201e012a016015a140c40514cad01e0091020c08074076b66d04aba2a01f81620f281549802e048489e0a144851ce2422149005a05cd12af6c917ca58fa953403b0465c805c066806c07c911a16a02012009522648b1021413900d01510a65cb542a94966202d018cf)) (by decide +kernel))
    (certifiedScan gaps 14848 15360 (eval% prepare 512 29697 (repack 512 29697 0x72d101d41280000002158912ab91912a0380102ac0b901001050ac4886121a00100c01452ac54f91a9688900dc088a7e805c057d504244e5bce5c8ade042ef04c552562e8a86730568062084a57417a825c0c284d005301fc086809804d190c242815c08889043c0890118081520891502680cd720a380b0ab5034c089da0b201a92250134084000000385d150cac09d4b886e99c02a01046c080820)) (by decide +kernel))) (join
    (certifiedScan gaps 15360 15872 (eval% prepare 512 30721 (repack 512 30721 0x5b549d8a440300504e8a6a02181161404902ea2c1fc018014a025023214aa632682b50458078e4ab19a244810a09aa901c809a3ad40d60202281d274285178808d12846820e04d005a0488a00cc0da52d4488352b1b4c4a807a04b3d08f005827aa20a5488d3526a8064042e501a8185011409900c0080fc042c56a66080de040360202a8103300b900ac080c0050fe121488dbc39288c20)) (by decide +kernel))
    (certifiedScan gaps 15872 16384 (eval% prepare 512 31745 (repack 512 31745 0x6e9e1a15080f0048a6322802c016527c5710a3436b85e349a808c0749d01500889269104180806209c8056046581407504e486802018020a02e8100b01210a2435e22d7118b08a58235d41012c08a2c744952488f071b15cfa2d44f1d00b00c5a40400124a448060042921a684915a68a806e04e9902f012d826405f02c4a806a080320220000001090a05c818a84c92c2d573132c)) (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block65536 : Covers gaps 65536 81920 :=
  (join (join (join (join (join
    (certifiedScan gaps 65536 66048 (eval% prepare 512 131073 (repack 512 131073 0x10aeac8676000000008500fc0b93a021815a03e01c4e4a9954a40300256f09c23404302c46807a0749664149005c052c26a54f051206b010564080a0082858e050fe1258e82b004b180000002a44ea1a5488d125420e05e402b04d52c100f40a11d642893201c817237a8d0c740470288700ee0433568000000c280ea08480580cd350358085dc54ca55a016010108000000036204200b3280f208c89d1209021c0fa221468d00c01094bc)) (by decide +kernel))
    (certifiedScan gaps 66048 66560 (eval% prepare 512 132097 (repack 512 132097 0x2f8c8090083111ab803804176806804878c56d522741d1022449300ec08e32e50a524a3c0c14ab22215d3142546c6020aa812a0aa028c59cc51a286b8902808a055051c26aa5025c12332015017a01e022c02c0101c81097c792c56201a02627b4a55a500000008a2ac5680b608c959694032033404b06b4f0bca84d850a2403a0202c82d286a811c0768076055007e05d1a2b88c0c24061040170239625680000009739013c09de52691500ec080ac047692c7)) (by decide +kernel))) (join
    (certifiedScan gaps 66560 67072 (eval% prepare 512 133121 (repack 512 133121 0x449532015811c24a96129b6a5ba0b401d20658090aae3a83c0a64926534402c03d591d7338b11644431402f8d813aa88d51270085ba030013c54a8054044bd04cc080680b49100d016683f490954762806404c81c009cd7cc54aad32e47910150100f204053034802c02257006004aa112248acf088900dc0e1bc8404802027011aa48482405302a451a027404804880440216d2dbad509d13d000000080ba050a500d81521a240530506d073a1)) (by decide +kernel))
    (certifiedScan gaps 67072 67584 (eval% prepare 512 134145 (repack 512 134145 0x708e0a584a1bc05f01d5c428a1202c01015008204040d702848f60b1509932550a34a0c8c11c4452501c8081ee07880fa0802e020220112039816224041020a802bb1403603a828162088ca2a765e94698496522aa823604073020368101400805e0403202b40ff02c405d0219e026c07c8090c809205c48b5700600405f0384d25026c080b208cd512355005e08ce52a65f010230105016c0aa3a018022c9528078040640244f221aa7287dc040410544505aa25e852a01881449807c0203301548241a4)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 67584 68096 (eval% prepare 512 135169 (repack 512 135169 0x4f9dbc0240114848a900d012122549190a28af101ac08500e00812e02ca474c912238c8a7254c81ca044d123790a55419cb5223509d4a3404b02021011401682638972562036019a01b8123e8280a6086da2c01f81b3b62806a096890a346892a26141aa14d1d4bc9885cc1c8a10bc41b11414a805c0407d0401a81d21473172655057a02b812339080700b6bad4d82910a0290232b1d811a04881d41)) (by decide +kernel))
    (certifiedScan gaps 68096 68608 (eval% prepare 512 136193 (repack 512 136193 0x41802b02d40350401c81010c0813c042aa0a0190212a4895eb3804a03224143c56914c403503d63254a0168232a48895254880da0853d12f4051026765814ea5fc6453d00e00b5842404c0435692321408404344b51f2402b0348e8491085626468340046c14a54c8603c80ad0c44491125589a3ae6fa9a234c9500b0105ac05e0100f011522023800000003b449b1a1490972480fb039404d0524480a0052897c74c9e3204381013808692248d1fa3)) (by decide +kernel))) (join
    (certifiedScan gaps 68608 69120 (eval% prepare 512 137217 (repack 512 137217 0x4505019c0491405102230018a9449564a48af7a08b00000000267e8090087cd2334280a4040760379d1d330469400000022839d108c0863a1402a025403403658ee00d811d1403e81c222c822201b8102bc0ae441407204b409b020b70101a40aa23b8c806e040c0021509e1a01681ea4243a0218101781859bc5a9d1a2571a7a150013a03201692115121a0bb508060047005c04aad2a4430912e417303884ad700803b0264299221508d128405504e4a889048500d40aa2402f810a2)) (by decide +kernel))
    (certifiedScan gaps 69120 69632 (eval% prepare 512 138241 (repack 512 138241 0x86c3024ab36d240000001606f2d652582f55052a01c021624ac15c243651a015815284b7132150861a2469101141110ab0085726803002551598c343550a02e8272018024216e9982b88857201d8232aa4c96e540cd04d40570414a9101400a500b80485b0582478d0a02e8113619029408500d008e1214f9901fc082e20402b03248a9ee0483e02032810110081a2072f1b288147048404b03f6307f40409004d80b204102016b04700580419302687892a4)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 69632 70144 (eval% prepare 512 139265 (repack 512 139265 0x2b44a23285280900468d052c0916c39086629402c044854100f0080940405104240480201d8100d80810a0957d1346ad93e15081320403c0201a810414100740428a22446e95414280a40802c041402b022ed019ae51195a02e011c2440a06d813a042812a29c8a2a23c1a6c68064047050a035023a0178122b5a955a05a021a442805406db91c6152bfa480780888d4a03b00f3285032809d6a02b015aa40c30234e894009291cb82424016818a476893afa8951595280b40571354015810ce58ad3406a8100ac0913bb)) (by decide +kernel))
    (certifiedScan gaps 70144 70656 (eval% prepare 512 140289 (repack 512 140289 0x11225f00580406002284d90b457005a05c8a2a452dd3a016010be8478444c91aea68e3224a80e2040480414319a96054a02e014ac4310020238106880000000200d00890b840a902647110a9402d032436961e2600e80b98a4402e0201c82a2140e802242f11120a52d45a904ec080640468901281913465a813c0403904060011478cc104141327ae5e89ca844d5013808e3a272b500e01ac910958401c82222878a22772a0902dd220a48134d404603b8c950ad01310b4)) (by decide +kernel))) (join
    (certifiedScan gaps 70656 71168 (eval% prepare 512 141313 (repack 512 141313 0x12d874af12968861a01c0222646855c246e583252bd015c0b09002f02a4680e405a9e3a3c4a51aa5480540405d04442fa1edc091233b4a93a0288100ec0b1049016212022817a100000008a3161142240bb04a42805e0b491fa5403703f8489039012900f80d94a88c95a23848501840957628b070b48c80680a09daa846805804a807204915023c0ea1c84465026b0923d74a4f025403c03040560477c825404b0d5415f36120d082627528e5a04401027c08e5263c1438a80ee0)) (by decide +kernel))
    (certifiedScan gaps 71168 71680 (eval% prepare 512 142337 (repack 512 142337 0x201b019d01640f1348871500c80805e068866a550aa04018010ba8ad84d6d57a09e8231e220110081d80402f02454000000101d011500b40cd0a01c01f284422034026120d018c080720405f016094a0410100c4100c4066ed011009524c80420775a81400608504e00e23a054015ca4a80600c7808e0a2aa2a015813ca405902b402f02f0000000850a62c15d442f02c832900d80cd423403002540300284705624fd0101040aa2a03b813a4403103540b3055)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 71680 72192 (eval% prepare 512 143361 (repack 512 143361 0x2cbf218a040821202c0292027814203a825a95280c80a891068c081000c482aa068c53335a8d7244d352a88eda240678103d41008c0828901a8089120406802e8c80be04066023803c05b548900ac080b404a8110096807c040630276d007a0650d6205501012409a32026811a841e905d529d6255899723ae88100488122082ce1a642b1142402c034428db2360cd0a841580284525013c0bac202f81de45080720454d00dc0859c6402f0201c02a27fd8132b93852a0210200c00816805680de0b080780)) (by decide +kernel))
    (certifiedScan gaps 72192 72704 (eval% prepare 512 144385 (repack 512 144385 0xaaf101480809a046a902001005a08f1501c8111220258200f8089ae0404b0268e8d7c874a90170096040403904021014c78032035248af40ac02033027435d06b2540c60205e81099009913d7151aa68053029808103896865e02c2a2c6ae1b651007e0d28500c00807600000000aa0c680430449495c2034816d04a805a048954a04c00000000394c81ce0402e0264144021410902a609a133868a2ca7b190c5909119a808d1c7)) (by decide +kernel))) (join
    (certifiedScan gaps 72704 73216 (eval% prepare 512 145409 (repack 512 145409 0x22405106c40660527c8a321402e04a4d0d00cc0892a0e4018a02c810a6968d0cc40aa0201e81325405102a4e95e3252a27519b00cc0629103080ae12a402b02f848553a848894689220e9812c3808a5209a813c1829122e8b007806a84c4046890aa5695835788062086482488d00e00e500a808d02a00959166964276aa8ad48996205281527406b020330100c4109346610c90485c428e8600082cdab76491e2f5299ab5)) (by decide +kernel))
    (certifiedScan gaps 73216 73728 (eval% prepare 512 146433 (repack 512 146433 0x19b7402f03a51e1b120b1c3803b0374ae901241093c45280c4040390202281320b381010809dacc448068040370247c809406a842a0848a6605682321408c02348e27268680a80911900ac09214f82150202a015c943053418e99014408666048961ae64a145200890128080700a48056050a9d24449df215e022a06b815d870a66ca403b0387ac97a018015a780340201801d3b829a010c08500b0105200000005e891201b81011408a014c0f1d201601527b4581450b4b7)) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 73728 74240 (eval% prepare 512 147457 (repack 512 147457 0xad00f408a3202101011c0959a88c9984017814c0d8812314f49c217682480972102ac099029c0a23a01e0114a245a06881105120a01780000000234b154a02402e2051811048087b208680d0096b92a866c2022c089021c0dd0aaa5350a476e9916320a5a90d729468952498599628524c8319eab7433b4280c80a2808c086a903041d15201f8102f8186f6690a56aa7d5d72578ca46c5d3dea846aa0c262b9ab09089521403e023)) (by decide +kernel))
    (certifiedScan gaps 74240 74752 (eval% prepare 512 148481 (repack 512 148481 0xb502b81210ae6d00e00403600000000750922078022a0428200c809900bc080ba0a281c604aca12e4a66025aa9a0a8955d1444036020198122740340354700940408f024404d0202a02aa0c581a22813e0284a2202248951248280920c6a7420a6023d247fd022829164241600245200000013215500ce080c80401f0100f4100540971c90b190a09f8103401464201b8100a80859224eb5620be8100cc0816802c42f405802e82895201a818c055021c01b8104a40a900f80ed00e01005a0)) (by decide +kernel))) (join
    (certifiedScan gaps 74752 75264 (eval% prepare 512 149505 (repack 512 149505 0x11bac700780403702874e1fa44e806008c80be047008c04ad95407c06a9680bc0240a018010bb66ea0c44e862b9402d043c9012a0168108500854218c80660406a02377115410000001313ce408b04452d500b008cf1af55d0529104b408058092cd343804e046409f037b495a4015814a440340384e8a012c139875807a04387090b80000001219525280720531116a5aa10a2427f0207f011a04e01022c0bd00e01412a864808604f0a5a023814aa4505aad)) (by decide +kernel))
    (certifiedScan gaps 75264 75776 (eval% prepare 512 150529 (repack 512 150529 0x509500e0115029811223a2d6694c80aa084852238a48752833c0bd011a040630201701d412c1374de40203f8102b41914c44047027429972c56a5e238e80b00a7450378080fa0550d93fbcd100e4089f4740340394085058403f0454a854201f813ce6d09010c0a90c148855201d814208401aa293110a02702011008100081e202c4751f2600000008834295ba084a12c442890bdc0e242c40330201882224404f02067011a144ce00bc0821604951726ab216b8649100b40b500d00806004a856275d808a0)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 75776 76288 (eval% prepare 512 151553 (repack 512 151553 0x200bc085140398132016814b78e80f00408302441c00203600904834604f006c04a82a0082e202c00f501540e60114089ea34701ba0989e42017830b79c9932988a952558809a040440205d816475cc11ba57006a060805c040590224aa70a5cc83500588086078cd0ac402c04a48ad024012100f40a5126671101c0080a404f006805480ac050a901fc0997204d81317810072092a8b62c1320240100dc0f10174080780405302031011df44911c486e100cc0e104c40816e05c80780)) (by decide +kernel))
    (certifiedScan gaps 76288 76800 (eval% prepare 512 152577 (repack 512 152577 0x20220200cc091ab04f3912968b501701008e08285e4a41c80160912c6e83d0091069a8450d4a6403d0429b035608040032b919050c160b26dd2a01501015c0805c04682b806885223aa831e04700700448d1466cb100c00b512a450502a80806e0403403d4a82680529e02300990ae5e80ca0628bb004f1624140360268f1100ac09e641a09101d409972140320226e99bc01f8104dc0de1a256aa00f00d51a2489642258a0b0280ac08880c004ae12a1930103540000000138000000404505a4331412250a0640163b750a00f80b93c2402a0205481327)) (by decide +kernel))) (join
    (certifiedScan gaps 76800 77312 (eval% prepare 512 153601 (repack 512 153601 0xea0c1529294784cd3277aaef2025828244063024425905b9c8d09241093401881011818501200890c02081aa78d0100c40990a0c9011a1c4f98b046850a6405702440730201b01d2e402f02244b10a3915d4239e897a070810c3407303457007404291cd152a11c83c7afb8fa5bd610d00f013ef2021009088070046a25203802aa142a54364cb19a044020438080ce040360238a81920458100c80ee3ae42a100b40ba0bf5d7501040a16a15081320)) (by decide +kernel))
    (certifiedScan gaps 77312 77824 (eval% prepare 512 154625 (repack 512 154625 0x201a0122574918a85545135629922866ba1c1428e53a4c80ce08281a6048ad0b466a30a540ba023406e022a2891a15889fc54681780833132440320226e81b80b3006c046807e050809a0869a2ca40d7038848078041330568e80900729e23680850201a82121488e820230233588ca4c24295058410522cad0a222408c024a2a10c456a10114089010c0c10110082fe0488c5a05ce1116092a2c72b12015012b5404603d7100540)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 77824 78336 (eval% prepare 512 155649 (repack 512 155649 0x4d0d6a015015616743647657e121403804588ea02540e9aa7803502647095a5806602021015a07e03520338100e408500f010e7a22909540805e075006a044805e04d7e02a46828a4a98125440440284e852c3409304c40830268281360a56d0190171c24000000084120a91e120158100c808d02e01192a3a6f922258810204c894296eca3a3530078040680454701080d685fa7403003a3c1c242f1d35790db4c8c817e068cd12340330249f315002e0215efa2a440a303647722a1)) (by decide +kernel))
    (certifiedScan gaps 78336 78848 (eval% prepare 512 156673 (repack 512 156673 0x21403802288f600e00b595d56a502441092a01802092218a2940101e808060040a30204c8200f8048462aa09e110c1488500e8087500868d3a01e011ad436d04c404a02374805805886ba084b503380485402d04798de3218a012a84521a2858310326681340678966990990a01901b484295018009501ec0806404f1d26b50892a572930d24c806e040310574700a204480cc04500cc048809c065005e048814a0438402440d303f40ff02075013a286990b08d3e1c45085224d482ca1)) (by decide +kernel))) (join
    (certifiedScan gaps 78848 79360 (eval% prepare 512 157697 (repack 512 157697 0x142b4d8dacf6e963a642a90104082580402f04a5c807e057112256951123407a025a7090a34034043b2805604036049cebd23e4281100c6950578086ea04545920700090d00d60404f030469a292316a025021a05801015810078045414a31581116124203d0100dc08d246c8b90a840c10254038042404b04018011414c89500000004cda01bc0817e0403504c553d3a6c4961a0ae024c02981012c080b404b9e4201a011cac2806e04c810607882c20)) (by decide +kernel))
    (certifiedScan gaps 79360 79872 (eval% prepare 512 158721 (repack 512 158721 0x22c96600b8080ba0806e025548503c809e8a2428d01c00a212d56d5544429101340895b75cc100ec08074040700207281060c080700938e0140081ce0000000081ba040430228280c607083e2072ca72f429212592b613a412104254a872400b00c54a0d8013b5418a02022812a6402f02380a40215fc100d80be521871500c8081ba090b5014419a9a0320101bc09a225708e3a03181724402f0462420580da0c2402f034948a0bbc08563b908a1294c91000405d043403c04019816a01b0101040a5d24)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 79872 80384 (eval% prepare 512 159745 (repack 512 159745 0x1190a444868a05c8070042f101440809809b21aa0380223e4585ca6471932240330220d23b91352c24030040158123340350214c805e0728a427a486ec08d89aa03b0100b414a00ec189124405b03040cd0224e9e3a32c1c03b021ae40fa033802a0365a913d84030044c480f60449507cc109145488942d48b101400c132748996a040370265905023c09100b413d00f0048394a522100000010d2a01681d08d89250600f0080f60408902e)) (by decide +kernel))
    (certifiedScan gaps 80384 80896 (eval% prepare 512 160769 (repack 512 160769 0x112560953245a4854aa18a941a7023000000105013c14d14194805c06d893a02f81823449802c8d005e044807404280aa06a9b196153bac50512037811203701aa4444504284813a0451d038809d6c2553b0202501011009501980ba22141cb02874b1196152bf8ee92284300d2040b40404d8101a4080b40404b0566c91cc01a0174282c5a6544a923f807c020e401aa38c85ba6807c0252c0c855433b16e911c0406d021be932c648996a842ea4c8929d1426aa21ae)) (by decide +kernel))) (join
    (certifiedScan gaps 80896 81408 (eval% prepare 512 161793 (repack 512 161793 0x32a1090a01d00f0aad3401a81d22848959e2d9a02c0212444992af6f3912a40aa02640470203f023a59b0134c828126058805a02c34e2c2b174959cc42ca6b5692154742060278c809804047052804504640e30659280c40429d00f00808206abe5c2402f02089010e84080a80689a4a0ec024a06c8134d508e2213781127889524180bd1279d911a540340201f0214354808c076cd12e768503580805a0a8ba5ac52b11cc47096ab550066090c5a2340e402f94a13a08601e2d448d15550a501040898)) (by decide +kernel))
    (certifiedScan gaps 81408 81920 (eval% prepare 512 162817 (repack 512 162817 0x445ee55a74311011c09101cc08534a42b212e8c806e0868a6ad42c15b64149046c0d15a3406803d407e0224f453236c9101300890c14034025553d22037812242a810d50089044c099f455b2d0a7709d00d009600c40c900b408507441229a24033024849622c419f02a8034021550d015c080fc06f1112020011c01d817a47e80800e6805a094c501d80807208030040188172015016a8db421a472c11a02e028b000000000000001da6720102240a507280aa22d75006406880ae0402a0354c9d00a80807e051252b7)) (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block131072 : Covers gaps 131072 147456 :=
  (join (join (join (join (join
    (certifiedScan gaps 131072 131584 (eval% prepare 512 262145 (repack 512 262145 0x81e2040680401601cc36c992a844c521609529a0805c06aae1434c48b414302c402c026410a043402f020668243a241a0388101cc080d20c8a54202082b2145005e070a1dce8e814c04c8c8208480b007080ee06c808e0848901bc0993aa010900ac081b0044a500c80dd2a84535aac8489da24f89caa590534142849c065155a06001014004828d894a39190000000694a8a0c0278102c80ad1401b010a14501da06f0101000931a02c825287f894a34a99e298680700a4b1d512c2a7)) (by decide +kernel))
    (certifiedScan gaps 131584 132096 (eval% prepare 512 263169 (repack 512 263169 0x403606841180254cd92a0210101f41110a03c01fa688a5c378044043750d6a0490103a4080c606c850a015814202c8112544486405603d68851277e8096056ce2319882d60240a25a80940a4807806b7d00dc101a6082c54428689920170100cc0ce00ac086720218000000043402c0202d012235709121556613166a900b4135ea023811225895060415a1a68cae01541cd043c0807c04045029773163941aa0224c80de0a11d1278905c24c02b0225b3491e80940)) (by decide +kernel))) (join
    (certifiedScan gaps 132096 132608 (eval% prepare 512 264193 (repack 512 264193 0x202580f0281b00406305040c40424cd10ac66a900b010500ec090b0a80920403b040168100c0089f60403005e751522d44a90264080760509914746a502c809a0b140a104025828c01602b202201923531912016835b14909f28242a344807009480d609c89010c0806c096808607d0d7122e024408a4a017032258ae201e811d5cf650d3e3c0809c044c50203e011403d80b020000001441402e02dac8a4a025010a2868e02f009db10894434280f406f098a2a7006e0909ef21869a0b1)) (by decide +kernel))
    (certifiedScan gaps 132608 133120 (eval% prepare 512 265217 (repack 512 265217 0x18a85a9a64018012a44c87820402c0464a481b9055201581e378caa421402a02f9f15da1290135d4032039588500b010506c0099aa7430d76784d11ab45009e0245a94f7100ec08064055050ab8949033c08504042805806ef5f4a52bd9457e9514940430244d00540404a020a181d2642ae1aa9285c224031022df812c640340449a80740403e02382954a09881c225aed023011e00b00950e5408a2201981b403b030a03d00902807804848c58ca9a023010c44680660414e033b4b692a469090285155)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 133120 133632 (eval% prepare 512 266241 (repack 512 266241 0xb5a23c88224f4030037240a140de05c4b350ac40d50402302a294e871a04ca10a01b013eb8280bc05acd6206c81120650101500c93ad4c480228200fc0839e0408e02b90c9cc24adaa3046918b34c80c009680560806902018032a01f8163344a963463562c2804c0267541019c185db6448508b8196320298152024020a8407d044403c04018019c8403c02182b12a0328152190891a170a954149921ac4a48146000000163940610314d211da5caa0b941550474495ea023013c2402c04644820204e8100b007824281320)) (by decide +kernel))
    (certifiedScan gaps 133632 134144 (eval% prepare 512 267265 (repack 512 267265 0x24ad403405a5c86b21407a02744dd4b78c811e0548542e4aaa0bd53005a040a0040738100c80993a0178132050023203c8114146807406f0901000b20c01901013c0d10cb411d0b04031042450d420268090056020240162358816e088f97a442a25205aaa1b866d501e01cf1201e0252148d91c035811510000000a1123803202146d1011010dda99488f04808804063022402c04672be120d70090a805a072be120418272945008404280540588564852d501700806e040cc020898162261113a845252aa52930a2d08192a4e92e40350201701a201c02334)) (by decide +kernel))) (join
    (certifiedScan gaps 134144 134656 (eval% prepare 512 268289 (repack 512 268289 0x204640810e0609e9368b0084084e500c8111f36090a45e95a238caa29245e214480920450d345803005a803d02b9579534428501bc080dc0851b0a0210112282ea6e3608500b80c19c0230091900e20c0340401f01227b32200c0080b4042805408680f009281320888505501054b34d0ea26430900bc0bd3255cb102880807803c116050c74087024416d02ab8b134c805e02a6d114205e8212d5535018018dea2404c0215c853a54d00de0ac80600)) (by decide +kernel))
    (certifiedScan gaps 134656 135168 (eval% prepare 512 269313 (repack 512 269313 0x20b401da5300172d5711091c0c90a03f01623888975b58807604e80580a2a104fc11a00b40c19202b815a145b903ac0ad0c774806c0246315699149848072044808e0488902340d12a04f01144448cd6040c6049c8ce5122100c01756203b810158080820888a223410f03c5c78546c6a31492900bc0a2015008066056806804d05ca01d010ad68810a08680c8040ce0225b10906ed6b243037a0ab750ac407104c5ada4228050031403e0203e82bc01702ece524802f813d0)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 135168 135680 (eval% prepare 512 270337 (repack 512 270337 0x2012c1063209f011a06002e49241201b010cc008d0ebc0a25a1408901621b458c80760469912b404b02297008e05280fc04e894c01881f2f90b5d401781e33450600cc0807409115ab08c850358089014410054040a4020438182340500275f858a0190201280f7131403504020021c25a9d52742c3ca016813326a80540576100d0085621868138098d9121402c043849a320cf81195808506b00c2a401d8272035817c8434d5201f810b880806204c910364122daf5ce5f4852d12584a781aeca925409e027)) (by decide +kernel))
    (certifiedScan gaps 135680 136192 (eval% prepare 512 271361 (repack 512 271361 0x804602144c22cf5de914160954374a81700488d3c37ce212585d100f008068062888406e997a01b81123897d320158101580857245900b402c22a4985018c08468072b9be049112b2ba8074060ce01e00aa00bc09a00cc109014809d0a036811254064045908066045116a894807804049042c2e23202c010a3402e03d4052047408c0415a80cc0c28064040350648031012092920500b409554015820a54aa9328805f05040b1042402f021cf01035415d52e9c818c05f252a05d017ca5d0507cc0807a081de04118819456c8d3a84699b2099812161632c)) (by decide +kernel))) (join
    (certifiedScan gaps 136192 136704 (eval% prepare 512 272385 (repack 512 272385 0x3c12144eec2018034206b811c01701b4642aa42448aa22b7280da084814808f314a043010b68a81ae040ae04240a402f403f03ade860a5402e0201a819c35a8092084993247478246820c04a9e92e80fa0204a020a9b5953a0160224562f10a2ce8d0a740700238285fb5453ea3197090ac464884cae112311a05e82d2e4032016054ab2cb4a5a8068040e502d402d052408304245056616ac100d4096e36403f0201e01f25411a020c8818c7668d446)) (by decide +kernel))
    (certifiedScan gaps 136704 137216 (eval% prepare 512 273409 (repack 512 273409 0x404202020020e3ac9134c240b1802f02e8c8500bc0b900bc0806808282b8061c5344aae222e4691dc2421502a54f101341298c1406702017030c99080760568e7c75a80f4052990a195017b693005c082a93534047028a280d6050a6019c1092a09d02a4142829c06c48021817ca403a0230000000bd036c0ae00a808901600ad01480e6122c5322b166b16a03a815a2050a02d017b954f5023808d01d01173c184ad740358212844822404280bc045053be52864234680a80)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 137216 137728 (eval% prepare 512 274433 (repack 512 274433 0x4d68a500d810935169805604929200000008480900402b022f2821c5805e02f000000080a40550062054e802b8162142b12284f11121409f02b525835a84ec06c00cc0ae1c19285325403d021428058099692cb802c020e0815518cc500b41214bd9c8a2a8670e8c84047012257b9403003d455522015815af89005a0403c025609e3316100840651d4a466806008135044ac85e20168104b4080d00c02c04744c500f808a3474481660402e023950dd3d58806a0429f0008480d4040380274c8501881a502b409a1a0460100ac1865413c3920a5ca42807405502e40)) (by decide +kernel))
    (certifiedScan gaps 137728 138240 (eval% prepare 512 275457 (repack 512 275457 0x549200f00e544d52919a05d8154194a13a24280b804434d4f01040c8c9229a04889e892a8402c02018818202b815c84500a6084b50ab80ad1201a8200ac121c454042022448e8ab404302015011e44cc1fa019823b98a910238080a0096ba52d52c54aa928922055811c2408004944809e041b202983093224901700403303242809207d1e01381058ab2412c55b901cc08514850867c04680f807085b555aa9d404d191454485de0429500e0115ea4802a03a5c85011008d225ae486)) (by decide +kernel))) (join
    (certifiedScan gaps 138240 138752 (eval% prepare 512 276481 (repack 512 276481 0x4b008807291bc2968e3a44037020170090a8620024127402e0248582920ae020c26119128c2806204d00660402d0214680ae0803a05f4482de041090544280940405502840a70235a80a800000000b9250c7754a24d005e057092297f190a0168214d74d10a8404104240b40394078022404702019012204a8114242edf59752922b849900a8080a60588d020008a8c05c8070082ea9a01a811c028023b04a996a3848118042894a01d011c34040047414804a62805408eb942150a5fc8)) (by decide +kernel))
    (certifiedScan gaps 138752 139264 (eval% prepare 512 277505 (repack 512 277505 0x4c75110a340580454c9502940890a02801420b2026960a322610d00b41192a54515ea0a301347403003b402b020df0212038011432c1206f011aa46d52160501b41258a059019a28ca5844650e2206581062415d1414043016006600000001009a0803a0125900bc0bb6b945151c02f02fa17c02c416ae25201c020ab4a9a2c6405e0201c8112642ad93e42f1020011900e40a91122e2201e021207b021bf82823e046808a05280b00ac805e0403e0334104020298100b40f96c026810a0230212155175c950980e04e81080488572942ea023)) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 139264 139776 (eval% prepare 512 278529 (repack 512 278529 0x114c4c932aba480e60931903940d941e09aa48e82180403704496890110087161a48d6224681d00804702340af022ae80de0468090054806604e9fe00ca816c0403503a9712011c0851a7802a02e88c15a01a810aa83090a87f294a29705648403b0224b014c04cae138803102863005e084fd1a9403d02074022b54880c20403c0201a812920094044889048094042894a35f521a0158100b815152c8030000000004e8d041010500d0080f60470a1aa488096064ed42e84d5a2024821c150ce6a456b18a4)) (by decide +kernel))
    (certifiedScan gaps 139776 140288 (eval% prepare 512 279553 (repack 512 279553 0x40370203681921412d0344030025768a2a44481540807904018030b57880ba044da00b40a51c892e15623c2b54e808e04448643951c384b15e0150136542807c044812a04280c8052c114342a1625433b421488056040360234b3e5207d015ab4d3ddb0402d05e409402019021255d854a68286014408430086da1304c48c82a100dc0e2321cc918614a8dec087140000002029014aa403f0378aa674b5448372805c084a5227b08a0a1)) (by decide +kernel))) (join
    (certifiedScan gaps 140288 140800 (eval% prepare 512 280577 (repack 512 280577 0x41f203f2c242436f0205101f401f0104601315209482622403b02f4adac23629c74024c2140dc02c4a80780f4b1023c080c808485fa15105222406b02016821c016010a0688100ac0c9b214036012125a2804d044804400000000803a0226afd121e50101180581888088084cd2c74d254e14681c005d0901c808a13f8049025988b12a70dd231402a0238c89aa086023adc2805a0750d11200f2040a30206481325504896480aa0455703348240447ee19a020010270095ac1489e3a044017160d4a015030c5)) (by decide +kernel))
    (certifiedScan gaps 140800 141312 (eval% prepare 512 281601 (repack 512 281601 0x4240710474c8613576850a4240a024016b040380402a01940298115246b56a0160201281080000005f64d9a20388100cc0aa2464701000bf222a9424e0514546724439d0202602eb0404704028818a84280b8040670474305743403804148dd8c5489e64b81000201501015010e2a141c004a414f020660204300826007280820453972500000009e3228b1a12a2c220198100b41112df4d052b45505ebc42806809ec515a5dd002940d60339700de055150ac242b74038027acbdd5b)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 141312 141824 (eval% prepare 512 282625 (repack 512 282625 0x2c3a4708f24b88ad00ac0815a04031020180100b0091016019a1a03b830b7804302083800000002a4449240320279495121491d0a049013af80300414ca1aa01702034808076059a10100080ae0403e02b98b500b00815c07680700888d00a80cd0c01582721690a1a2b90066048a9014408a0204089b254ea59a01c0132352912ac4059020340100ac0ad2ba53805404b722a852ed01100862a5c30084044b10b38e8070080710454047023809102016021ac242a01680b08b966140df0245ec502b012500bc0807a0403c0415082f406f008404ca9032812500bc105f248f13143)) (by decide +kernel))
    (certifiedScan gaps 141824 142336 (eval% prepare 512 283649 (repack 512 283649 0x26803a051508e01800f600d810d32f4038040198103fc0a100e010502ec0de25340b4020240090efe129490952276805c084a65c019012a059025a68b210a2457903fc0b200f00a5537408902055836265aa93c01e8108480fe12954890a8403d023508a00d011500f808292090b12a84285723889e322588512b6a992252412018021ca244235a80940428d5257896aa08880a80802b030802e04451a70289880de06acd0a1588132084a952f4073034408f026)) (by decide +kernel))) (join
    (certifiedScan gaps 142336 142848 (eval% prepare 512 284673 (repack 512 284673 0x3b35490914181fe04540a30201e813254f91b2250aaac017013ca5abd039408900b008d22c4f623a02181b634282740470d014c09cac042b5d121a220bb8104f8080a8062855248e868352400b40912c76500ac068806204034040198128000000910d345d6910ac82810a040430244f2934984c19c5848056040f2048402b04686990a0430122045823358705ea86cd12a17d11012c080720a4965269e9200fc0b15a4402b06d47090a8450d018c081e209cb900a809e3248480aa0)) (by decide +kernel))
    (certifiedScan gaps 142848 143360 (eval% prepare 512 285697 (repack 512 285697 0x6b429d4c181ba026403c027468db2f802c0201b81c2f80e00401b812b18cc501380ad8a01c8112015811203f8102a00809204efa9203581a22649d0ddc100b0044d404d8318f04852aa848501f01210a856806005048944b5ba14955030c1005404881820b1005c08c85aa38c80740403902a8ac50a15a815515048c46806605080620d88a2277b1975545690a02a8134266ca0c4405f02027015aa9a850a64cb7960408203b46830c0240a7405404015814aaba80720)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 143360 143872 (eval% prepare 512 286721 (repack 512 286721 0x10be648de2755808808034031402a0201a81036015d0640100580b50d3415b5afc0160100e41091435a5854d4e628552502700bdaa4bc81700804202445116d48061029403504388816a06d671bf550d363413e020248101a01794122101201890c357194ac84990b1409a02b437804d8485f201a020a550848805681ae04eb9021008e92174890a1910d01500809a084ed73086c9e2360b13a048012403901ca4769900c00f500d808e1a01a020a14368020338101a40969ae98d324b869d01381007004880760)) (by decide +kernel))
    (certifiedScan gaps 143872 144384 (eval% prepare 512 287745 (repack 512 287745 0x4242d1ca6c29a0a94036040220200b408e42752da0ad440ab40f202b84aa23e4137020b1013a6241484052043449a5201d01bb9745864900880494101cc1ca2b1891900b80895a054e630abd3474c9542368890c35095d201982a284499545402f02a4f2900d0099345a8852a020029124dfa2d4da00bc0c5e20288223b4f427ab4af19a2530e0114161037808062054813e0422404641fb020188100d00a16a0300200d40805809b2900dc09ea27)) (by decide +kernel))) (join
    (certifiedScan gaps 144384 144896 (eval% prepare 512 288769 (repack 512 288769 0x631100c00809404d110a02b012b258806604056027949501000806204300640405f0234d155ae62589552522646ea2a6403a02540d2022a1392a015013ad44864202f81a22411500000000a2587828500d40b55a03181044808d4a0c401c2015823475d0e2a140f102a403b030404b0314280e20410302440310744916010808126078877002c14042812a0930154d5a81100805e0315080f20952e0c0ec00904853434248772807c040b103e60491802e03d60cd330707850000000aa6b540ee000000004a8a8a01d8101040a9d314c83b60911d4202181626)) (by decide +kernel))
    (certifiedScan gaps 144896 145408 (eval% prepare 512 289793 (repack 512 289793 0x406302442c11a4869a099004988f452000000040a80355ab14a56996543aa80a808ab500b808062084f911219e385c85c163554447092274079020620100f00f5121d2810a240330208d01daa46f502a80cd34184942e040480534d1133557006e0423a042450058051090a01e028920502140b480084805e0448deb84161021869a0aa8700660402e0279080e409909a425302620511501480850170080960892d1415c819c062ea0a0158144027010ae8309ca07d0112027814c2b6fa7cc)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 145408 145920 (eval% prepare 512 290817 (repack 512 290817 0x3a589e14e58adb2023010774089aa027010b340896b04e89ca48031041428054056c55358e83980ad513402d810dec0808c040e103e404502d406d04440e804790d59000000068e84748e4a282a232292807c05ae21d272a12495a81460403904748a58238f056a03d023452400d40912b84649c8ea891e912ac4c80f0040470339495d5148cdda01d81e205e812a22400b01453b5405503a42910aa804904c92805e040460234d8a5a95af92a24b011c854e1fc033014a025013c3403204244a22215880bc04e80c00)) (by decide +kernel))
    (certifiedScan gaps 145920 146432 (eval% prepare 512 291841 (repack 512 291841 0xea112190b88035036402b03f44d90a574020a2402f02453058a0188100b808901480957ca82874c06ced82015810174080a0080e904015021201e010aa649112016812a28881c6048cf84f402d03f4043042870dca021013262c1bd4680800a2990128086ba286956202e810a2404b02047027c65280b806f19120160100b80a562ba0854e0404e02f40450268033020150114c930900ac161728d11b2201c815ce3c620400253d48c6033aec900ac0ca0a17d0112a6941015008a4a84042037)) (by decide +kernel))) (join
    (certifiedScan gaps 146432 146944 (eval% prepare 512 292865 (repack 512 292865 0x152025022a948813a04d10420406b03c56892ce2c22070034c442808005691ac2c8863e0848500c808d9c84c84000000403500f149d1bd4484cc0faf5a23407404da458240330217ab11a241040414ca6120b901fc01802434430602381090108080a204529ca85d054b2468082082fd69605015411d8202181646402c0488ad512f850db22406102142812c0426b0203801430a10062048ad13a69994a022810e01682121238119380585402d042928056040a2029406006f4aafc40548900b00b612c40300224056034)) (by decide +kernel))
    (certifiedScan gaps 146944 147456 (eval% prepare 512 293889 (repack 512 293889 0x2017010884089a26405d0326881ba048d11a85d4d0a01901ca3403402694855c1434b3435c80b604881020402c0127dac36700b202434d4680f60404404144a92419cb1239408a2a948805a040640401b01025c0dd2215680700870600b00b5010411d01e00c523288ee1226f391a36a8902a80805605109f4544b5a43402f0201501a614a8e00b011d9401c0142388ad1294c890b5803002057011b390e55454295023009aca019825ba9b00a00432d9444046024)) (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block196608 : Covers gaps 196608 212992 :=
  (join (join (join (join (join
    (certifiedScan gaps 196608 197120 (eval% prepare 512 393217 (repack 512 393217 0x4d09092c15900ac0a89052d013810684d4280f8040320120054040800424a8138048808c07f3133a84a70a01f8122b405b02096013ab406c0120068052fe9214c951a2805d03282b5e201c821c7804302541010218309066c0809c0802a05062ad0a064019a01b813c44aba9c4404f028403f03248dd3ae828d01a80805a05eb501480aa2a104022ad403e026476b247403002542914a274c10a780a101c40e53a544de34388855c24c840005d191e9c0e1592427a036011a24e5818c8501800911d0405c02d)) (by decide +kernel))
    (certifiedScan gaps 197120 197632 (eval% prepare 512 394241 (repack 512 394241 0x100bc0a1341d280da040580304a87ac04075042468a0a01b0102fc08a0bc629e1202201014c0911a25c851a148fe03280a9b960d020c09d06c01990a46d1292544060204e8222a928900cc0995b9403c054c708f0c957ad40330639e807008496429242a680b902250858204a0103980e5a415880f0043151d280583403d04f4480680462f04e448d2201a8100b013500a80870af5516416005e0428484040b50524080028404406243c302f8c829002c3a784807e040fe01201060468a3aa92e502180de148a280b6040fa035508d01200805c044952209b821a2591200ac0a14ac)) (by decide +kernel))) (join
    (certifiedScan gaps 197632 198144 (eval% prepare 512 395265 (repack 512 395265 0x2494a506a00b51c3802b04642b942015011db407c0289ca601100aa3b048809008945038c0585469491cf556670805804482ae040a606986a9014c08d12b50806e04f0914d84b500f80813204035041489992015013c2870d1214e9501500c90c14f811c03e010370142412227a02001aa01c02014c09a8ad49090110080ce049191a4c680ec0428cf0496ba692892ac7f3b82a40e20484c88ec040d505842e9c2242dd00d01008e04c80540448d340188200e00e5b2a402b02496910aeb7150a855051a4403f02a4a8e0ac)) (by decide +kernel))
    (certifiedScan gaps 198144 198656 (eval% prepare 512 396289 (repack 512 396289 0x9d6294030025454402ac0e50494d126a84a9500b818602080488472642140550438ae90a64f124a142898a2452b4000000042ec0404f8100ac0ed00e408e1ad403a020268233a8280be0488d11b01512a11d0102500856a0210113280640212300902995a01781437893d0118080720830937548ad0a01b010ba5ec23b298f51cf402f026806002240560205682a24405504350940401a8194d5a8a2ca4a9d727402b04b4536421804a05b4c990134048557223b0a480fe04885f00)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 198656 199168 (eval% prepare 512 397313 (repack 512 397313 0xd12a017017284043034669a0c015022a5c280a202422965154e1408d0204c024314735011c10a4a017010244131d4082017aa450500b8095013808d5238280600ba0000001623418b020a101dc2402c020660200b008b1a01d010a02f0091a828208ea902581950d0434901140994406d813a6449d010c0808a064994b447009a0428d92a45859800000042953288b3e9b78ce15401782129404602b8a9501381623a25d008e048ad00e0136667402e03d4d05ae5403103282853a65480e20990d54882a59b74c8aaa44900620)) (by decide +kernel))
    (certifiedScan gaps 199168 199680 (eval% prepare 512 398337 (repack 512 398337 0x17264709017c0cd34016821b100000009d4a36d227254637012090a05701b12495244e957415485142404703ab6b50e38086ba0806c02784a4b0add12942892255080e804af90cb83094a01d034ce44894b04579022448062084b50b141580526aa162154788403b0268a806a066481404e0429b7672559095201c022b86e8350048996c54bcf02c404504021010a01e00000000225afdab4402c02d4880720aec92c98480fe02c222428e3c848850100084d80)) (by decide +kernel))) (join
    (certifiedScan gaps 199680 200192 (eval% prepare 512 399361 (repack 512 399361 0x22d1404004140320401d0100ac099421403e01e2d0a88c997a384a58a68e8cb068faa09eb92201500b08f5349931903740a80000002c668d1030161cc34495422406f028bc8a0c141520274d490a8803202052815426a80a8084b500c01258ac804c030803805359850164109362b1466a148cdb6640b404d80400201d8300bc1257a145293eb809d6ae42d824a825c057323a01a018a44162023472944972ad820228212e404706017813b04095120cc810e368891a1320108bc091fa5)) (by decide +kernel))
    (certifiedScan gaps 200192 200704 (eval% prepare 512 400385 (repack 512 400385 0x4035026404c0217109338c28e8205601128404502e4f212a82c0aa409004140920201b8101080845a05b807e04329145402a02640350401b01d415a9264b61240000001e1490899eab5ac500d808892880f4045551c2405a02774aa426928e12640c00298ed5a27588592e404d012210254101aa0403004b402b02015021a124031401d010a01b0112e5a930a78caa4a3805903e9b0910e806e0419e02b4e963bd708a3445c95021410d12017010a0528253ebacd12158a95223c224872d3a02b81017808d7437a80f6040a801600620406f048)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 200704 201216 (eval% prepare 512 401409 (repack 512 401409 0x82cc0ae936a3a161837448501381110ad403802026016384a9a8214889b424a992a2750066043090b4405b02b4a816c05b005a046cf0205f010274131141008322040ab0307d52723450d02040861a0240202bc0b10d6408a00a80805e04e8102086000000175d4512020640142e428d03b848066056940000005a78edaa01a010a8668a00dc108b00380601d811c2c6a51202481f2016026a540b2022802b0287b41013011542054812aa8301e004a810c00000001515206d013cd409b028472d7274c89643241ae404f028479200c408a0ab8480d40)) (by decide +kernel))
    (certifiedScan gaps 201216 201728 (eval% prepare 512 402433 (repack 512 402433 0x404f020150155f65005e0407b03b5c8d5444a80540650900dc0a514f989142f4d0602380805c05701d0080490201e0100ac0b14a440b1036a680600803002023815a142b16bd45223205b811a25c583628144058a8276b502180890114119d2348bd224429200d408b5a47aba2201882320558254140570234700600485004648ade2740a104044011225a80f40802e0459a806406a80a80a8a875a8d15b89658a35eb50120080820a0815a04880580404f02043019a9488086042a90d0809a2a02301032409800000061405b0216af14a029013b340700449cc4918ea121)) (by decide +kernel))) (join
    (certifiedScan gaps 201728 202240 (eval% prepare 512 403457 (repack 512 403457 0x101b4080f0080730224c00000028a84a911a264851ca4ae901c80b300a8134b1680ba06a9552d50bd6c77458382781404704c4e8dfa14559019813500ac082b40a1009a042950a054015295b3a1a04a0113084c96a38c8a00b8082f60807c022478a3252c0a96d4e9201d81e2b407302a98853ad80b8031407e0328480e60408006280870254e81280972500a818c902a58a241dd04017011224066020a68152c8a8582286990a04d01d574895012808e5c400000009603b40d9837833117c808e4206401142)) (by decide +kernel))
    (certifiedScan gaps 202240 202752 (eval% prepare 512 404481 (repack 512 404481 0x9115eb4449d431d281a00848a4605536f2171813dc4a9924032010c01701d665884f0a8d0a13402129508d01d00a10a04c018338c806e05482e6060ad6b682a5543933601700c542024820234080900c4e11b2430542282d9ba8409102290a5010008a4a0ab823c6415e0226e851b5406c0201e81db062a9122b88174452814404699010011d01dc0814205ab1dc741370205b011b2512e6a0e58152f6048270865c486e17a7890f9a01700000000524980a205280700)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 202752 203264 (eval% prepare 512 405505 (repack 512 405505 0xc4a523945005e05efa014c0816a0803e0000000058ae3a04d0100b41453635e82c804e80760413805948be01a40991cad680f6050891a186880000002d88990bb4880aa05769151848583290959d080430544ab262aa52e523b08e1b16f11f20308273c4f055be4dc9aa1998d6a03b016ac4901fc04a80a60748d0c25c85010808762080620216d007a0402f02a807504552bd01900e522a44956224052027402b02476488403302015021524289096052a019013d4a6e91148e1218300580242202d812234c80a80)) (by decide +kernel))
    (certifiedScan gaps 203264 203776 (eval% prepare 512 406529 (repack 512 406529 0x2026010168151b42408f02038821205c01149bcb19c88e89e40190264b402c0201781da1405402568ad09e1900cc0cd345803602037811214f00ac040710201e01073c0832a0848523a8a9100a80852a8403c027a6ca00cc0812e0848900b0058476bd1e76c81ae06e850110079750899a03801ea01501b3f44862202c81628568a321402d03a406a0215185f24c6ad12eaa8ec40408200e8145220318100d4099324803b046241215080b00450514a446b020190103440884550d42a40390160d1512c3a5404e037)) (by decide +kernel))) (join
    (certifiedScan gaps 203776 204288 (eval% prepare 512 407553 (repack 512 407553 0xc6540208108481861a6402b024448a1a0805a02198a100f40ea0d04a9922528832426680b204d863419ca51a01a0200ec11500c80f0000000201b810c5009942145821432cf4782805c0426a027428398084a5ac04201164412114d88b1010411ee2017813d144587510d026c081000802e02150950a1bc020c88480ee0689d4a6803002f403c02073015289a6a02302625402a02b9ea93d78ce500a81710d7005834ea16a01a0200b41335a5405602062810c08b8214e62aed214d5100a80a14a0210101440ca6a53c4af86ba521548090046972cc)) (by decide +kernel))
    (certifiedScan gaps 204288 204800 (eval% prepare 512 408577 (repack 512 408577 0x11a3848a4b558aa2a17c893ea8af500a80ad0b545009e040660406b0101e00a91282c2264280880b6f15a57d210a484912b440b502052011c151b5036c0b13554072045402e03a4a81ac042c105a2400b00e96a02901d205e8154c84d6fc043826bc403b038749daa47eb9028808054046a93274a822c0b3094a01f01ba098023c02b0142b86a90a019012c3828066070e95aa7779039013512742805808cf500d8081aa052b57ab87211a16eb63c26761148c29605640890a841d7028)) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 204800 205312 (eval% prepare 512 409601 (repack 512 409601 0x294f198e690ac906910ae69e100b0048260ac000000228caa340160100cc0954ac406902144805e0241a2ae9500e808e12a5230024241202781a2016811e30048687298a07882321802d029405a0228a8066084ba8c08501a2d5080b8092b51454042026548a52194b94a5473d00c40b1011409533a40f8020278192e4c860a1404d02247094338eeada01d8123a802d02ecf094a03c8201e01651344a823c056808a0968a180000005089ea039012586481000408e02033816201c8233a4add4a8)) (by decide +kernel))
    (certifiedScan gaps 205312 205824 (eval% prepare 512 410625 (repack 512 410625 0x402f02215015409a00d80915c24285109808130044a14a021013248292224404f02d4885162404c042444f02b9681c405e80c00802b0324a8962784810e040560294114041429d4a020011a03b813512c5a0158122f910dea04e01048c1310a050012201d010244111013010b4c29682200428e9225a8138044a5e203801ca444cd0a972bb1314c80e80768500e01053c015021b6429e9000000046aa01a809d4a021023c45899f40405d0215ca91a394c14a0748172740960494088051)) (by decide +kernel))) (join
    (certifiedScan gaps 205824 206336 (eval% prepare 512 411649 (repack 512 411649 0x8102061153407c016a02d0100c00886929500c00c27cd8c807c06a8d00c008909bc0a1023011e2a01f823aa972501a8048850e5192254a36cb100f40898274a9a22352c101240b572017819a544de021408903080807e0402a02255164a0158100d40806204c91011c08d1464c9600ac0850a24d0232e4097024548ea56688e13244805e0590903b01918b248966c440cf02c240a7403803e432132744855a64a81cc046eaea0848100b80e5a5340900334e80b0046cf2201602641403f0245e8a0a02d811124085345)) (by decide +kernel))
    (certifiedScan gaps 206336 206848 (eval% prepare 512 412673 (repack 512 412673 0x890168080d002c34bc281560944865280540670b226a0a10af809602025030a0278090a8e00e40daea0258142344990c03981ea3428b1ce72806a08680700a0cd00a8085d604c859e04056029ca8233242e112066820c5240a1bd0212d471a057403802946a1010c0ca32784aa01540a2ea01b8123346d5bbe4280ac086da2a5513100c0080820ec8240082d93d0403304150805e0a8899201f828a7a8910b2c0809404711520df812b45681780591d01a808503ec1858c45f4d3235800000020cb)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 206848 207360 (eval% prepare 512 413697 (repack 512 413697 0x805802c920858100f80be00b40809802c9a55e99a444c95218010916a41393414038029404702c4a9505aa6c9a35648d0605f279a020818a657890a01b0108e40b900d008084042c1b201c811256711880000004036023405c039494d326acba2b150810e04034048c6c12a45ea502600a60c26a8e1398c852222c2484091020740172140ba01256140548174948f59224581012014100a80807604695629417802948dd1245a9102f4119353803a0265448542a103f00d507580adb111dd4d50be7254d05812059a5402c0628037023849503380d952016012201e82222)) (by decide +kernel))
    (certifiedScan gaps 207360 207872 (eval% prepare 512 414721 (repack 512 414721 0x102d007801b812b7848076058da0410085125ac026ad7a83d0095808c0402f0448905066c080740671a180000003c92027820160085000244a744a56b0403002886805c040c504e4a8098082d4b0b2d6a0db011a01a01024010500ec0b900a8133653403004028010c0168112d6c00000012a2729d03e009e43990a9125407404033031a46283e40242215ca100ac0d1125b73e6c650954aabf1900e80895201b8100e41423a180c1032c6951a054011a027823266a808c0772a1a0a98100a81125a0e20224a4297d40405105e430500dc080b4056d972015814224041022d4e5343)) (by decide +kernel))) (join
    (certifiedScan gaps 207872 208384 (eval% prepare 512 415745 (repack 512 415745 0x33406805d7e891d249310a034023d8429d05c80895a6870515f48f143ba08b34d72927201e021aa4299aa025023a681ea028402a030468d30000000407e02b402c02755db032628054085007c09a958d845050e147409090e6b189222d6244206b8222030013e447293424aba1d05680ca088897a14edd017c08d0a0158113944892b4771e0a01b81664405802568990a94048862fa240298132b4a80d80406302c569a00c811900a80ee2a64281fc08680ae05048140fc03448bd01680809a0)) (by decide +kernel))
    (certifiedScan gaps 208384 208896 (eval% prepare 512 416769 (repack 512 416769 0x805405499340220100c80dd2a64885120c8010a8670e8b04280e405d05a000000047005c0c6b67aec5473d9403a040520100e0108b08e522b468900a804914074020240142d948b3a5488d3a14e8a0a64a80b40888900ac091116411d141528d620429a0a01f01015410e42d449921216664831101981952203c027cc42a100b411e12079015d48056020178142b4cd50b38c80ae0456e0a25d00bc09a00ec089ca3e4809110d00a80a5d254076020168212a24b20458131e05ac744916206081153407302035018a03601a21)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 208896 209408 (eval% prepare 512 417793 (repack 512 417793 0x42805c068d500e80ed53a46805e05a80780ae8084054851a032010c442c60aa84f6d25551d1a9802a0215f0d01780bd2b24d00580cc86a299eed0b75c9d44462a12a0170263240430203502d201c021214e856a84f1100b0048280d5042403804019822203d81a201c011c64289221404d02018015a017018c96ab200f008f5a454991a5608a0114098b0e84b4042e9e2f86864b0c2c91dd4043025b0c15ae888f8e078000000100b01317d2ccc534842e1132cd6cb4515353415004d803c0224d06121)) (by decide +kernel))
    (certifiedScan gaps 209408 209920 (eval% prepare 512 418817 (repack 512 418817 0x2340bb042a891fc6805901e0a2a0738142b438a5000000072851032b3dd96999a04b030a0468114158a501c015d2ac80410201c020a0178113a429e00b00831e0495d335407e074969a0238100ac0403202bd91d32038824a355091258880620403c033529b1201681032c0808a04060020778106800a5036814eea157218a4805c022448500dc121126402a021eb0a3a01601345849e348470b3e156811808280780245bd41ce02380440474044021588054044a94a18a806c0428a3c1)) (by decide +kernel))) (join
    (certifiedScan gaps 209920 210432 (eval% prepare 512 419841 (repack 512 419841 0x63252c74cad00c80805e0491e02240480203581d925e0d2406e0201a82232828564e802d0224046046403b028d8aa2a64a814404a9953540d20214574906b1045408a05cc0a10a34aba014c080f2048818e0403e023928212540530348680f8040300694f0e01400b5420248101200913dcc08613d41490162d2a0bb009002f02f46913a14060040f181013c0ac0000004140d202036810b650998b4850eaae56b51226c922401b8132b0000001007404c852202e82015c08d161c0814c0468288083558a44078027405002a828054042995235880d208681300)) (by decide +kernel))
    (certifiedScan gaps 210432 210944 (eval% prepare 512 420865 (repack 512 420865 0x92ba0510200f40a10a4409f02489c2724e18185062d20d5489e01780806e084fa6c242ee0514e890bb40842e0488058080470425a8d3a01e0201240d15a015817202b0101741511445a823c046854809685a234038046407b02015011aa405006240a902541240426082020a96d1202001425428622884a500e80899401982420788103c010070044bd34549126a9402a040180122d58851a04c827005a91540150200e008582043810498091080b2f562340cc0161d3a442ca5e35281d404c808a0402b023e9014c1)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 210944 211456 (eval% prepare 512 421889 (repack 512 421889 0x55005e0848826ab11c44c9101240c252557051b1802e0434c9501080809e078817a04067026803704440560214e807804041024473d0504492523550612588b900ac080a0088808c0c29b9201f011574a9522f54861214485221403903a9b090b05718b07094a34080066829b220180114680bd03200be05680ba00c012c902f92ce448316059390cf4098041d8b60a04781b2c40370218042023849562390954a24c9e322c5813c4403304846aa52b95350c2)) (by decide +kernel))
    (certifiedScan gaps 211456 211968 (eval% prepare 512 422913 (repack 512 422913 0x1ec740880422c1ab405b040220112648953d84044029428500cc0d21294278022405b02282a113d788d123bd21140268195246b505f00e18c6448056051092a029021a2808b0357880b200000000807204040021909890ee552f2c2a946847005a7985f4101600481483a023450d747802a03a4d00b0042bd341488a12180b704a42824c0240a14043022402a04038012cf40440448a809e048cdd4345730203c0212b406d03e8e955404e82934)) (by decide +kernel))) (join
    (certifiedScan gaps 211968 212480 (eval% prepare 512 423937 (repack 512 423937 0x80b205aa60be6085323422604b5c48f8480be051714df42ee1201f8100e80c51ae83052acb89514e40bf022048175e407502967090a0168232164000000004e928562018810a08803141803e04d4a806c04311420498184017010a1000000099237435d25900a1d29655d1205d00f03ea3202d81020c08924146909129d05a01116ae4a85fc788b5247b08d42752e8b0d36aa46521a2946a5332806403187258201f0103741009c054ba4a2550a172811258ab9017c0a100dc0fa525402e0404f010240080e206680a20)) (by decide +kernel))
    (certifiedScan gaps 212480 212992 (eval% prepare 512 424961 (repack 512 424961 0x100cc0d505480dd2aaa12e6201f026635e953215c01db1449d2a254a19a45eaa3a2608e3db5b118a23c13c4eb50374095122404404348806e0406a020168212e5ca101740996247289cb49e89249e082f608a8056088b51694f006006d4500dc080d40569613146809604136012125b55a830009500c204d25143911522019021a2410f023518404542915ea8a85122404202a0054040bf02144022425a80640)) (by decide +kernel)))))))
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block16384 : Covers gaps 16384 32768 :=
  (join (join (join (join (join
    (certifiedScan gaps 16384 16896 (eval% prepare 512 32769 (repack 512 32769 0x9e3aa96916008d0d010810922017815c388a67214280740000000105015008a13a42aa00cc13900ec09e010c0a1ea03e82321413404d402f024807d02a83198a02d010144131a2440b50442c42b4033021402e0217280f4087221215ca10a01c8101401353334d0e9201d8112248a90a2508cb04807c04063021fe0209e0d5c6c6805c06745bb1ad1d2a74c86226a2c94b0)) (by decide +kernel))
    (certifiedScan gaps 16896 17408 (eval% prepare 512 33793 (repack 512 33793 0x80820804c0201d81351402f041948501641050a6cd21a35402c02070020a0150245fa2000000101240ba5225080e404a8e92282d99aab8491403904c470054040380401c816b4403503a8280660488e01101094a26c8abe0650d010809103441254c2438503b40a24ce86810e0403604c4280780632904600b100ac08dd2b42811c0453222b4e0f03440dc0268b011e05a8054075111201c010b0419d04f450d625409604a55d9020c09114079024a9403d048543c840df055)) (by decide +kernel))) (join
    (certifiedScan gaps 17408 17920 (eval% prepare 512 34817 (repack 512 34817 0x201d813d280a902e50a622ec4890ad40320202e8200d80805e05c7c04d48979008885931549a620168274788914b0403802099810cb4a806c0404c0634abd74984890a0406c030668961205122694101dc089132ac852476481f80469d22546b38201c014a023015a144cd534403802446805e0588b145929512d48cd743803c0212d8101141006a04485093c0811c0405d020658102480ac902d5b23405404b)) (by decide +kernel))
    (certifiedScan gaps 17920 18432 (eval% prepare 512 35841 (repack 512 35841 0xb3694a026015a0258100b411a3201b81bcc80540000000055156524882ba0ac8901f80d61e28901fe066806e0875100b8080a202c2294079032ca8d00f016e23856d9045c11908b009523374962c240330201c8256643652af405e060178100fc1052a02a012ab5b09ca07681030010082066d94a48c8501101051282400b80b501f00b90aa4e850a69848c4052020ea810180125c3384b96a02701ba340ac03477113a88c83960417a02740d80234057022)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 18432 18944 (eval% prepare 512 36865 (repack 512 36865 0x13e0408140090b40000003e52bd621908a2bf6a821407c88747114a01602121508e12034021b04f1902ec09e00f008e2a740500202901cd17a808c0768078080400202d013201a81ca2402b04c5aea4a4408302498818e040350354880a208495030008600c81450c242e80224053021c50116a00ad1be46893c24a9925d814a061494d01c008902180816a08689ccf40500488481b60404a02586a54a8403104a)) (by decide +kernel))
    (certifiedScan gaps 18944 19456 (eval% prepare 512 37889 (repack 512 37889 0x96890ac8289096250a241f502276a5011c0a94c2429a00c408dc37402f0238c8900b408080044c502f40ca6b04a8a0b9469d00d00b107d40853b301012c084000000123684aa61e0500ec0c601c8080880c545d20198162aaf050a742851828185014c08e23e468056078890bdc0d900e40aa0e740370257680880493dda03d00b18c553b5295526402f020cf01177008f014c1491403a818401582121)) (by decide +kernel))) (join
    (certifiedScan gaps 19456 19968 (eval% prepare 512 38913 (repack 512 38913 0x992a8b48922041813aa45363a44b09045010983352c124c42805a08045020bc0201180da5c028010b45500be040b70264ea900e80e9646402e0202781e3b88aa5c8ab49016c080900808b04248820e064a102e409e017c0921a976911000000086910a34e91c234160044848d72d48806005285d4074891a442c901a40ea8ca405a03a8282be078805a04280560404e025b339ca015012c780630297098ca0)) (by decide +kernel))
    (certifiedScan gaps 19968 20480 (eval% prepare 512 39937 (repack 512 39937 0x32a0928116a5311abc240a4403d035ba805c0402b0238880b804d210a3802f0202d01143403805a4d00de04ee9a2482f14ba56e15a5450d224000000100b4044d61aa5c91abc468a9a0220142c4053020160100dc100740243c3828d12184c900c00a52c452891a08f81423413802543031804af2664402b02b9c892458ccd0e1577d14242af0201d0200c008a0ad408402023812294032026a3198a1b40182e4c808e0)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 20480 20992 (eval% prepare 512 40961 (repack 512 40961 0x100a8082e8054485405702048810c101231a4aeb10a017021228f190a7804e0275a485a09e5008a911cab6e99c64c89dca44a574340470274a9b2a04781e20460132d404004c409f02b42b403c7cc505681421c142581829500b80fe3224030022549e9225685024008080082a16a4469983f40c2021468214345190c28e9901140806809ead00f013d5284a8134040b80254f492a023019a01e026a1404f02025023a6802a034)) (by decide +kernel))
    (certifiedScan gaps 20992 21504 (eval% prepare 512 41985 (repack 512 41985 0x29402e02a8c960a6b48e01101050a443008604f496a0e1015ca6d15121534d6ac40cf0000000093098a54aaa00b4125c2d3c2c46d006a048bb53a2cec64480620412702c7480620403b02040018201682b201f013c01701139974d4a03d017ca4c83a4085292cabec92e440380426a80a00912984645057920a6c01b010c642ae33646b8b0a81f80b480ae04e809404407024411b020d901daa4c805a0428a1c1)) (by decide +kernel))) (join
    (certifiedScan gaps 21504 22016 (eval% prepare 512 43009 (repack 512 43009 0x2d70ee321804f0214f31b365a0d4429db24802c02186e1dc2c8807e046810e05d165a2b081ec062ae32d8046039b4890a22412184014a25082fe058816a0978e6a8549500b00ae3c484000000000000022407302215acc6b0d0a04701ba0220100f408080098c200bc0fe1a01a01bb6c3618a458ae1218680800828cb05050ae888901501996a240bb02490d9023808e63252a59af403c024)) (by decide +kernel))
    (certifiedScan gaps 22016 22528 (eval% prepare 512 44033 (repack 512 44033 0x2545090b784806805a818c072ba00c8080ac042a2220188202780e501e010b8a74a914cd5886a22405306d8a896aa405a02016024a548ce9800000085192a4403d05642b19c28480a60405a0229c8e33052b9d120a3e3430a017010985a40300219581bd45b110b440330202f01164011869c80660ae80b008b05011c080640402c04189cd0a01701fa25f0612841580201f8102d8000000012ba8ac552f428203a)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 22528 23040 (eval% prepare 512 45057 (repack 512 45057 0x12201b81029412100f00850e641162b540a804840b302740a804d48d72a58e81b00404a0654057020590212124ba9435203672805a044b0fc0804c02a508a2a25096bc78486ca0218100e4080c005a808c0405402253b5526aaa15138d05300d10a24900580404b020328152958ae22c405d04c40b005c72838008e8924f448072062e94a0188214017020a016810a3408105a41cf0204b014bc80310201601045c0f51fb0049e40300201b81822)) (by decide +kernel))
    (certifiedScan gaps 23040 23552 (eval% prepare 512 46081 (repack 512 46081 0x1120a14134022db8101101550a04c0091e963a646fe02970809009a0000002945684855709b5442811a086992294880c6050dd2a144a574016815b2402b027402c0120c00000021a7015a016815478284540243a54c8500b00805e044b501e40c5b2946da0c54a988a0848948486247000000089da05281b444eaa1a159817234d356163513100000009502a00d52374d3264542a10200082ae058c512e5280840)) (by decide +kernel))) (join
    (certifiedScan gaps 23552 24064 (eval% prepare 512 47105 (repack 512 47105 0x80aa08b29344aa8714c64806e05c9900e4100f8040470206a83448db112238706a524cc562a86812c04680660608932d588819ec184035010c582816604ea49c046e9524408401209141529a1a0af41392250324171920218100c80cd92140760447c817e0688512d4096022884846cc502bc08e00b01252201581a16462b99eaaba64077020150262245919a65ab500b80cf2201e028c2430eea9)) (by decide +kernel))
    (certifiedScan gaps 24064 24576 (eval% prepare 512 48129 (repack 512 48129 0xa101180ba6af5080b20948a0d640520207282348402c0474301140402b0212a826201c012a35080ca044e50408119f2adc8982e40eb02784959a02e0193790b90e34085420400000000042438404162ca1a6402a02745620c24119023403406594861a01602cac4aa17c0460101001265201a810c472856207a8212a88851c8403404558a5bc658f52ba5ec500f00bd2bb808604352ad3214052061)) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 24576 25088 (eval% prepare 512 49153 (repack 512 49153 0x100fc0811404d09144240b26d413475a80ac084d4f14a644d4e806e0489b5444b650a0900100f80a509780856ba6a952a650852a440300162a00b40894ab94da0a0478183aa1291ad404f0202b019a4c48d0a55880b4073896201c0227752805c0404e0534c9e2a0678164a94806002cf21433d74e551100ec08096061050a01701bb65d8a3d9407f03250895203801010405814a8114044806204880ae0488278042910c0538252d)) (by decide +kernel))
    (certifiedScan gaps 25088 25600 (eval% prepare 512 50177 (repack 512 50177 0x1499201e014a023819c031822a8240c462f93254881d204048023402b03056bdb4025815a35d052ac43300624aa102d00a100ec1393218319741509a00a80808a08aba2c243005a080520410000000de42016020c0260102100d100f40d4000000405582375569506e80806a08034020158101380485b1005806080c204c81e6062c502400805a06685320718100e409a6ae489e1225abd014010066090d200c00805c0551f0c74cfe423a081014808076040320202e82145ac805e05800000021a026014a2)) (by decide +kernel))) (join
    (certifiedScan gaps 25600 26112 (eval% prepare 512 51201 (repack 512 51201 0x90ea613a489d2201b81e204482f6672994c5402b02037010b6c4c0b02881005539d209f0124674a90c89e8910516321407603354ad00b80bd72a439112c409f02c2c0c2451e22170dd54b88a13cf755d22044020a047030a04c011b94c8f8a07c8a321c30a9cf428082044c5122ab452a28f252a02301bce6d80a2092b5226589522b4885422)) (by decide +kernel))
    (certifiedScan gaps 26112 26624 (eval% prepare 512 52225 (repack 512 52225 0x43194c04301929488a1a4402b02f888da8083216a846a16ab88807e0488e222c2a534d8c911a18ea64b5c2a53418d3db464a81440469a0bd4040012223a02600b005a02268851be889212167812000000054851238d050228129d39403603a24320748192015820c25acd143430a3c01b009079d00ec081c002c1474486aa09d8111f0080840473101300a901740805c040eb0234d0501f008653d58827a040740415f814a5)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 26624 27136 (eval% prepare 512 53249 (repack 512 53249 0x214f3902144815e050a901740805e0509d00f00a922d43093dc4cb5a2d46ba33e741a148a90a252a11470095120740194540480238e806c0402d02642809406e854a080a54a550bdd276481020010612540890256c855aa8e8500d8121731403c04a43790228681c0050807e04045050449162158ad22140920325cb151609ea03701daf)) (by decide +kernel))
    (certifiedScan gaps 27136 27648 (eval% prepare 512 54273 (repack 512 54273 0x911100a80c67cb8b090c3c11d144508088086a501380ad42158809a0429a242803102f8480900528d0b24280800402d05486a115250810205d00560538dac016815a029012334c8a0a148ae1404701eb494851804281960403602755191a14a853c021812a4c02d02023010a28a80cc040440120a7b9b0d502a0081820402a02794a5b37470070044a12a019015a0340122396f96207b02f92392abb080a0040640247a80aa04f062202982426)) (by decide +kernel))) (join
    (certifiedScan gaps 27648 28160 (eval% prepare 512 55297 (repack 512 55297 0x23de017d680d604642a64204b015a24ea601300f90d6241a1468a1c184f53a0a4816c2802e04a60912a1402d03d406e047485801881137914d5a03b015ce4a8a239404504664806c0c8a901b80828e0404e02346a900b40e108840858cdb5154a1b8811229a80740403302354805c0402f0201501d205c02cc24eeae254e8e12018012d24c91022c08d2a642a1ba0240100dc0a100b408b1a01c81a2c40770202b0254033814bf)) (by decide +kernel))
    (certifiedScan gaps 28160 28672 (eval% prepare 512 56321 (repack 512 56321 0x40430202d02c31000000089220158232540540228294902d51401981015c08094040350424a9100dc091010010066052893a540530262c12db989037408592081010a02900b154e06400c516748ad00c0115019c0dc91c99012c0a13ae5a8e12024012a023012a01a01821689d01a01058b0802a02019824c28036032404902020816201d81013808d05400cd2202b8102b814900d00487c2806005909145488178082d603ff258424d24406402aaa810e04ab903a40a9321417702940340516a807c05283e60)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 28672 29184 (eval% prepare 512 57345 (repack 512 57345 0x26658142244120ed811a0d4023c61d2217c81000402c044570900c404828a9f1a02b011444894f0a944008c807404f057c3402c04184b61284052027428d52d7880ba092aa0a11581558412c0436a817c046874807cb1ca686809e0411202744890c2c100540802e016072c5428502280b91a0258102240851454185021445826371842414402d48a552594580300200b8080760709901040810805280c80a8b142e44919a0e3816236a0000001130)) (by decide +kernel))
    (certifiedScan gaps 29184 29696 (eval% prepare 512 58369 (repack 512 58369 0xe0a55c44b05239404a03f40690464480ce044814a0650612016010ca402f02095019b65d0562318020a842b900b008ebe0490a1be5a8500b414d1aa628632022016a01b0171212336421702a468678082b19c886894aa58869633c12c407800000000403d0254033030403d03691008e0449a14080460265100760403f0202d0194354808404280560407803558806005acd12240350445c912202e8234025010a542f6033804902a)) (by decide +kernel))) (join
    (certifiedScan gaps 29696 30208 (eval% prepare 512 59393 (repack 512 59393 0x109014c09532184c582394c91204602011c0d10bfc0a090a891a01f814c24a9d0d3403202d4e89328568a00ec1092ac402d04c5d00dc04a9101600808204d251201701b62495b040208100c010d3364ad16a427026226181a1205842403002180a1040258100cc14d34840360208f82260250222d489d1215f825ac43850144085f2015021a01a0100e8080be04076042928900c0095dd644850208109b250000000ed3202b8162b42ac02b)) (by decide +kernel))
    (certifiedScan gaps 30208 30720 (eval% prepare 512 60417 (repack 512 60417 0x40640268285017010523142b94e140a90202e022d4402a03d4f1d016008d00c0080580c69d1a2908504b40aa00dc1124a015812eb417e2a551c6143405006a8ca3620178163364c22204182b218079038402e02744826e06c8d02e008e3214aa1015412d1120068068a59c44a895b470805c048b922017011384329121688d00d81b1020008d00cc0b100d411900ec081660488d02fc0950148080860610902800b501d81861201e02ae840b102642bd6dd42a13c68ea923d4066032)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 30720 31232 (eval% prepare 512 61441 (repack 512 61441 0xc9231849900c00a54a02b03247450d023c15600b012d7627f2952117024284087021430101040990b4242a36f09028009542370ba0a4a6b63d2628064044fe01680d9cb84ad11da42809807292440407802962807804291ec02581014808ef0040ff02972aa9c860855207d8167862cb13976d505a00d59a4638501640c62206381c374c8507581094e036834a02e82033816532324120bb8114e0080ec0)) (by decide +kernel))
    (certifiedScan gaps 31232 31744 (eval% prepare 512 62465 (repack 512 62465 0x40f504264aa08000000db060b9404a02d4c582a4f57202c8142584ca0a0168163247850380131ea015032d6435901480bdd24c4d53ca848d14344a532744080494480d60a29b2a04781102ed4ac4e013a44315026809601441012e04a808204d364414bec04540a502c4280ec0448a52963815a140012268d59b20190100d40da32cf24814a823404030044869a225b4807808918906853c4449d2b4)) (by decide +kernel))) (join
    (certifiedScan gaps 31744 32256 (eval% prepare 512 63489 (repack 512 63489 0x3c4ead92e82e68a4428194044a94c79400000010be84fe42542816404e851201b815cb64a112578bdf305c0000001a4a96c923d4e5884c8138082809808c9a00b81006e0405e04018828a067810198082a008b06134768512148891438cd532142927201d8000000057436e02b5481340402a0274280900511100d0080660408902e8088045408904f46851b04a807206c8e22e5c80ca03c12540760335d456a69b3643c)) (by decide +kernel))
    (certifiedScan gaps 32256 32768 (eval% prepare 512 64513 (repack 512 64513 0x105fc0000000101741080000002b4d811234044044588074080b8032597524954e100bc0bd00b011e82156f3061b0852224180063411303746680237b1d128409702021011ae8a80a20812a02096021a8402d0328aba4a151150a840500629124904cd94c241aa4381d5340360444c806a0548068084870d06545f2b62e5934402c028449aac03c014a840eb02288963a47002c214a806a04d2100bc0de1c582819406d11a960501e00910a280c3029a0820e0)) (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block81920 : Covers gaps 81920 98304 :=
  (join (join (join (join (join
    (certifiedScan gaps 81920 82432 (eval% prepare 512 163841 (repack 512 163841 0x344f0dd21ef010a01801a250000000486c4a59c4406002040024a282b592a65110c242d513bacb90a025011a0188102a00a552d40320202c825ad4096020728152019021201581084c080e404050030413f04194820202c44018822ccb480b40403c04f428509e8185023409573584b63cc244cf40880466682500402f02c40ad025404b04ec03705086938a01a8152d510a3cbb0828c06281ac052807804a83080403b021b9011a262de3201e02014c080a004280540)) (by decide +kernel))
    (certifiedScan gaps 82432 82944 (eval% prepare 512 164865 (repack 512 164865 0x28a54134a630d5c04a0101241090a18001820b5813a0180223558892cd802a0306a917a01602c21407602e42c606141690224280580a354900320162a2c02d010abda000000002066810a072020b1406a02342892a248d6ba2803f02940690401580b1684ba080320457291ba184b50de80ee7b2aaab5c940770342c0a7ec0100cc0a10a4b0adbc64486a34509900bc08a36376890964100640455c000000201a811201602d25402c0239484000000475e9b545)) (by decide +kernel))) (join
    (certifiedScan gaps 82944 83456 (eval% prepare 512 165889 (repack 512 165889 0x531200e40d5014808a4a787357b166aa0a1018112070810a4008078050a54a48685ca28c953a39aa1ab49c85140338091700ce040410325a805c040cd02186b500b80481465904a805800000000ae08380cab2f572d0630125018c09900ac0a1359011700ac081140777b0c27412548809207ce6729688e5201e012a3803a047838534142f40120c91280b008b056a26311340340100b00fd353c0910b270811a04ab512030821215480540)) (by decide +kernel))
    (certifiedScan gaps 83456 83968 (eval% prepare 512 166913 (repack 512 166913 0x21160d014009a018c0e18a324c438b092ae4f80be0650972170aa1a01e8101cc12dd59429132a7e8a3d056c11a05081344402e061403d04241780415048e94b5420400142063019c74634042404b0344d0074082974a28e810604099026a90086072a10b6414d142d8902c0793d10800a11961502041298a28a787958502840b9f202282d2d40360428e955401b0100ac0855202503243466f028404d044c8851402b031bc470060044a96a11f0101f41190cc4c81100418204b60953a040017c4)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 83968 84480 (eval% prepare 512 167937 (repack 512 167937 0x4511011c0000000200d80ba0ca42a100e41622cc5080a20888900ec0841402c925468505841019a044591407b03480320224270049853db23948886046da49e057db42a132252e09002f04b7d2daa03f011214d639b9437a04044814a07082ca154829c044a12a83a024a44035033402a054ae99128402e0425a917a140e8020168115b4d1503fc0a1122d7052a027819c019820a7a48a2a01b8100f808d00d00990a3a69101a81126b1)) (by decide +kernel))
    (certifiedScan gaps 84480 84992 (eval% prepare 512 168961 (repack 512 168961 0x52e501041212c3828e0c01d011b480400201d01b4582910880092720498100a80c534147016c07ce10b8402d022805f0290000000b23a0a20124544c16a24282236c48d83c7e806804f00680a2808404a819c0448506ea291022c0ae4208f8182e46991215e805404f0944f6a8a0d880d70201d8102b808072085253ad402b0285699013c0a11ab42f9018c0854005e862a0170100c40ca00b41007c082855446e80f60492100b00a70a3449aa34470d00b0048e4033021ef015a252c10a01e02733)) (by decide +kernel))) (join
    (certifiedScan gaps 84992 85504 (eval% prepare 512 169985 (repack 512 169985 0x13d144a500d008922390b92ae3c9509309016808a3a0429a7a682dd4b0a48552ac02d020a78152f405c0417e8500c80be0a282846e0471d22b5886120158115948c128000000570d120c98112b9a889408cba5ad6c0ab4ae1f484d0965484805e0802e0264ee552020010a4870e24640360405f0122d405804e72c09109101481008806c9d92c404402015817c14d110a0b381011808c0000002b94990bc)) (by decide +kernel))
    (certifiedScan gaps 85504 86016 (eval% prepare 512 171009 (repack 512 171009 0x9a5a14f0d105006606885880458302c42b93c254a49002f02742db5437ab5f41403702840450466d4d95b402f0201501541c28d00cc08954173054a4a19e424789c00000042402c039509922141720235f00e204cbd06cc087380803302c40f702068822201b010c36ca342e430d00f01194238c806009091a2d4709019009e12036022a178999205f01ca01e82745413b0201a81ac015813a28a8054042912a03a028b48030029404702c)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 86016 86528 (eval% prepare 512 172033 (repack 512 172033 0x4a8e122db81554405f0201b0132037817d7243a8529a316061684074040908123eb4d4b0b3d00d00bdd120900d808092088e91c94b00980c8ca8a4488e6414036021402e04015010a68f410bc671901f01c900c00a50a856da01080b51c4807702019811d680a55235d85ea01d010a646970a34b6972018011234a86740448a9a448918b38485b00495932169097401701c338e8100086b5c20280222131814204081125405a02026823c34ce6436406b02e9e88b049105d01090434080960d15535585214a9)) (by decide +kernel))
    (certifiedScan gaps 86528 87040 (eval% prepare 512 173057 (repack 512 173057 0x4640e702027015a1805d0229731c61891d01800cdc2f4489ba02b015ba5d8500c409a00f00806c024aa017820a06c811160901ec05814f00a204f240257f5f3339c80cc050a0020230293982a51a01a01d727a8a9208f810cd8081680474103cc080d804280b0084860c272de64390b51b25c85a40471decb41dc0414a8080040e204028016c392806a05f69b2b802e0201a01e2a4086020b8810a864b89028568040df047a29d15052952207e8113958808a09081200414303876808802c5a8)) (by decide +kernel))) (join
    (certifiedScan gaps 87040 87552 (eval% prepare 512 174081 (repack 512 174081 0x3d240a6443e87ea14a01d01063408900c00b64a02e821a16949332467894e806e04d290c4411902039011ae4077023750da2d4031048457d7a15880a8055ae11e151a01781925449d4b27e994a1404e022760100b80ee1a2431652942120434d1501180819407900a808f6600bc0c1124c081ec04498b048a6a0208100dc0a2dc4ad110a4789e17d58cd06001006804770908b132034811544051025402a046d53490a83be0808302c5c48c52a100f00e10a72c6238cf104f4115028c1322a020012a3)) (by decide +kernel))
    (certifiedScan gaps 87552 88064 (eval% prepare 512 175105 (repack 512 175105 0x12235b1542c517104340ee04026035ad550574e405302177011247a80a00406102015810e640989152d1465c8500e809e12a54a51aa42809e04301b206282940402d046612de234e0153147a1350802a039572c90e8e13a42ed757802a025414804c948696444d28a063010b0570900e0100ce0403a02c4f19076c0805c0420000002bad403402022822c67a80e406c912be8ad5db6930a019808905c8119ae147090350145ca240450401681330402f000000002c245)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 88064 88576 (eval% prepare 512 176129 (repack 512 176129 0x2c55040a302017012f372873204c0000001011410935364482ac805e058808a04500be0910632e418e0201a8252144f5925454e85248a57204e8134748806c044d0f005602ad6a500a81008004ae96b0807802a68d9da240d902148a9ba01e0100bc1210b244806e05100b207ca9018c0837402c8222493148ba6318e806a08c8056057694c442d93a34299128630d2a7ac81400470e5cc9ade13e6f19025010094092815e04034047488d22145815224680f604d5203e)) (by decide +kernel))
    (certifiedScan gaps 88576 89088 (eval% prepare 512 177153 (repack 512 177153 0x124916a501940a61a02e023201501525c2c11419ca200d00806009b007804309c42628f8e04e910f7c10d0a021022474458640d304b5c80ec05d8d2a456aa3ac406b0305f398b24a8a925406902a45ed41e0d1c34d03dc052cd00dc0808c0b9190c755414c200000008c9088632140330201d0232580470209f82ba048010104095025009944a4080043402f02019013a6802b02aa339018008062050ad4a05c0222d429d02016013d240ac021)) (by decide +kernel))) (join
    (certifiedScan gaps 89088 89600 (eval% prepare 512 178177 (repack 512 178177 0x13c250a5bc774a16a140900214c860c055d902015819a542da1a18c80680445356d6601d80d5e203101c2ec4a12a08b02011809a2a5417a020a4811264d1600c016da2f5339122000000084280ba80fc047005406c82c407e8501640a17d764c983f45ba2201682b3a448072042aa1256580de042b904340680485a80cc046807804ced6a18480a40670b22a8a80fc084950ac4f0adb3c8805e06cbe220280101800d11a016821c94050021428056040c00161a64d404f0201f8108701772b96d00c20)) (by decide +kernel))
    (certifiedScan gaps 89600 90112 (eval% prepare 512 179201 (repack 512 179201 0x85124808e1265f1d42016824ac4288b4052590212c10000000495921901131ca241a25500fc0402b0254a807c0449ed20400104fc091ba5802a031509a1a6652900bc08d112194a344920b458be3644d007c082cb14757008404d15ca028815a19400000015a860964418abc9311e4ae488056047150a01e81b5174806604909745a880a6041580438448850899401803125ac825a0360101981411438a80a60591a5a28e805e0404a02796a500c808983940820235a8058048ea1c1c4f52203e8100ac08098099154aa5081540)) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 90112 90624 (eval% prepare 512 180225 (repack 512 180225 0x1b145b40680121d6a0570154340af0401901322f601017c1062e259511a26e823a0200112686c501d8100ba05d0600a810500cc0929a246a100c018d6201b810124121332404102a68ad2a0af8100ac0890c948858e040360206682a2052017d962809805080aa024a2e9e807c05f0176054e11104100b005b851bc4529092055a016011c94591892366645d16535510e0c24969013809500e408090090b501f80b53725eb52344c82380c4da25344853414a80bc0405402b84808609100620)) (by decide +kernel))
    (certifiedScan gaps 90624 91136 (eval% prepare 512 181249 (repack 512 181249 0x95c36121ae40330216d0113f0169014c12200b4089d49a2e1b961111659019c0808809cfa0a5708501a008d2b0472903300a1ca01e81016410931e1901500817c054aaea0404302019013a0ca815334500540408202786911d6433c0401c014e6c0810a040ac0259c80c407f008004cb5a618c994a4a6aa8a124236a495e3f4c825c06689323803a038528d134429e62a4f22821450d24e062577ec57c9404a022378122252a9dcc)) (by decide +kernel))) (join
    (certifiedScan gaps 91136 91648 (eval% prepare 512 182273 (repack 512 182273 0x55407b0264680c8086927a650858a644b501780fed35451d00a80808e078816208f1501c8080720405c0289b11692094407902aa65c9708000000808904184a52a845052a0bf01303409d020808e122803e0204d8148680fe1229319040c1220c03e811455080ae0402a0202a82d2148a62324186020158142340300402c8100d4119362403302059010c7809d5ab8309062c0806c054586488901580bdd592c125409e02681820201b81d121a7cec3193a20781621ae810ac488a3a2)) (by decide +kernel))
    (certifiedScan gaps 91648 92160 (eval% prepare 512 183297 (repack 512 183297 0x2ac028012be803c035240aa83133a03581c424b0e126a281500a4a53b974805e058d92c4418b021c8013a074827d354805e00000000ce966c281e207dc94b54f1501780809c06d007608c8e221431900b01a51a29e9200ac083b60428c74044a93255f005a040d60218e890134109cb8404d0228057021508b14d93393925972b411c02342a9a520000000b11a02202312092b2802f04470edb2842c101a81194e18e81be076b3680403302a)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 92160 92672 (eval% prepare 512 184321 (repack 512 184321 0x21a6b89a83790eb322402b0401a01bc48a9501dc0b10a26c4803901aa01e010720100ac051120c584855544e895c069014201781836d28126094aa131403304e46a96df433e02f403c04843b68c01503f20cb8100a81455c67048019011238280560449fe2041200247b19d4162c3aa02881ebf803c0256ad93a2806a02762805408881300b4c53c6406402142994b84ea97219680720531dea01b0100d4080e80589d225)) (by decide +kernel))
    (certifiedScan gaps 92672 93184 (eval% prepare 512 185345 (repack 512 185345 0x950ae4ce29465a82b0080ed045405f0201f0101c4095c2344400448280ac0403103442a19a54c4801c821364281f404f3901580a52201c819401c8194017810a01e800000001e063601d0154c402b023403302b7981bbb44914ba411f03c5685017013106cc0915c687250e6c0e10c39c80660404c0410000000a901a00b501141090b44c80ac0a91162140580225a910a955051298291aac7280c0092805404eeee35688db4940ce03758b8b068086040470229c808208ab5029805814280f00406602f9c82060402e02a)) (by decide +kernel))) (join
    (certifiedScan gaps 93184 93696 (eval% prepare 512 186369 (repack 512 186369 0x48806a0406004655008c048807e040510120e3201582922241a043811c24561fc642b13cf88806e040400402d02516195214880c2042ea4ad74ad420798122342b90c2411e0614f1911205ba01c025cc8054025448d02b00808c072b902080c932642ca4a02881147402a0201d8101140890a059036a0460101c4119822a4d501200a90a0540220d814a3a1770ad47832100ec0b30ab9699a47408c01e0a4c48c95031808192040b4022c89522742b90bd7882aa08480760)) (by decide +kernel))
    (certifiedScan gaps 93696 94208 (eval% prepare 512 187393 (repack 512 187393 0x14cc5282c4042e5b474504b1cea4312444b54481403d02024016a0678100c80eaea02a0105bc095340198101e40e10a0290100e41007c0536d56e609f24b4d0de25428e1688e990921500b408891480540442202181a203a8294b5caf02b8480a80928056058c9325403102240b004540d704e5d2101500dd017c18601280f962027011402a8121e158aa4680de0403a046466004167115960d02b809a0c0150100b4048490d57d88281660cb6c91d11ea03c8153d472002041818a95cfe120170112b4080f804c80c60)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 94208 94720 (eval% prepare 512 188417 (repack 512 188417 0x80e60403e02242ba3255080de0451a9b25280e205ea96ac40a5032804f02d510a3c262911a4878d1a0420144624420320200c008d1226d05421908543386e1020c0bd0aa991b32557129aa48a900b808a0a1038101f410068065077e2629e2209501c2744992a029010104122935405e047404c03242823a04c80580d68e33c4099041710106040ef024c32200c4139720438101e8081a80c034020d181128241435aa3d4b6480ac0471d3401e815e2448901c80920a541a6022483d058402c043)) (by decide +kernel))
    (certifiedScan gaps 94720 95232 (eval% prepare 512 189441 (repack 512 189441 0x100cc0da0a0518142b44f10a8405903280570426b0062059216a7468526641b7026912622031814558000000019c18a012ca4a813808f210da428f2201f822a9509900bc080d00803802017015a0698100c410064040380201e020a021010a65a805404f151657a8e5b46280c80424a016310a147007a040380784ac2631403a02144a2cca804d0201a8232141fe0201a014b87f39011c0a92a02d8100e8186221829963984ea4204e010a74d113c24d040000002c505d04c)) (by decide +kernel))) (join
    (certifiedScan gaps 95232 95744 (eval% prepare 512 190465 (repack 512 190465 0xd27a024818ac468068087011c0244c2431162283e50122d2a48c81800a8e514300992a34b5c049490d1ad0000000792688d4ab99005e04aafb4054be1202202341402b02f8e80800a880e40429a2d2429e00d00490403c047c2805604699011c0b11b558807a086000000200e808a0b041270202d015a28f0084062d100b0171c39410904019021a06a0100ac1054ac63312a784806805a930a08e82a254048036bc80ba054ca4ad430d00ec09d14958952201882240260101dc0805404695120158124e42ec04154a17c66d05120238100f8081580)) (by decide +kernel))
    (certifiedScan gaps 95744 96256 (eval% prepare 512 191489 (repack 512 191489 0x100d00abea288a100b008952a803d02d5e8546844a362a4680aa08885ca24cdd3215696eb85edac416288f80cee5043808b143491c000000242c428403502e469501181212af84a57c6428b3408e80be0449e02a4030043c8a1fba4032021889adc48047021473a01c4108b0889188011d6a01f032af403b0254a9d0aa4e808c05e8512c4ea123e80feaaa56847c085006607480560513952141520324f192a093010114081f80)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 96256 96768 (eval% prepare 512 192513 (repack 512 192513 0x40a80200cc100680448214056895b640410215491ca015010224082700a2a090480980428900a8095b4c802c02940450202c024ad402d03e570d6c01a011f4017100b8080a2070f5236470606e8105024c08098074c5e279b412ad468128048851404581020808400000022051a3802d0228043035808c02540d103e71153c27d1201ec180f60850d05801450aaab00800442a0268201c014e221868f0c06c12150a92da4109848469103240b800000067403f03b)) (by decide +kernel))
    (certifiedScan gaps 96768 97280 (eval% prepare 512 193537 (repack 512 193537 0x1019410054024c000000042805a041640120901bc11c90af544254786804203164806005080560c5096a01700918990a44082040210100d40b900ec0a1529ae80840448e12d40460232422e6c3254d2616544863ba81bb021589e01080e900f00860b447252b9404e0224705f317d71223c48501080ba014c0805c088c500bc04834e8546156bd12f80951402181026818b0a06601c2640fb043548583378a67d344ae3aa72aa0c2c94992a804302543ee033)) (by decide +kernel))) (join
    (certifiedScan gaps 97280 97792 (eval% prepare 512 194561 (repack 512 194561 0xd5622114a444ee147a880820aaea0962101240e514252f101541096cf44a101bc081540470acd5242328b0614d91492a045815201b00b02aaae1403f0217880f4090aa6414369c2640fb02b4038021510e016c141e205f810a01e01220c18101b41317b5404a02026811216565011809d6a44680580803a028cb490a018020a0158124442c400000025488a3214035042403c02158480258101e409a3286e9a1a44280aa0428090045011e0517132c628d00fc0ba60000000)) (by decide +kernel))
    (certifiedScan gaps 97792 98304 (eval% prepare 512 195585 (repack 512 195585 0x6a81dc0000000080980243a05d816a28d0101501009204935aa54ca545a410a7a02401ba14505107c0806406e995123d3b540550401b0100b4111aa01c0101440da0b5a495277808e226a300600532e3c44280a2042b922d40810401b010144058a4a8d1202f81436599192e96805c0402a05640300214d0e4a5609d42944807208d014404a894d550ea925000000080600c6806c0970056088805a04c8218046b1058408900d810902cc08d00ac0d25ad42b2122888f3ab5d0920fc0d32a942500354482180)) (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block147456 : Covers gaps 147456 163840 :=
  (join (join (join (join (join
    (certifiedScan gaps 147456 147968 (eval% prepare 512 294913 (repack 512 294913 0x20178100c411500ac08d021c0911a0178101b00c500d80809a0671902181012802c46543851c22c6c487112b3528952880400215c80b802c01500b98a16295920403c0416ade63182c1b5147392a466e9e294145020158200bc120902957a01c0132340ba04247640554ae29203d8213990807809aed0238085fba5105c0000000db6d01a015903bc0a1bc74d0d01d813d00ac080540240af48d501940805a097116ac67511544900560468136040620234280ae0829da809c80ce0470db601601029c0add4093013a02d01d2754805a070a54402701173)) (by decide +kernel))
    (certifiedScan gaps 147968 148480 (eval% prepare 512 295937 (repack 512 295937 0xb4806e04680920808902e509dd9212fa01e0314492b23a9788df2546a5100cf152a28780a604039026508e00d40a900e80805e0468964382c515342912be7e95651589503a00f1011c0930a10e81019009e9b1402a01255da65ea10390100b2041d80284a9a065808624f9cad523a2891c240830121155d4400000019b68ce11a2510513c57291201e012a01c02826403504c403403389805a08a844606d008a0908501080806804678240330284eaa00dc0813e0407602b8046032928500e409600b40890a0190112a9d990a04682136)) (by decide +kernel))) (join
    (certifiedScan gaps 148480 148992 (eval% prepare 512 296961 (repack 512 296961 0x4a41a30217c823120064087805a0c02c035598d00ac104300402e026453d6ab868c30087006c041c70202601945c6808a0548501a015d1214c48a4280c408d0562d407e067708072054826e0488d1a0278000000032a4e1744ac82360404a0278c9924942f1b402a027b650852202401229802d0202e82a2140380475519ea14ca103341112b5b109030411113842f100b409a4a0218112b9a895cf4d0066082b5d41c880bc0740a019820bc670d1534d1900ec0c1f268480b604d0054044e25a6)) (by decide +kernel))
    (certifiedScan gaps 148992 149504 (eval% prepare 512 297985 (repack 512 297985 0x4b5d098abc70100c409b1a06981da5404402546f69246a816a04d0500f0080b0040330466aee54016813455d0d0c016013216c81540402d020ea822213c740168101300812c049bf020ab011a1428348046be144407c0416b852a046022254150020158103f8080e208036022c2a62a377393c045815a546894ca4a8720086a18c7430058042e10a940a50b4c2ae0a1407d0455d052264b01520f182ba01a014120d0c474a93a01701013c0ca00f40bd0c7402b0286502360)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 149504 150016 (eval% prepare 512 299009 (repack 512 299009 0x4526423528db204b010209b310a1773505681a5bc8848056040c900000000817702646c13438ae500a80a909e0125091c0b19c6405403fc506727aca92b58c8900d80be5b295a5322ecf12a7850d742404f02087000000005044827407e8612840cd04148865a378a55377c9a0ad978d6202b8102f808500c40910a2844837aa1fa14a85a009ce1ba032012201f81020809e12144b51c3448501680bd1203d8107980ad01ec0f12a018016bd433dbc020012b3448062078810e0498500b40c90a022813201d8100c80ad52a0a0124080a80)) (by decide +kernel))
    (certifiedScan gaps 150016 150528 (eval% prepare 512 300033 (repack 512 300033 0x21869a0a1688072086c55a8403b027848a7e0618509f40910a74a83de0435006e402b02d7d2922324a2072820a39d1900cc080d005886560551600d817501840859438a9542b405c024637d300000004b7500d00806600000000bd1a16f092aa4a80a6050aa2a091817c45a8060040330202682b269ca10130104b0ec564019000000002380350215761e364500d010500bc0a13ba8ce15ec44c30274a80c60448d363802b0201b01b728281160468b11206126449100b41051290000000d24a14102021829566c)) (by decide +kernel))) (join
    (certifiedScan gaps 150528 151040 (eval% prepare 512 301057 (repack 512 301057 0x46dd2c1bb292000000043b57a016022c662919c848a22228309329850078041920207c81018016101440c6010810072080570205a8100ec08d1415892c224ea5016809da201a81027008901d8139628469532246d5019811d2122d033c080a404e8a8201f8251219ee14f7103d4cdda259f0096042c2a3681ee02d402c02e4a806c0803803955798ae402d024402b0265a9a1c10000001913458c806e0451e49211148529100ac081140405102680410547a0000002120220182c409c0202582f2240840415c80620)) (by decide +kernel))
    (certifiedScan gaps 151040 151552 (eval% prepare 512 302081 (repack 512 302081 0x123390914a18e00b0685a2144782449100ec0ad12944ad0acc29501e011501480919a1c6031467b1a2160e7208d819a340340277c80580689a0a022823201b8100f80ae621860242037813a1da80ea089659234143022449513181021a05d1d22146a90aa8295bcc544835a80ba0414004029824161d2b7950653b52adeac5eca73a808502016812a25f0262592851208e8200f80863a01d8101681006a0241268f8147980a8d62907808037020398104941196ba88a3400000004709425)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 151552 152064 (eval% prepare 512 303105 (repack 512 303105 0x16202e817c38035024406902016009050d74a728504041280284e8d0a68a85e3240980234039012126c484805c0a4fa3a44ef5825404202364e893c8eb256f1101000921465901ab758817e09c78c4506010c09e0100081a80832101f81e51800000060869b62c1285506331404a0228ba14b4730e252430956018021a5402d04240760401b021a3b2b5e237281011014792540aa02394b925146827c04280de04060020308102ec09101241008c042896a144f932494d513a4280640242bb42ba2a04502a5d57006c06a8ec80869d04381191239e010d68052039709dd49)) (by decide +kernel))
    (certifiedScan gaps 152064 152576 (eval% prepare 512 304129 (repack 512 304129 0x80da0b8b515d45df020300200ac0fcf114d2338caa1a64081020198142b803c0204a020a34045048528170080690357848940640418cc5c202680b0880f004b95db14509011c0a652d40bd02e52ad0a05201247406e020168100d0080c0042a1089009100dc0a223e94811e0803a02ba481c208880a607d664a1608560082a5423b71e712052b39100920402e02e24941c8953ae9680de05f005c04b15011009da28889d013008901cc0805405a7854ca95215f823ae4485ee1000000081a806e8136060be1b0803c039)) (by decide +kernel))) (join
    (certifiedScan gaps 152576 153088 (eval% prepare 512 305153 (repack 512 305153 0x403504a40520201c8213d488901a412afa148813608c8a229402e026802c02280860396080620528054082813e0407602ba6a582344a55274eb91b34722135dabd079019aea574d402d81825405d02a8281a608c8531e1f723433e020c05824b292c344d2436805302057809003f02bae892ad4aaa2a440a20239ea93bd5ce14384b0060064a5637908907b0081d406a00000011202c02ca027013c394808e075454a388b900c009122f5d05071c080ac056cd00ec080b60408002452a15aa)) (by decide +kernel))
    (certifiedScan gaps 153088 153600 (eval% prepare 512 306177 (repack 512 306177 0x6c81b6068895a04802135402e026458adc270806a0803402558d1ce1548d3215cd500a81955d6d882ce05c918277489a3778e9d205181e20288192a48857a9749dd2027017277a92dc0671b2000000072808c0550e8de8e852d247252203b81c0000000829922644e112768fd2a282a51b182ad01580806a0943403a4d11820a7830aa648d012009d07ec0b22a05a813a08600b055b0114095014810f12032022e9876100dc0b201001005408280e6040fd01211ea7)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 153600 154112 (eval% prepare 512 307201 (repack 512 307201 0x10a252853704080ea044583447b02740510268b0a00a80b50c88048542822004448146889048524444db1594a8d1298c8f22d40640401b02521403202641f503e3c1284035026404802f82b942f809e02164806e040ee033803d05990ea6b3870501b00b11a15499023c0828c08ec40000004344854a1754d01f80c579e21f514043023888100082850bc7f090a3448d01ac08900e4129124404a02d57163121101a00ed142ac9534142ee027f2826227d7502f414dd2035811a24046021b38100f412200cc0ee28000000)) (by decide +kernel))
    (certifiedScan gaps 154112 154624 (eval% prepare 512 308225 (repack 512 308225 0x2fb6890c01d81a1e056d68a805c045390222c544528e3255c011346e85022c0b13a06802da02501025c0808205c80c60a485240570135940d60276289da0340139980adf2016833395b006a04eba0110080a6091c25a282916e0406e06944a924542aa4419589053c08064041340534a80f8088e502080be7494a992a28b0064056809e05080ba089a20a14acd00ac0d21b28a9a8a1402d044868b1201b829201a0212033817a989005e0732100b0099017c0000000205a009952856a500f808e00c4115124508b131)) (by decide +kernel))) (join
    (certifiedScan gaps 154624 155136 (eval% prepare 512 309249 (repack 512 309249 0xac91881c00aac1c43428601041094b4404d03a8c961238300fe08500d4042b91a398ba112610a6594904e0111aa01b0100e00d50ed8080ca08481500d485626528070050891b4403f02c46f32a56c994b841d7024000000125040c08a01380484404c04d42805404509140bb810168119048010622140ac04156959a0198100dc080ba04b726b740a70387299011c080940403d02678be1a2403302b4f0112148831e04e950280080660b4d603680bea30402d0269a808e05848586be00b40864bc402f03441d5044748206088894a6)) (by decide +kernel))
    (certifiedScan gaps 155136 155648 (eval% prepare 512 310273 (repack 512 310273 0x1996a1010101a410934168814008b3296c428056064cd22150811804d009e042fb03c549aca9572134642c0f08894a38e85b2a9080a808b11220450222a806203f4d19cc244000000102f80808a0851500ec0c11d04900e605a80a4056b60bd451600b019501ec0fd0ae42ad72c7cc55a3a4807004c990b49d0d148490a5a0240101700a50100119aa34281f80403702017013ce44805e0588e445404f04045029ba40820234280880a8840c07711124d581fc01e025a6)) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 155648 156160 (eval% prepare 512 311297 (repack 512 311297 0x245e806804a81bc066da1a04d8105880805804482360402a039648522f84aa1a78cd212a807f03d5a8054074811a0b88058083320c6488923d468d800405d03060d874a8925d84b94b84e78018826b8c4808e0403102a5cb500d80ad4a08602011008156040440204d0362098037ad404202764c1012410d6a016821325c8500a808a3b267992b05e9902f4149ea09c01175c11e0bb972501880cd2ab848600f80e512016810a02e01342403302e58856215480840403d0464680bc09a9103340dd141)) (by decide +kernel))
    (certifiedScan gaps 156160 156672 (eval% prepare 512 312321 (repack 512 312321 0x403b02744ad00bc0d91a8438201221014c0806808a836e0668a1aa528e1b240a304c6d162120d011c0e1048408d941d8a51a3438602158a542114011345ab9fa2550e22023021264c8900bc09d8a2403b022f88102b0058023812a44049029c2f5a460000000d20a021818524a80b4051890202a0100a808d2aa9b298a5403d04842806405080f2086808808f0612488b53dc00e1aa14d8945a6ca13ad42aa2c02102169445826491053c080cc07300ce0468a01a409aea01b8122a80a3021992d32c)) (by decide +kernel))) (join
    (certifiedScan gaps 156672 157184 (eval% prepare 512 313345 (repack 512 313345 0x4895056810953b4a8e620188200b00a57a01a010a0998101040f501b010daa2803204026000000002464584402b0245ef9c2b40840274e0b046405f0202c031224aa55b4592506280a952015820a027032b341500123a021c08f525402e0201c82221406806282932c0568a4a019811268858b8280540888168049007e044805606e000000272074019d36484ec0468a2c4406b016054c027823497d160af948a220230202b808e02580483468562046812a64d19b514880d6050992a01c011a66a991a152aa3cdc495658648d03e00a5c2b)) (by decide +kernel))
    (certifiedScan gaps 157184 157696 (eval% prepare 512 314369 (repack 512 314369 0xf500b00a10a03682012018a0b64ee13254985329406604e62818c0803402d4c85692151c442600238c59a56e1422cc82e2029010b6488500d4119011c0805c052be00bc100cc0404a029557169e7116e47007204034025402e039b680d8083420a946a1c201a813415085a2080022d442935404281060403603b4030020368100b40b922017010164109019c0de02100994ac67190be688d54156961201d811249280ae058785435c02c64c9aa14a910a86eaa8244055021404105a44f1077c0813c0403d0201a013a14037022)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 157696 158208 (eval% prepare 512 315393 (repack 512 315393 0x1590a56885420340264240330401e021c9b13d52024810a016825f5244b78c48240bf02e82818e0405e020688322e51b98215486225453d01280a9092451a0270232282f56202001162ce95c268e86340406606486808008ab11ffc0911a200000011e4244281c209080540a7316a65486ec04eb102a802b0285d510a168959458c8056088805c0803004f470611e3d017c08d2c01f818a144724428954152827804a819a09e815804d6601500806a09c80700828282091a000000024403d0225d011c8)) (by decide +kernel))
    (certifiedScan gaps 158208 158720 (eval% prepare 512 316417 (repack 512 316417 0x11a09f8114b7d0e4a02082a2242bd0b65d65050c0ad039c0aa5925c9028e826406402176ba1a152805c040440445b09e4f9f2232856b972c50ca0a01500912cd5a01b81c12052a64087020a3024224a844808eb1020c08d017009906080582868824a80b4086ab151802f03d402a03f658d2246a9a6c48495412064254480c204ac2648402b03ecd1d2c44a807008f2582998f900a80f13d262b91276480ba042a900d014d1214b1600d80f51a2bfa9028c080540)) (by decide +kernel))) (join
    (certifiedScan gaps 158720 159232 (eval% prepare 512 317441 (repack 512 317441 0x2243245c652000000102b415192166b522388889049501d8100d2096a56402b03625889500b808562aa08060054a30a0628200d008ed218c99921419a0485401200990ac403d040190101600a136fc0a21c4c7092a1404601265aba490d0c2404f07944ad000000009f290a86a891a3802e04242a93b250915246b0a9b184859401d8090f19a2384d902281b1013c0891a01b81216062254c91340358142ba18901a410905801013c058a17a022026a78e8a2ca409302256890c440806e078805e04c94042)) (by decide +kernel))
    (certifiedScan gaps 159232 159744 (eval% prepare 512 318465 (repack 512 318465 0x80dc0404502292825009481460889a642404f02444b93d148857cb41100239a857e04785fa544c93ac40370246f09048009514541570234b05015008500c80a943d402a046550db62403d03249054564180044a3090a46700540451122bc4811a0449d0e16f0f32023819ad452d220dd8103281197203d0263282e51a5450d010014542640390224c806e041760165132015811d14cbd012c0a23c01d81423406405d48848a0404602853c9040160113ac481cc04f089091e00f80870ab8d2d5a4677d12641a302017011a15c019272c1202b81016808d1402201ea4420502019831d9)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 159744 160256 (eval% prepare 512 319489 (repack 512 319489 0xa8f00000009100e0104936a64ca404202242f901c40815808c80640428901d41594a03e81420178100b80ed3123a430405304c9c85700808105446a5137404002472a101c00d100bc09d16a4525fc7405802948a900a80e511280897c744950778080ca0548d4a015023217d113a1407c0515b416aa8280aa0405905a8e95014c083f2040430284039047448074056889005802640b8045d108f110d1a7588502a808058040460515a99d39489dbc79680600402a04f550d54a428922f44c93bb404404017009109400000012050434083e80)) (by decide +kernel))
    (certifiedScan gaps 160256 160768 (eval% prepare 512 320513 (repack 512 320513 0x108100a100c40910b844c101341009405b005605a915a1802d022a7414bb85a113672806a0aabd635509d7356085f26f18100f009163788807805085024408056040300434d05f4380570314886ec1403b0201c821472c23bc8e5146405702954000000101741090c022813202081c2398c21c5407405184806e054a16b69a89012c1710ae4448760c13275703dc040300202d8101140b6e2144dd00b8080c80803c020278152557115494aae521404005b42905a0ae9b345803004440480217f80000000208e810a3)) (by decide +kernel))) (join
    (certifiedScan gaps 160768 161280 (eval% prepare 512 321537 (repack 512 321537 0x109f0100560488500d810901080e53422400dc085a20c282622449dab874ea1201781021808062080350368c95015414900b008d059c0896a0240162017016a64ea5720180201a81650108083ea04acd6449485e5d4544900350294075020298172c8485128402f020df019a01501ca0288222028011c256917215111ac3402c02276fa6da407e042402f0205900918b92da570a42140f9040220100b01362a04f812484a817808ab10e0c100b4080390361533a8a815c05cb8b1480760a30a3401781017c0d102f4083b80)) (by decide +kernel))
    (certifiedScan gaps 161280 161792 (eval% prepare 512 322561 (repack 512 322561 0x434554b0481e604c4828480e80a08500b0101ba058c5076410a7a018014295a805605515011c08058040ad0285f110ae468082064f25a3407f02029030a186817c0c3221aa8a927a018015c074010a0688100e00950a59c8501641195c28700ce042915d242e502c81851aa933914558dd1202c010384095dc50000000d53a540f804143012604043024b5ca33948807a06d3500bc09e1201b813a0198101080811804087050c98dcaf44966a9811503d405e0324048029588d6a4403d021)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 161792 162304 (eval% prepare 512 323585 (repack 512 323585 0x468a0a748b103641007008e9e7202581c44528098052b168941008c045257286f1521605a20a201423404602154db00c00808204033029ae806804680a00828501580ee4605102527404002482ae3121dbc01801f24a3318394082022c557220248223248a51d89e861ae64b243a43805e0a88500ac080c40403e000000005e8d359245a55880c0092b654442809606500640bab101140897401d014c02481ab78efa4a566910a153021202801620498120000000c9007a07501080413602b8e8594d732154015034c34c807e05d9e023)) (by decide +kernel))
    (certifiedScan gaps 162304 162816 (eval% prepare 512 324609 (repack 512 324609 0x98ec00000000a513e802f02148db30000000804c02686b94b580490401a813c2403b02020810a68ab1345c0b100b0095a5794811e0ca8501d010562e8685db144812a084890e15f6a014c09500b40810805ec1015c0b15a1ce0100b40b91ad878da401f00b003902c44bb0800000068984a04064026408b030403502189194201e81aa017025401a8112015811a8408554cb29a0c25680600241ad49210c7004835086500402a0384a806a0450a521415c041848902fc0c900fc081ea0448a53252a13c6495d8c4d88a5b5)) (by decide +kernel))) (join
    (certifiedScan gaps 162816 163328 (eval% prepare 512 325633 (repack 512 325633 0x354694f80415902742b569a80de2c65a9dba049811120d024c0922201a012ac990078050dd042008a00a808080040370614d0500c808112094d11a24f2912848cd2d3429501c00c6626774644242760201601845628e1a0160150c8d12ea16a0240101a80000000100bc11500b408544486d5ba53c1a140a604b4284380b0e5280000009f2914476b914015811c55282b406eca029c199012c091dc84ca502401053bc540c744ee01d0085de0)) (by decide +kernel))
    (certifiedScan gaps 163328 163840 (eval% prepare 512 326657 (repack 512 326657 0x94000000291682c209e0142150e9016009501680fd0ac87260c24037020150103a41016004d210a01a0225e6aa98a0370202e8092e6b404302a8e82b0097327464142016053a14481e60571e2a039010e548c40201a0200fc10a7228a916a2475101ac0ae312113401981010008214056851201c81029c0b105b410954182c51402702ca027813c442f500b011500cc1417a84a807404e8532546992ab42bdd67404e02048020c01c014a32c42d517194d4a78a404a02254e3422a3830a646822604f00a205a805c092806e044486b0860a023814201e818be)) (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block212992 : Covers gaps 212992 229376 :=
  (join (join (join (join (join
    (certifiedScan gaps 212992 213504 (eval% prepare 512 425985 (repack 512 425985 0x3c403902e529115a96f14aaaa95d4f4b257f9c081da062838008e9a122bb00680848a00b80b901980c16a015010bb848514029839a01581c204c828a852930c540970204b02a4799494a0478100a80ad12070020a1490a019410d120310100b811d01101056aa46a5a2f8b692238e997384ae1320180200dc0d501581090c8802c03940350201801c244a829c07e8060047271a01b8100c812222580420354500e605281040408902aa0783403b03084809e0431e02b9e818804525228816202280530120a9201a01e43a3113a8)) (by decide +kernel))
    (certifiedScan gaps 213504 214016 (eval% prepare 512 427009 (repack 512 427009 0x402f024d88192442a50aa3cf37a12502c80808206d066453c00b00b58212c010ac242a09a8232658805a08889921910d0b6c0b1162b28086045059284a807c054b2ca9789d94f84b502780827a0989900b0100540848500f412100a80899a14d005a0802a02462999a030028c94a8262089261203682020819200b40e9f41243201701bca458a92a48805605480a208681d0083096a01581b524083023405007a50810e088956a44a8f140178172017020120105e4024010a0160201ac12100cc081a40cace1a0400222037819a02e026c152805a08e8098091393cb8cb541606543)) (by decide +kernel))) (join
    (certifiedScan gaps 214016 214528 (eval% prepare 512 428033 (repack 512 428033 0x204a80f6da24d19020c0f90200080660508ba202781010412d526529d74660851228c877e0402a021751a14018812201d017a24e488435500ec08dea028013ba8f4d0b2488dda00000000855c8d1154395cb144c454d24c9f115201e011170100680402b0504c8d4436c8a564402f04940d1044a0b112a8ca7ca0e28273e8707934448106042aa24aef81a2053011c440340288895ca019011d0928a4a2)) (by decide +kernel))
    (certifiedScan gaps 214528 215040 (eval% prepare 512 429057 (repack 512 429057 0x8ae12a886bb3cc42fd1a45a81d8081d906740370237c011201b813c0438172344aaf6500ae0804702541720355f0058064a502980821a0b49a1a0768124a750d839d2805a0991d122402b02c4086032673103b0126939511d52341ca046589d013c08098083112a58c807009aad3203381437be8a02640c50108080c209c83f004097023a11df4a48ce123848060048895b570fd1201a014a4728900f4080880830502358950ba241464036062590f00a80960a950a91a1760200ec1610a19101da246e5c2a)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 215040 215552 (eval% prepare 512 430081 (repack 512 430081 0x4344a100c411d2201b81c27f88a324568070094a50118080ba0831a7a240cb02083010a14050020310112c406d02022014a28ac52279ce1041c1192c49ef944c41df020170101501120a87681d0099006005080e208499fc24b1815e8060092c5faf41930225685800403c0278b65044409a0201a822125da4b00000010652029811234c9e7254880ba08138026548a4a4ccb104c408d05940862004c806c0469a4c49e80580508d0100048a93dd038c0d500d0105f206b8104380cd0d101098a01c81ca684a5c234c9d0b3)) (by decide +kernel))
    (certifiedScan gaps 215552 216064 (eval% prepare 512 431105 (repack 512 431105 0xb9427407b02a5a9214384a502b40490402b02a407d02145789048066070808a041b804242ba4224b007a0404404d6258184b100d410a17b41267245b81512092402b01190009233f52da1a02481235405e02640ad0401a012a0dd812208a828c1429d2ac434a1a48481060406105382c54448685012410957a98957292c43f735102a0155041808e138468068083194bc4ee50a19aed4a844a562e40d9059403104e402e020178100f81092af54968a40000000885408d040150102e00b94447ab11ce)) (by decide +kernel))) (join
    (certifiedScan gaps 216064 216576 (eval% prepare 512 432129 (repack 512 432129 0x9201a40a50244089547908214066f91b9648500a808bb4140cb02053017201500904b200d008b1a0150142024826436509fc04000f18ca00bc08092068805c0490901fc121d051608980805604bea04a4044034495e5204f02226243354696045588066048ab12754ba32884da03540b90d042c11a036011e1409d040400200d408080045292a846815a08589ba8528d04001052424e805804045020488112ab09524a60c5016809513446854e062806808b15648402c0448495e234043047a3392b3a28d62a46ae4804280e406755c2f4030028)) (by decide +kernel))
    (certifiedScan gaps 216576 217088 (eval% prepare 512 433153 (repack 512 433153 0x201b011d77d9d3a01602129788c0000005790483405a02016821b29e993a23e02ca4407803252ce72377495412c0aa40aa03f52d5013808502f00894920abc017820a03d8100c81008c04885f40588202b009105d40eb74348997202881b28a2890b5402a02eab05ca01d01038c1330a5608d42d4e806008f350b45a80880803b0255719b6688d14b440b80416c808c04e80a00549201dc0956202e8102cc0c9862692112668ee1266186a328682380948502740a50100145059c0809c040d504655458a05f01eb842834804281860)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 217088 217600 (eval% prepare 512 434177 (repack 512 434177 0x1007e042ae015012d01280e933c4091017c0ad00c00ad6245d8000000027c0820202401aa7439402b90850aa7e4944c80680404b05c4c85e40180134541d40399ebe3203181090814956c4a14023609d151608b32059014a021011ca82808e0414e0204a82922403e022403b03b896600b8085726bc80c6050805a041940601e010cac18d4c5402b0406c012b0d08098086828404ea52208f823269c85122a484b60848500f00e86514d12148be35d418a0298031044c4855cc4a80580406a021411a0201c0101ec09100b41113120a1ad551e0203a821a0220200dc109012c08e522dea16ab)) (by decide +kernel))
    (certifiedScan gaps 217600 218112 (eval% prepare 512 435201 (repack 512 435201 0xb5096413d02001006605d723c34485c23c4d2b20158282038011a39c95b00704885d114a06b81011416d02b00a1a237325c25409a03f458a7c4ee9d234015901340d93122e1549ea900cc12d023c0b15a172823aa74a5011c0805a054d95c268992434ad100c4085010c09d3234e8a62090807002c0188085222470082041080308c8500b809d00d80ce33e8b359aab2d09030d226550e2335ac1ba04c0200ec09515d808d4a647009807a8890488ae058805a000000008943846a102b84b500e8141724)) (by decide +kernel))) (join
    (certifiedScan gaps 218112 218624 (eval% prepare 512 436225 (repack 512 436225 0xa5423802b041160102b80808208449040300234f19015c081f8080310216700aa045006004053020170134189cd621490a7a2428d9414b12013400000001ca015011a0300163844893a03d813a562aacd24c8a01041161252400b00d9010c085340630101140a92394042020ee02014c185064c159d4568de22274e52279082e008ca11a1b2028a47c80600828116084b12c9407701e0600f80a94265700900513903100892201f015aa40470201a8232282a52649289015c0ce7a05e02032c0a101c81099122d841)) (by decide +kernel))
    (certifiedScan gaps 218624 219136 (eval% prepare 512 437249 (repack 512 437249 0x9a0a01b011402781141242a0498200b40ba1a946912a1888a1a0180102440810c042f100b410935452805e0c2989050570000000428e1a018015402e82c202d8101041594c8c4e53203b81c446554908809e04b3003098f501140893209181452c9271c2244a031813a852d27c37abe130417902d406a023532d329402a04f48857238e80e0089258255cb14ca970eec2403d033a90f94019014a01703011c0c5026005828300b4092b1140c0806c094956504a82f8058f5d401e010178171015010d3ac5686380403302029014a151857c3)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 219136 219648 (eval% prepare 512 438273 (repack 512 438273 0xb900cc0b5722243a4589e5a6850622c568068046b212158ae52648bd3457331d59402b0308c957219495427848914142a2d685c8d010c080e0041370384a990248080ae06e86a80412704960a502a40809004cfd4282465b6721011010c906e513772b9e2023810a6934562c4e8aaa09981323955d147428a0c14aae212612a0200100a80f500c8082f2054805800000000e91aa9f458db44e500d813d00c012d00f4171724c49e9205c81f0040360284680d2045055a4404d052b2855a68b313ea80589)) (by decide +kernel))
    (certifiedScan gaps 219648 220160 (eval% prepare 512 439297 (repack 512 439297 0x90095025508a2cad11e00ac1950a746872c040380401b01011c080f404e899ca406603a66d50a01c033c01b80910bd4a145598465c805609dcd221e50272c8880d604d150a06d01ba015813247aa0b003e02540310203001c20170100d41006c0448a0a019811a0240168000000828525148493404f02c770aba8406c032435e03680853a8771d024012a32240970201a018a025032b358891345eb101cc0a9223a37aa3a4cc16b0572f0201b011ce413c020368200b81522b1)) (by decide +kernel))) (join
    (certifiedScan gaps 220160 220672 (eval% prepare 512 440321 (repack 512 440321 0x31a8809a0670058082e5121403d03e46f32aa8064020570102d4100a8086a2026c11df4d84b22402301032808e525404002021810b680dd2a1494890505d402781012808e0134080980247576085b36970060040570268ac12bc4065022402e04f6f59ca01d0093a806a04481d605680f809a8a01000d29401a819678d86526c7112c14041025406603724c26429dc204a8100b015d092054a645034212c7439a806c0404402b54d501680808a04b8de25484888f1100b41006805aee00f00890d446b674031816205181022015122578805a04516522403004140d003f)) (by decide +kernel))
    (certifiedScan gaps 220672 221184 (eval% prepare 512 441345 (repack 512 441345 0x2c5aa11c8e9008604280b206541c2641d30205b024204d011961152e402b0574305010c0b5b478c95227405402d788090041c302b44c51c2430d3123a8a02381bbaa9049028924019022a14f1507fc0910d14100d2040ac03b4073022402d0267aa21cb4684b0a857307f02020487834a83b2055469207f01d2380540354cc51a94c898f8451574762921a036013ae4a913d23ca32c02d02242f192395562207f81624b28100b0048382ab0202581c20ba020ca)) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 221184 221696 (eval% prepare 512 442369 (repack 512 442369 0x13a272809204d1700ac080720b68902dc0805404e8900d414100d011d829402c0425f01780802e02f84805c0403503b8c855c4a6e95d045110b780488418302c3c0a38485d204c81105c0ad3361daa01e8113e831542980500244a808208cd64218b8122052821a02e0104b00bd014c0d1f36828074044807204c805e07cda12f53174203c018a9406a0229135220218100f41355c35d007a04ce502c804801901b7a929e1d852a53de403402c658a4e76a8962168ee612113a017013229a82ae0485816685d308291131)) (by decide +kernel))
    (certifiedScan gaps 221696 222208 (eval% prepare 512 443393 (repack 512 443393 0x4189150a84040048803302017813ae86dd1244031042508d0cb56d12a4803202644b27403f023a6b48900ec08da921a4bd948aba2ca912a298c58474700a4046080201581354829511b808a2a462b11a95d05c1621016c12d14015814210000000806809402025409905ad0a91217f209003104942c090b0e3b26288140ed313a01f01692057961a00c412b52025811b2ac8096024420b002e24909b1401d811a94051012313215d2500a8085d51888a0a9402d0447d850c4bac51d9)) (by decide +kernel))) (join
    (certifiedScan gaps 222208 222720 (eval% prepare 512 444417 (repack 512 444417 0x101401222a01502011808a5271b810688080900828901241590920a00ac08565744d93c0160100c00a700ec0ae1d747890a44681400488090080d8020308135e40d702286952234ca23c54b3501740a5a4a5280d40569500dc0791403c04020811454aa900c40808604cc5c335d890a84680600929400000047553512979f53a01d8354d8d912a04b010e28295c2d404002f403a02350a600d012dea38680c00403303000000010936690a16e19684e80803504063014a028811c3402c0402381220238112b8880f6040b20202c81d2866818008b392a057011e844920c05d81e43407c024)) (by decide +kernel))
    (certifiedScan gaps 222720 223232 (eval% prepare 512 445441 (repack 512 445441 0xaaaa4402a021928096076862ca4400ac0c501480be14382e20a44f39120220101441b12a2e5027a01c015a742a172640b704483610a540300244d00d00548582971310a293096a03b0222aa68d1160aabe405f03f24221402e020f7812207a829644c64041848533e4e5814eb92375b3562f44c12b362807405680a80402e0203e8101b01294416aae12015013a124b4440370378706b2146a51436eb500e012d05dc0a231e1922f404d0201600914be01e804801701d4015833a3402e02b41dc0160dca7)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 223232 223744 (eval% prepare 512 446465 (repack 512 446465 0x8680a802cf123900e4082400412b028756891080fe0849601e009922500000010908e00aa5294f512ab6a482a8b59a01c019a745358a02a821a06a0262f2c00b808078098b62a015810114099237529a2ae4b199c646850a028012a01d016a6402e020178112d8081ba08cad4b0988900c01350a01c8200cc0a5a2030827aa42b1fc840380414b7901bc085100428e1337abe322358147546a50380080620405302baeab0c4407c025711912b6491da174a5a79468900d408066078dd14144806206a919404d0114d403702023015a03a02321404a02e)) (by decide +kernel))
    (certifiedScan gaps 223744 224256 (eval% prepare 512 447489 (repack 512 447489 0x418037020510132023811a020020210086725802d0224a95220508152396b2ca7888501700b100b40808e04480c60402a0407d009090d54d423702742200202781e2a803a03760fd024c080d2040370210d019a0778184a403404033815ae790102540c912ba68d0168080960407004da489f20178100b808e2401e81017017f3c05581012c0b11ca430915344c100e0092010c0dd2b6dc806004357027803a022404a03358d600b009a4a08881b41530909e155cb4484840868d8ac45125a0160142021810a02001cac4a806a0468902000ad0a01a814b6fc9900c8080ea04491078c080a40)) (by decide +kernel))) (join
    (certifiedScan gaps 224256 224768 (eval% prepare 512 448513 (repack 512 448513 0xc5da01e815a1548b35ca70a14068048c6c1149448db4b9129013c0805c03c0ab708e1214d093c244a50ad81008c042894c18c99010c089e515aa15e2869a0e700000009d94960f31201a01aa0150112017810f580ae7201e01ea1402e0434cb900a80fa01b41005604282840868078083130a9406102652877208c852a68ad53c01b015427298aa04b14b02807009759423403c0122100a80e90dbd1421e284955401e81da15658c403602094827201c017c252a19574038023402e0203b8110d80897a0a080780808a059)) (by decide +kernel))
    (certifiedScan gaps 224768 225280 (eval% prepare 512 449537 (repack 512 449537 0x4184a62607b25f464285156403402800000008058092e53c0260101200adaa758813a080560474059025403402d848096060852201b814619880f808341420168201040000000100d00a18ba4150068e8c5220dc8243540360161501740c93297889ba022821a1708100080570318cea529c50da20158108701006a040e703a4e80e404300d2045bdaae402c02154ba0a744e56349c80b006f0e2394700540548baa15082400403b02f7289aac45060c2)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 225280 225792 (eval% prepare 512 450561 (repack 512 450561 0x91040c1861201602935510d14b65b5eaaae8168040410160502e00854214421032802d02b42f30448e8524e8099b12290e15f0512544d5014010500a80c900f0135420b28191e1934482b11c01c013598ab500c80ce343410802016816b446ae225528108096ad5af220224241cf028891d924803002015010b574c97ae42e922c4056027528074044813a040500728301a409abe4a47a80d0044c26a15f595435c8074070b922b52ae22083809228d0a01c0100d00ab541405e04017020a54cca2aa)) (by decide +kernel))
    (certifiedScan gaps 225792 226304 (eval% prepare 512 451585 (repack 512 451585 0x222c42891c241900244280780a48ece058591688da20aa99824403e0120d89e067238cb5072809d01cc1b55b64d2500a808923840bb020540122e93454202581446890066084d5dca44632928502100e51c65a80680802d02642a15a3417f040160100f01353a019815cc4a9a120390101041113434d270a38280be05909163403504c45712b85512720258122fac89500d095c20340132350c6d5b8af15ae805a0455118f048a325684898a916333ce2018030a9803e0201781d2ac03d041402e027549d6338680b80)) (by decide +kernel))) (join
    (certifiedScan gaps 226304 226816 (eval% prepare 512 452609 (repack 512 452609 0x9662021821a0180130000000b9152ad4094063402b03f90c90a34c8500ec0814a0ab222da0000000a202c408068052953a282d10bd84806e0403602a406a0482462484861b35ef93e46b410a88d0d72370809e0470e02342806804448342806202ca2e888652022015a540620269080ae0403d04160d51fb808600d41211a0798212aa6909031100c01006604508906806a05c80a00810a04156fa00a80a55a6802a0225ea90a01b02010008a6a05b810c9810292041d80120d00c40806608689932403f021630103541005c0)) (by decide +kernel))
    (certifiedScan gaps 226816 227328 (eval% prepare 512 453633 (repack 512 453633 0x10ac5a894214a806404ff101e00a5ad04a849030a0a5408604680610264481320404703ca8805a0b4881c088855e0469c90882d0080e4061470172040700459d894b0c29e629451d017812973961195201701010c08a1401781329429d4c447d9022599100dc086080406f0202f01dc64b350b0246c286b500c8089144a4d622028028a0198182e4e8d423428900b40950c37cad01180e564024025a0280100c018082080eb020258103d40d501d0135120358100a80ad11609929d98143245253a97c805c04280780438d02c80ce4369481dc041bd04c)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 227328 227840 (eval% prepare 512 454657 (repack 512 454657 0x100d41b101700beda02c830a0858222020019b0502a04021012a6a4ea1a02501bcc44a8906e500e409a8a01c027d6404703886d94a3889a600404a060198121e21645608d4c4c0b9020650153042b15c845390aec0e13a5403804b88d5012010058046854a2404e02046821a036010a1bc951b56f75840220100cc0ad5c05080c60511900cc0890198095b20158172015813ca403d03540d002445210aec54e712050100115aad5eba00b80ad00d809d2a842915a65cab0a11f830a3805a02017815455a831c0)) (by decide +kernel))
    (certifiedScan gaps 227840 228352 (eval% prepare 512 455681 (repack 512 455681 0x122b44f100d8081fa09c807608e48352adbc6868100062adcc54abd014010e00f80a67a9588d196010633256d559211ac642ad07b40992b057691202e822a79c990a016027cc2c0ab8e8da202981012412100dc0f5221128234374e53c0208200e808d01000856b4870e0ae4d0900b808d9418c95c2f448d00b80811c0671d6a027010be80330401d010a15680f406a87da04af922c4c80e006d359206d014b666808604031051cca1148406f034)) (by decide +kernel))) (join
    (certifiedScan gaps 228352 228864 (eval% prepare 512 456705 (repack 512 456705 0x16910cb500d8082da0805d0257a00f02862c0415103b4d3dfa048027c2453a9a02201ba842f902cc0808407701d00548dca02a010110139011808daa24d054f548680434d006e02c0a1450054046960cc92837a040500438895167407b02055011a6529d54142e19d04b0500b41313000000043fe0274282812110130146649410e029671900d00a100e00a1011408e40086c9ea029010e84141120a78224345158454880ce041e1044468802a81c222f011000000088957402f013a0298107001094ac85c123370c59204c810a5668a0154080a0052a5c617c990aa0302626403602048811455501100)) (by decide +kernel))
    (certifiedScan gaps 228864 229376 (eval% prepare 512 457729 (repack 512 457729 0x410000000817c0468d0218e0107ac09100e414a1c02f8200c808500e815134553c5f3381170264a821c05ea901540811604cba00b00850360100c803c622402d0424057024405904e4305039c080a2084a601ec09100b8048588ae4a016810cb403c06b40720203c822454034043403b02b405406686b522030028c0150101500e5d44404b02020818a044020a8428a0a14e9509480892a015810148088e20a4c1212157a674f10b6748d8a01c820b586806002c7a4240b74cc91c6470db21cc950988131159402b0201e810ae)) (by decide +kernel)))))))
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block32768 : Covers gaps 32768 49152 :=
  (join (join (join (join (join
    (certifiedScan gaps 32768 33280 (eval% prepare 512 65537 (repack 512 65537 0x12a3c0a6022a6990a354864a1929163e4080600407602362991385eb95524ccd425406b02f4ae19a9c284e2041a00574280560868066084a90ae403202021817aa8c80de05435021198102080bd02041092163d0ab90835e040b404b72b1018008e0b059190ae50e50a840500403f010fbc080aa03c2201c02624406702754f502280897558062022550e241d981c2e4a8d62b63092564070041)) (by decide +kernel))
    (certifiedScan gaps 33280 33792 (eval% prepare 512 66561 (repack 512 66561 0x449d00b412d010412d1bf402f02344e57c5403b04382c10a276013921500c00990a44ccd346d08e12d48805a09c806e049459c15b09547c29622c5a806c0000000080e004f0a0a340bf024a4806804623026802a03cea8a0a02e81ac38391018c0a913ac7190170080d604031032b2c12a02282d355d210c36c89019808d0a01802abb80590202a0126549494c767090c01f021a1405d0246af152e5b005a0)) (by decide +kernel))) (join
    (certifiedScan gaps 33792 34304 (eval% prepare 512 67585 (repack 512 67585 0x205f8100f40891418935da66e8bf54403b020220200fc0c50d2408502b40807a04a8ab286c8506840b554286a2c2196d9641629b1458c8892e8ea406ea9520ff812234289036c13d422456501ec0a2d2e4300640b489121405d04a402c041985801601012c09900c0089140c0b1014010900c811142d01116aecc8502a80896be64805a0988a2a0158100c80ce01580b5f5d5881200)) (by decide +kernel))
    (certifiedScan gaps 34304 34816 (eval% prepare 512 68609 (repack 512 68609 0x101380481570902b010500ac0963244700e604895ba4ce00f0c80660471100ec086ea4ca84ea08032037433d0c8e9813be412b020488101901753800000041c20235ca14c64a808008086016056a08581bc019010c540ff0346680d8086be180000005d0493495012008d1aa88b101cc080c2080360229f110a02c812a65af113b848501101294475100720d90d0140125eb1593154344ad7269a80a208c819404f7a9a2525857d3600b808900bc0805408eba525406a0206482321)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 34816 35328 (eval% prepare 512 69633 (repack 512 69633 0x11d2201682120ce01028c0dd00e01212b040390254077020150110200be010c0c1e20488186262e9d58aa806a0804202a82851268083022428064040400225095525452601e00aa0c14a8a2c64039026588e3a2d8e57324eb50358080580e080f60429516500cd7455145242448500b40996b066805c04aa900c0125625888090024540178100dc0e102440810808a917206701343488056058805a080380208c01823448501380808604569018c092c4744867e0)) (by decide +kernel))
    (certifiedScan gaps 35328 35840 (eval% prepare 512 70657 (repack 512 70657 0x109140d500d80805a040ec04d4cc53214a8d1202d8200e410602d009500a816e32444ba0401a0102d011e729404004e50380228d816a946a90b03c0a668ae3201c0222341370205d02cc2ca996aca37103dc080bc04364044989e00f008500a811d4a4454702f00000011600a8093d4044ad9464280720448e16140a303cc0310201b8300cc0d5623448576a7280ac04280780c31d4ac6cdbd3547190a38848d)) (by decide +kernel))) (join
    (certifiedScan gaps 35840 36352 (eval% prepare 512 71681 (repack 512 71681 0x1ca34c808e068a600bc11900e80fd141409003046892a44e81320805902e884847478346d76c0150200a80a6daa2412d70ed0d24b61f2148c5016410e821246b74434342a155d92b54275a8d2a5788a5a253091cd4300b005c8ed2540ac0304558020598113980851474c8d01f8171c506c95012c0809a0b2bd6285c80d2086823408cd5324448168082913b258809806f0b14d5280a40)) (by decide +kernel))
    (certifiedScan gaps 36352 36864 (eval% prepare 512 72705 (repack 512 72705 0x404e027242a02b815a293057d2c0806c0403502248da244402c0345a913a948ae3aa5cba2214d010ae70c5f4860de12278805e0402a0202e8101700d22a6b4924a1588062048a51cc5d8f5a1402a0401d012a073015c445005e040a302c92a55a580530425c8900c8085421ac8101400e9329588edab4d2100f0125424709e00e80ba9216080a208285a4f4ab7ac0406804140430254500540411a02547310c584807e08499b4140d504f)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 36864 37376 (eval% prepare 512 73729 (repack 512 73729 0x31405a016250e240370240000000806c0403303252e932a429d6ed54b118ec0a1717008ed1e093dc45050178185340198142d240ba4880fa08c89020408118082807204505012c08344040380215c8922016022a46e9101241091201681075c0805c046a40a084e51c0950101b40c90b08080700430e00bc1806006ae11ce874d0134080da088c12224951131c0ad2be6480620b58d8a8d5498c25d429a01e010a19505a25708a3a28adea2cc4810a040c4022)) (by decide +kernel))
    (certifiedScan gaps 37376 37888 (eval% prepare 512 74753 (repack 512 74753 0x921202b8163f48f5623402b0201f011a024013202181c294ee900fc09a2a1ac80a6070809004f912a34ec500c0095e23244202c812a020013c376b5044414900f00809e040390403201aa4c90c9049362204013444043020188100ac13275c402c04194814e04680c409285440160114015811274a80be0404802265492af402b0239ea5bde451e32036822324280b405c582bb1964d80680202002b384035022891982244b16a4828522042827a1e801137403c057)) (by decide +kernel))) (join
    (certifiedScan gaps 37888 38400 (eval% prepare 512 75777 (repack 512 75777 0x46910194095029808e00a80c90a78cb9566c176312594baaa850468092f20451513b403002d8296321403c0402181da56458352808e093112922dcae46818e084805c04ee935d407e02024021214086058429d4209981143402f0340000001222a6406b0235300b2041fc03bb480540c4805806e952204c8174184c92476e9a00b808086060ed1205f81c335ce11c7403c0207d81220180124d6aa95a6405f0285500ea0431100ac09f5a55480d80)) (by decide +kernel))
    (certifiedScan gaps 38400 38912 (eval% prepare 512 76801 (repack 512 76801 0x279b016804d52525402e0202e8232280330201d8154c4689840868a00b4096643448132042bac205381464404c045910522d996d01cc083620409802561250de4281740604864f210d64a80680813b04a4039044d7051a6791d320178100b808d03f011cae0402b03f405a033b0c900a80e51594a80a40440104e402b0210582535000000107620318114a404b0201b01992115203381f43402c02586a10b684720217080720b4a90148115a4276806a0402b0215282857)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 38912 39424 (eval% prepare 512 77825 (repack 512 77825 0x11aa84c10dd4080780802b0203381e201681239412904f009e00bc099016c0925201d810208085232608172087113c4450d1a74ad901ac08e6a0300105a010d013809c920d94234b2652d45118a0170132017812a74d155c75e809e04042046402f02b6280ec0406d0202201ea0370102d408912f42890128080680511901280ad621448902aa8e1a2242b2ac2b88128048be231407002a72805a0803202252b17446b0d526d48500d80d945340e80597aa11e480890225803de2)) (by decide +kernel))
    (certifiedScan gaps 39424 39936 (eval% prepare 512 78849 (repack 512 78849 0x1fcc402c02246808e04066032bad22368b0064092480198100e80863a3b8faec247898ac802a02a4f190b28485018010994ac50d32540350564325aac40410224884de040560328047022469dbc01d81010c08e5225b313c20000000b11b04e85aa4c2ad1121d5a0238174d52863b272805802c5596f191a2870d2a1270214b68a57eaa3110cf7a81440471d116194cb4220033403703440a1042e0809c0)) (by decide +kernel))) (join
    (certifiedScan gaps 39936 40448 (eval% prepare 512 79873 (repack 512 79873 0x100ec0fa8a34a8563d402e0201e815418c80b404f798a2424102b62dd33d5cce0b5419502016013a043019312c122e98101b808d32019014a02a8212e83092a684860124048b7a808a084914a1408102019014a789025a3509512f83854c03d813201a8100e009500d410058044c900ac080b2044a500c4162423802d020290101680bd529404904546da2c02b815c445550158169f4191093365e85dca5a8900b410d92472d500d80a5d26b2a5331)) (by decide +kernel))
    (certifiedScan gaps 40448 40960 (eval% prepare 512 80897 (repack 512 80897 0x21514d0aa469100f010742178a212e4ac2344409902942aa2a0bb016a062021aa4289da144853bbc880600828491a9501000dd72016020a40000000954264880be0589d52a404304462e92202a021254068040258100dc092620820222c000000091726b8013294212042403806a428794044bf1a01b8102841912c443191002f03a4a896a36a910a1940000002653402c025802e03a4ca10cd84809604f113444291010019a0a5)) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 40960 41472 (eval% prepare 512 81921 (repack 512 81921 0x688d083004834a8110050f50118080580829d4a0490100e4119ca7403b0286ca80004df9aa16c807604685aa2824814e80780888a6c140530249480e0092805606080b20a4b9da82c2cc52da4214eb99aa8a893a844d629205012c09900b808d0cb41009c08891220a6829961da2d652e02000806604279042242224049025431e0c54036029403602f805d02658992a4672152b8c80d6050e914a40ca729511d0a140300284681400c68c9110d5b455056201d816206402a23406b026)) (by decide +kernel))
    (certifiedScan gaps 41472 41984 (eval% prepare 512 82945 (repack 512 82945 0xc5054a06b0222665296264f19e2036814b1242c0180114d403703b8492fb25a807407f195615e81f80412f04842aa0c66e870a74cb900bc091020411100ac0d4f05310b45480c007a9dd4180920424882420890d7402482011811982b44e5e20208242a42912a02b017201a02121403000000000403101251f2015019a166015a84a9101e409a7d13c3a56ef914852812605d005404a91102ae00e011df3958a50aa46c1ca46f05600000005505bba)) (by decide +kernel))) (join
    (certifiedScan gaps 41984 42496 (eval% prepare 512 83969 (repack 512 83969 0x25dc858aaa4b11c44295620168137d01990a015019a5402c04b803a04640d20228a846e044e2aa6485508112042a200b81251a027830a2c28d02801194a76a91125258100c4095010010542017827a24ca1aa4868a2ac405f024406904c4aa76a15ab1da0160372f4183021a7012be48972203e023c274990c958ca7c8708088042a23394515e2d589e4b14cc114388889028056066c56a390805404d092c340bf050)) (by decide +kernel))
    (certifiedScan gaps 42496 43008 (eval% prepare 512 84993 (repack 512 84993 0xc056026529d00b011e12c8c00000016234200000025c059811227280540428ab4b448c0414ea913401090c44291bd44f094a053010d841612bd5905721488ed36d5792ac4b017c6402c04146fa0e348ca014c08196084894c3456e0465b3500d809d5b249007405a807406ee9013c0b104740850b25a80b2042e9026802a02790870aa98a923615126404e02d8489b2d55255a041013a542a15aa448204c8144e555500ac092621)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 43008 43520 (eval% prepare 512 86017 (repack 512 86017 0x200f00be421403402b54806e0406e03b879d00ec0806c04aca62440330255d066a80000000d12a441b50201b810258089da642892b442806a092b21402001a695739096190af402e0402d01b16297baa2806c0cb0a39e090a0f5016a02a01a9605120838000000022a283b604e89e60f96a466bd34b431d1401a0101bc080d4055560a01e0200b00954206c824a6a339468407804c50cd1201b826268c58152922a1405e04262ba3a015022164d2e1)) (by decide +kernel))
    (certifiedScan gaps 43520 44032 (eval% prepare 512 87041 (repack 512 87041 0x10b84071025402c02348e6721c001e2d93050f3c0d11a01601d0c8056045454a9409103a55093402d8100e408502c809d02300910a0160142d403e0474040028a4805e0403a027402c03f403603640a80402800b0c805e0556500e809a22e968d5ad40500123d1a06b81ba54034063405b0234d192a85f411c3673632785690ab431d118011d7a3405702c6289230802d0201e016229f053a39f016a02682049808aa2540700578c808606ea91c782806407ae90b84e9e8ac)) (by decide +kernel))) (join
    (certifiedScan gaps 44032 44544 (eval% prepare 512 88065 (repack 512 88065 0x5291bad405604764eb1458319aa02f010a14063043802e0204c821201c027121101b80806a0404c05d406b0201c010a15e8a2a865029e0475f0264a806a0509a33590a90a242dacc8403b027b3011c01881011013900e00d9220188134846dd021869924584810e088b9025c0b26201e01142c0be16dc0b919c80cd0320100b00690a1254c852a54cc901a40e9225848900e409a3c862a12a8807402245610ae5680be0)) (by decide +kernel))
    (certifiedScan gaps 44544 45056 (eval% prepare 512 89089 (repack 512 89089 0x10600f00ce45172806c0671112063823202402135588a239404a048428070068c58488f25aa49c80e0086805e04038026aa969a282b200c8105226868098040bb020310105ec0805400000001392ae42a101f408964147008605680660ae9ac23529e3414047021d3011a01602420198152472862c482807e0412c0428c8912a8a96422c4855d44ca51a03e0112982813405e8a7b184b40294283d80868e521402a0444b00600470b120478114388483)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 45056 45568 (eval% prepare 512 90113 (repack 512 90113 0x434100021404e0215e998a784d522bb881a8050a601380a92394e3a0324e9500a810d0a02a0115840c403446ba64548570205f0202f009901581410380082d80803302025011aa4063028402c04027812ac4c9d00ec1006a0403b0201d0223a870400000035590054040340213101542428122054805e040ae021628201240ca1c54280b80ce80b009280c205309343589d5cc44805e0242a396a9324a2b500c00c70a0168102d01453a740c004452ce22a4a915a14802039808d347)) (by decide +kernel))
    (certifiedScan gaps 45568 46080 (eval% prepare 512 91137 (repack 512 91137 0x8083028404802440490202c022201582013408922b40b303640c9029433100ec0811404c87520198101d80ccb0880a00c5158a0190100c4080c0056b12b3402b0284680620803602a8491945a0a1ca216818a68a81480b29501380f55444aad1121d2be8c974b960cd57747320a6c6e500c80893b2eeb555d80aa0d040330234315033c0a1c28d0c9427803404543856a01a017acb8891a06d81269429df0083220a44b3d02680861394e590405002948aa014c0805e05080780)) (by decide +kernel))) (join
    (certifiedScan gaps 46080 46592 (eval% prepare 512 92161 (repack 512 92161 0x11d01601006e04c8d017c0c200ac1010e0a329012809e0468080a00403002d405002b9ac5fa688f61294f192df450d0b8450d32016814a02f0090300c00aa80bc0848532023815af411804650892ac7480b6098860e3c4f1537528d54950953c24b009a0406002365722a01f812a4a4950ac407d0229d1d4c8a7762b46ea65268695011c0a10aa4e80c6060b9100350201881121407203040b102149110aa46f16a0168201a00a52b1)) (by decide +kernel))
    (certifiedScan gaps 46592 47104 (eval% prepare 512 93185 (repack 512 93185 0x20a48100b00a090300aa042de0120080fe0403d043828a33d448e00f008a06ac0a1d62712d0190088000000205781a30888993070a50244080e8090b56cf70c54230000000a132384f5921802d041409302a929292a9e956c019011d7403c02940bd020500100d00b67214061022451d72015030a01682243406804017810a135010c754c14a016016be86898a01d011c74add02c812901ac0b17cc90b91a4420f0201a81b3b)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 47104 47616 (eval% prepare 512 94209 (repack 512 94209 0x4032027804d0402c8101300fd4201b8122a8161024c689095c0b102100ca0b1ca8d1c3cfa5bc964d517240c9621406a0264c86013c1005804e816008481dc04680b00828d12688823e045006a08aba7aa803e021428d421404804017811961102300952224919946437d000000007c86aa04d8114752857a1608160040300494074061407f0120500d409400000022868934132013c0520342e60cd5203801020c1510c5451502780891a06381421403c040778273d45006407d392a8)) (by decide +kernel))
    (certifiedScan gaps 47616 48128 (eval% prepare 512 95233 (repack 512 95233 0xb5842652d520778105380bd02300898402c80b1d0eb20198100a8080aa042180234087023802d032defd4aa403b028403804fa0895c2803e021618672141240124cf029d6a382a5337ae80c0098ad6bc6a85017412d1505080be050befb282c92eaa4807e06a80e80aa8056042997a258b5622402f03c402d04865805a040a304ccce40000002018030a55048492a17c6458e0a017017c15280bc05e995484338000000201c817201602b3076b5e224f0132e803b042402b025968a7202c820b8)) (by decide +kernel))) (join
    (certifiedScan gaps 48128 48640 (eval% prepare 512 96257 (repack 512 96257 0x10078055048a044b57aab6a26a57080bc08280600cf29135402e0202a8000000035b4a8d7b2115a4d752a445390201e01065c08abae9b22b20798103f809d1ae94822e094e5541550066051690b87f312ae7691020c12d01c809e1a018026d240370535c80680b50932550b9220d68100d009d02bc09120d4082480828d00b00ae1405422252d183f403302680f2051488dba646e211611010c080dc04ead8a0350000000021403002b66fa1aa58d1721)) (by decide +kernel))
    (certifiedScan gaps 48640 49152 (eval% prepare 512 97281 (repack 512 97281 0x22c6850108089029c05814e4868291013c0b98a541640456080d20528060061151c2429cd00be9100c411d00b01154201881121403d0284cb23d15950000000202181226474d12025013d7c0808a09885729489d0b144a17b66485216612a60000001390a01601120478102040f1ebb890d13466a29e248aa0a0288112646853c3424702b405c04a43a20238678289006604a8082040c802c40df0234aba00a810924c5500ba084b600fc0853aa)) (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block98304 : Covers gaps 98304 114688 :=
  (join (join (join (join (join
    (certifiedScan gaps 98304 98816 (eval% prepare 512 196609 (repack 512 196609 0x9c9089522154c2320198101080891f6511d01601254a0188123144962a8405c0364f21026c088ec04d164ca42b101e00808a045090a4802e0201b82e418054021403c02d4281420449183684807c04c482890d52e83091d0759500d80807a06505ca4557100cc080d406ca1220240100fc08901741ba0a1450e12146c53455a84a204948035403a02d5f0901700805604f152204d8142a409702640540254ade326806005f5c8056048805c0)) (by decide +kernel))
    (certifiedScan gaps 98816 99328 (eval% prepare 512 197633 (repack 512 197633 0x890b9c0806c0570d14dce80bc04f1a00e00a3147830d153509101440c8906a5720228116a00ce3454cb10a023021cdce81b60403e065412b02024023a26a8e03200c50b48080d804ba67a2609d32c404f022771eb203f0090495422e68114782e6027529901840ea3c184d5e4250140202203320818122b64b900dc08d333848a5a02881048011d338528d0a01a01b314c9ed4d50f5366b8806e06e892af8d0d72169252c01d025c021017a44e867a6402b023a69124e508522a)) (by decide +kernel))) (join
    (certifiedScan gaps 99328 99840 (eval% prepare 512 198657 (repack 512 198657 0x2a51d702b8f0902ec09e6494280f20405b0495a917c7803a0258a806e0911d01100e2624c2b10a018027a124011809d4a34d221a01b0124f409a32e6f097204e82011813501180b24b846860aac7052a0150302e810056046bf024402d04e5f2948ac080740442af4c998a3429564a4c870804692221828554584f13c01f02825405104845230ab4040020b1810128085aa299151b2c0de4a0338100b8131151410105082806605123a3e42a6a2ac25502146868c66c225)) (by decide +kernel))
    (certifiedScan gaps 99840 100352 (eval% prepare 512 199681 (repack 512 199681 0x132294f102d408a2a03d821474032020228232542aa0b5a351a204201d20a98322e46910bf3c42018010b3429aa364042029591d153568a1eb40cb02033017a17499028c0818a05a80b009e9d0a467097a1f781181818509340a90bc42822204060041405d02021010a4c3218aeb286a4016810a055017cc5d35e4454890b12c0b14c807c04079056550062054b164180a20475258583094a847514a648c90c2)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 100352 100864 (eval% prepare 512 200705 (repack 512 200705 0x45155464ad222a4881160408e0121644142e12a24705c2029810718086120a4ba23040550203e0102c808e5a28cb583384951c240e002474ef6c455192a84589a29448d52017018a442811214ac8b1591e29a72c0000002123015417882a60471d7438c8514240660234d271c0178104d00a522744226404f020180232490850ae9f00b0042a0b0880660407f02020013c965198a406827b644ba00d0080b0048805e0692d00d011522e80bdd2740b30402c012a0de00902440401b8101201005604a80f40)) (by decide +kernel))
    (certifiedScan gaps 100864 101376 (eval% prepare 512 201729 (repack 512 201729 0x12a018015a01f0100d41090c01b02ca452c5017010054040ef02016810c031812a0280372840310317291031408a62142f0b007704016016298f02fac77310740048298807a05b0e0ac8880d80a0f662018031c14880be03c4c1805803b403402c8037035668058086819604072012161304cf5023808e25744fd2a01802aa74ccd1a2404a0316e950e190991e348ce3b6407b0219b8102d40814008885227402b05680450401581cc942fe42e402b0268281cc040310574280ba0805603a6155014c0806c0)) (by decide +kernel))) (join
    (certifiedScan gaps 101376 101888 (eval% prepare 512 202753 (repack 512 202753 0x21403a04840e5029a6022a01d811ba090b846806e0448056050811402c4201a02ec018014b388da12140e1025449d234402d0202e82139403002d40800472c13d8f121256719f2c408c03858993484280c404e8901401320c01d020a18975012c08060050821e0788d00bc0c22c252854a08ac1344402c02015823435e806c05526420e7013ad79290b201050af4c4835a80f404aaaea46eb900ac0e9dc54073020210112f44805c05e8900d0105015c0b23201e0105d01420b9)) (by decide +kernel))
    (certifiedScan gaps 101888 102400 (eval% prepare 512 203777 (repack 512 203777 0x80ce0b50d0eb0105145409703457196a2803302f802b0201b8102081490e60933d44a9a20248200d80f944642f27474ad522ba8805606d005405e9102cc0a164696894e559961268b0974168000000200a8080600c8ae3264559cbc94805e04d0062040320203581a203401fb1c6815c0404d02a000000080f00909908fc0f1ba5a2e5a2038812ab41b802758c542780340201e011e243e3022b402da28ce9a2d404206487213205a022a3409f02275051a025825a023019408b010c8)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 102400 102912 (eval% prepare 512 204801 (repack 512 204801 0xc73e32d0000001209088198046a113ba08e32a88e1ba022016328eaa0ad2c8c14c9203341498a3409002018814b7406f02e4658c40ca0544515216051274c850230080660403e0224050044403a0202c8101d01251ab88913234ab501381092c954e501d80ce01500a70a16709b3b404304362a13b748951203c020a21e12455093ca803106348cd0a02d01126449e3296080e8042a102d4080d808680740528094074808e089014e084da2201803140328103280dd12f804a06b)) (by decide +kernel))
    (certifiedScan gaps 102912 103424 (eval% prepare 512 205825 (repack 512 205825 0x11289081a20403604b78c682e4280aa040450202901144ca855a022022a384861923a1b8404702c4280c0044919a68c58195a23a07a02521403205a42ca0c45a8a00b40894b282f1020c080540402c03070c89068d34556a1aa016812e28a91023c0f100b40890c27c00000019b60a7ad5100da091652e38a80e009848b4a890a019015c079824298280aa05a000000205dc0ba12151528c0860100ec080bc0750d4ab44807004ea18a021015a022021a1b5811a0208322978834a0)) (by decide +kernel))) (join
    (certifiedScan gaps 103424 103936 (eval% prepare 512 206849 (repack 512 206849 0xb92b700000010962344851a29ede320300100bc0f5f4144a2a21d3811234ed1f6b803e01e062202c0222540a101e110a083830a282811a950fe02780c91a5402a016061a0240112b80460214505621402b023888a421609515100000009e7a0404c04e428a021408900c005815d1dd244a808c04e81b204082025c2ab3207b8103b4099a2b8885026c0a100c0135016c12a641c4d500c4080e80406a03681c3023648e00b4081a80b3851d3408404624546)) (by decide +kernel))
    (certifiedScan gaps 103936 104448 (eval% prepare 512 207873 (repack 512 207873 0x2b219fbd3a86c9213d68881908500b00b101140a57203601223f30114a803d0201e012201b01d2342890284081c00831a00f80a53201d8104fc12100e01116a046026210f81a654f00da0452e00a8080ee057112a24305018809d15b405c04deab91c044822201f8201480bd5a14cb501540b60a442806c0802d022804602f62a2b224d9200e41166c242c132540320206e826258ed8f06cd0140100a2058950cf404d0315880aa0405002f84a53bc4280e208c48886e94a540580224038067508672058020a7405b02254c95ad404d058)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 104448 104960 (eval% prepare 512 208897 (repack 512 208897 0x81ca08038047811402028818c2788d1a090807805495016c0840207d313a7a16d03bc0a2da44c913c2450491d11020000000002441417302f4038022828500b008700b80c516260c5a2030012459cb90354129cbc56833a08c89ca2803b02668bf425486e0212a0100ac08503f00fa121408a0204881b289500d00993ce4800000012d48ca582028828a03d8112a42a13c03a00908b91a0310112080024234cca36896c62a1489d5354e85543808e01b40ea1a6804c0284f808c052ba223)) (by decide +kernel))
    (certifiedScan gaps 104960 105472 (eval% prepare 512 209921 (repack 512 209921 0x808e05d0d0a02c8135040f6023de82c2a4491da1404206b9b2a03f812d72382fd8a048811228a9562a802b0214e993adc2dd00e00852424088020238162a6a805a0568512d951d55e72927444a9100b408500f0112f201781e1216220278100d01c900f8084b048d0a0400232521623bf0d2227d828203a812a035011c94a8134057512c02b020a140510401d010a055015a2403301609ad84035020158223640520269e8d2278599d794c482804b0202502152242b4402b04624425891d74d)) (by decide +kernel))) (join
    (certifiedScan gaps 105472 105984 (eval% prepare 512 210945 (repack 512 210945 0x40460378c8a4357078584a61a87a818c046806808053021510094044d51422432c468068084808209499f2358808208ca0918809e073752a031017c33cd401b820b847090540080ae040420266480660806a0464a955aa80320201b8252a5ca1dab434500cc0b1021009550281220968a8a2409504540a303088aa2a942810007480f208a80c604f0900ac08a00b40ea321690a5c0338112642a16aa84e57ca6d0d2a0528174842e903940950aa8b0913b24220240132940320206a819274aa5138)) (by decide +kernel))
    (certifiedScan gaps 105984 106496 (eval% prepare 512 211969 (repack 512 211969 0x100d80e542022810a650808004eae1ae50855e040be0201a81100000008c9a1921e0ce8e9944a45364a2407103278a54462c14562ce01180a5078008080084a56236c9e3120d44988926202001620278101740ad43b87150ab628901e411d7a021030a16a8115d413703c803c02a4f0074054f54290000000dd013008066040760444044046548e520c2826c24039012005c040c004018833a348ae32e43423a2253a18759ca0b3011aa4aeaba168ce5a02c028c03e01aa6)) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 106496 107008 (eval% prepare 512 212993 (repack 512 212993 0x416e8076049596a028012b4828098048e5e25806203150bd0b08458886805c04a9a61e0522f80310225ab921e380000002023010104119341433952242481408206149dd066b8a51539aa12ae92a98000000050d912340cf0201a813a03e014b642f563390aa2a0e981c2022810a7414e022804814072032402a01215120188129205062411996384a6322b2849028d1a656913c28e8900bc0485410503e8c79f6e8132044916a8a6b9196092c01c01d40180101f80812a045252ab402d021)) (by decide +kernel))
    (certifiedScan gaps 107008 107520 (eval% prepare 512 214017 (repack 512 214017 0x1006606680a0050fd00ec0806e0848138088dd0af4d054b38c80760a28064042482404602b0a8222a52805c046e50e70100580629e22018010d000f14a64f0952155007208481b4047005c07309b3796fd063c080cc0403b0214a01024408a0c8628068086d5227802e04d6a807a04483e80449d138c0f29a288808406ed500b011104bc0c100d411d6202c814a1100201900ea22487090b47d0500a80832004aa112a94b51202381019408a3202c0153042913212e8112e5e81b80)) (by decide +kernel))) (join
    (certifiedScan gaps 107520 108032 (eval% prepare 512 215041 (repack 512 215041 0xa903680ba7e352805c040d70201f021a25eb99c65c78384811e0405a0274a805808081032494b0201f023a03200b0491420368102bc09dd4018011a016020a95878185050188086ba02802a4e405f02f42c804544899d2402d03b9cd51a08c021caa6a9aa2be8102042a800000034448d02067011c4449000000026472601cc080a40477e4a05d0114025812aca09a6d15ac243940e804884f95d642a17201e013a462ba0a194910ae990600ec100700409703cc29e12016014356f1aa252caa1)) (by decide +kernel))
    (certifiedScan gaps 108032 108544 (eval% prepare 512 216065 (repack 512 216065 0x201d8106a01158c55a8eb9e7b3a0170232a44c1b06a51c1804202c4a805404eda251242ad62b1bc01902bba4d39aaa4d1adb047f7024809802d7912336652a59e492278500a80451d1a54092022a0950a015030aa4cbe1a01601b049505f80ad1201e828c1404506c7ad52d14d76121404202a512519040b953940490203a020c27b7d62340310294ca900c80a514f78b13c02582248403602342b99a84581046)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 108544 109056 (eval% prepare 512 217089 (repack 512 217089 0x403d02aa300c00428984145fd0202c01aab85674b146808e05480540806300000000403a0425d2522c803202575118a0848115a62d101a008d0a8408b020790103740d905fc090000000202381a224c9541e006406c863254031021512913e48d51122900c80e500c40784428d01540ba0a06781fc8810d0210201027c0808c04a8400000048404b020510101841910220099019408d7202e021b65a48540c90328e8e01000f50498084680c4ea0a7402a022b8810120085502994bc403904644a585f90a501140e5725)) (by decide +kernel))
    (certifiedScan gaps 109056 109568 (eval% prepare 512 218113 (repack 512 218113 0x86122803b0160505c8083e206480a60404203384890a02802ba280400203b81a654043020160118cc10502bc0da00d00482849d0a01a0200f40e100c40e1d42402c054428913cc8a13a5bc022cc4a48144a6dc0200162370950a29e994e000000014e00b80914c01c820a84f51b48429901fc09101f4080680404105e4043074831212065030b34ca501280895ba1245d404103641a2048428b72246070401782131404902015022414042024428070094f59205e8200a811105d40859245485a215c851a066027a8)) (by decide +kernel))) (join
    (certifiedScan gaps 109568 110080 (eval% prepare 512 219137 (repack 512 219137 0x468490a8d00dc0faec551080000002356858808908e6000000008d0c54062020cc812a015011cd4f191c240630123aaa440a702c40380127a6c19cc5126890905dc0f0b109a2c6403a0401e0112240b2021968100c00807c04699d39570e02c40ad0c14c58778805c0668a0a069816c0168162d403a0234038025470cb1d290a854da0a01f8193d751e00bc0b100e8099fc2e881e604912aa9708d01600806605f0932016010a05981623908060052913c15300760)) (by decide +kernel))
    (certifiedScan gaps 110080 110592 (eval% prepare 512 220161 (repack 512 220161 0x52876be8291bc454d100c00f106d412e5a053010a0fd0201400a9ac494b1324a4840000002018013414a807404ee90a018811b1450500ac0806407a805404031000000004c85250870e00cc080b6048aea3e44870a68eb64294682b60505816a486928096070d816719141404e02019019e29c912a493034c2403402a402b0401500000000274280760402c0505078142898a0cc82b20180232d48809004cb13ae82b500b0089d21506603f45891a5404804341ca02796993af4c78b)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 110592 111104 (eval% prepare 512 221185 (repack 512 221185 0x4a490782042827c04038029489e3c55a819a09d923c5a4852274c80a60402d0601682121402e061771104c00896c963011c0428060059005e058cd15584d682158dd016008502940c4f0b51133402f0164500b408e010408078024143448096041dc0204b010b2402e02a84e27c852811c0911d029c0806c047c504b42deda01e0100ec080540a1b112a4037028568acad4eb5243cee52338c8600d80808e0805e0202882743404006a4880bc09080900802a041532901300b50148082ea054805a04d1eea2)) (by decide +kernel))
    (certifiedScan gaps 111104 111616 (eval% prepare 512 222209 (repack 512 222209 0x414805788c502880aa0a5bd0523b803602248aa7214037038668d2214ad402017000000002180fd0201501ba55d3f7c0218200b008070092a9fa07b834af803502b430a3aa403702242929c01682620178100c00a0f1d1d328992e0a14f3900d010500c409d0a258a1aab41180239125087c091027408500b012d014809d0110131420e581600809513590853274ade422b2f1a9e455b68039058509abaf508130046a101e810a5a14cb5e2a84b9aa3)) (by decide +kernel))) (join
    (certifiedScan gaps 111616 112128 (eval% prepare 512 223233 (repack 512 223233 0x21ae489eb2d4d29ca7968a0c25888140310214047020470100b018942ec089aaab09d0160112326403002e4193020288222047013c64c805a0805d031708e4228d8d820d001ac342e00224057021008362b45bd4244049021890056084911201d01ae15f1d0400048a5348b1d15ea0330152964916aebc8551a812a06d118544ea503b8084aa05a91b23acb55a6969a0922100e81a624b4d2490e8e02000954122100c00e6d295d1ec3b4a9100b00a53a016010a8)) (by decide +kernel))
    (certifiedScan gaps 112128 112640 (eval% prepare 512 224257 (repack 512 224257 0x402c018ba7b0e125b8ea3aa92b5017408900d012133bc0d1027409468042d13c3452500cc0e9dee7e8a1c584c12a02a0372016825304f16321488e0af44525403e02e7200000023202201ac45ac901280962458ca5013804815c9d1201d027a374e502281091c029811354e85011012d422b2806e04056036052df4500c204cfa07bc10900dc081e40404d025aaa50a82c2a2ac8242140420355c8d0e042760465492251c0a902b403202f4d6d9c2403f023803704c46931ac4e79444820e08ea8914805a045171b3405f02b)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 112640 113152 (eval% prepare 512 225281 (repack 512 225281 0x58ce00c80a62c4a2811008e86a20404404d68991c444000000164a45052ae802a0360d4bb44b93c482483629dd535c992a44ef90a02101045412d00d01051c24aa51201c025a015011c6404c044cb0d4ca4cac9002c051428d0170101720508d00ec0806008c80740449d01b011d0b1420000001312252a02a81aa74cc503280815a084b53c152b103240965a5429194349110a02100902eb3a5404504a6289c425280540b775324407402026812a48036029410a012151a542f101540ad1224a816c0)) (by decide +kernel))
    (certifiedScan gaps 113152 113664 (eval% prepare 512 226305 (repack 512 226305 0x16901cc0bd35d85898a019019a0158352051830a018020ad42be02340d801209021c0ad00b00b22b28321c29a715421493500ac08e24040890401a00914c512016821c642806404c89b23d725a2a0a33d7c80b60470d33084c5241789d0a06c0102f808be604049020dc0332b7d812160a00f4089015c0d0b12819803c336d68084082806404aa13a54c80a00828ee22a4806606f512a9c30d00d01350d548954b0805e02c78aa0520081ae0452500b40e5bc64422eb8bd1214c806604f19322513122025817cc)) (by decide +kernel))) (join
    (certifiedScan gaps 113664 114176 (eval% prepare 512 227329 (repack 512 227329 0xc104340890c7ccc9443409a020248252023011150091ca20a82ba183490228083d20559d5be82000000114340570203f01127554ea42c284ce05099d3642806808032024d8826202e0112452b30ab4080026802d046161a3528d00ec0994a440e902e4043026a2a0b1889142411f02457310a01a021a94181244403404852806a0528a227695e8295481040404903d755dca0160202740ad2120501740891a07281b234200000011c344e10a0b2816ae42851b2)) (by decide +kernel))
    (certifiedScan gaps 114176 114688 (eval% prepare 512 228353 (repack 512 228353 0xa08d011c0807a0851d5b04e782407b0202d025a02901142403702017019c3403c02172c20a5609d01081b51c94880a2086e90a8804102e2c353409f02382e90bc40520404301aa46e808008e807608c910e04080d002c1a940390364b11144403b038670a6a8489d4be8a930a744a11cbcf010e070806a0848080040550204a022c01b0101680a5b6a94861a03a031414e8901200806808a910b25530906805e05e00000023cc402d030244c740600448c81ac05e918a3a48078040cb0347491a419481600)) (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block163840 : Covers gaps 163840 180224 :=
  (join (join (join (join (join
    (certifiedScan gaps 163840 164352 (eval% prepare 512 327681 (repack 512 327681 0x1ad6ac0000000a90a02d01017c1250a075011a540350401a8100d008874ec10a0c0810c5470ba51848500e0121216153415a7802d8200b808501380481a0e512f548d45e244afc8b902c8080b60488e00f00892a4403503d8e8e3214038047590500bc0b507bc121011004801a0213d48815a08d061684053025432c0407f015c24280a404aba6af68b13d4406804015810118085121407c041499674f8281d2046dd01241007c0448e1e281b402646ad4c0170100f018080044b52a0200100c809d0140081c009b1d123c4ce00f0048d408d049)) (by decide +kernel))
    (certifiedScan gaps 164352 164864 (eval% prepare 512 328705 (repack 512 328705 0x40df0239e892202581135708d00f016616846808e069113201702745402b0225e853204081a3546ad00c41390a04c02424c899d24a60000001a204a8100ac1074f690926aa5a811008b063295080be0402c012390c02500b010a0215cc59455509021c0820c040b5021759a0d15341327804e030402d036a33900b008d0c153021a0802d024403b02b91e21ab578b02842a50444289175c1525b28295017410ba3e9e950a2b2487402a05a5681180c2a500b408512657092a03e810a55d9a2a1b88b129802a022)) (by decide +kernel))) (join
    (certifiedScan gaps 164864 165376 (eval% prepare 512 329729 (repack 512 329729 0x215d2662e638101780829a0528058041c304242c17a142b5212650eb4082620403002229721448d522403f04c58b2125c482aa0c02f0245a8090024325499102101005c043513cc5d212c641cc06a449e54354809a0403f0287e80560405604038010150091ac018010a24a807a044c1a201f013d488a501c80ae4298a91b120932f448e4a03981e2648489588e95a40570247c81040576132e5283ba09a8aa405681660803e055959d04dc080580408b020fc031c984a9240c1818a0250274457690201601743)) (by decide +kernel))
    (certifiedScan gaps 165376 165888 (eval% prepare 512 330753 (repack 512 330753 0x4480ae078805a08e80980404103cc0390201981423e0fb3a86d1d85144a149e450484105b60908d2a03902f5340300448a806604052012151a040010128080a2098870d044914a02e82021014d34021024a01b812614aa100b010d00bc0485404803261b9a27968e00f0095143403702017015d444813604066036404902018018a36101060c000000020c14848164854a2990501fc0d21201a021ba82ba0a018024296c8074042a523d409602a40500201a8163b42a11c753212a020011c2405c027f4d50160107f29)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 165888 166400 (eval% prepare 512 331777 (repack 512 331777 0x27802e034244a54505550428924356809e041c502144ea6ac45d902a985814a8a00d80951209b8104480995160903f809e2534700a002c62558a9325648060065390100048342c2626bf3934f0d3a462a126152ad24e629111278180300264042025405603f5c8dab640a502a8a890b6929400000020428112946a2800829a012c0cdac26509ba1471d00c814e00a8080700458af2550806a0888090083127344a8068086993c016011418aa53aa80850100080e6047220ba8a81b40448da2f)) (by decide +kernel))
    (certifiedScan gaps 166400 166912 (eval% prepare 512 332801 (repack 512 332801 0x1cb8405502016022ac402d0354034055402b0276511ba940e0030989542026823ba6289d0059559202b011a01b834a01e82d1219421242ab5c48a8311aac44883a0bf4612d40b502164c50708089017c09a535488ae2586805c0589d00bc09a2a340af033548f1605080b809080d404492521404103545152b492822204ad51a97cc9ba442fe4215cc500d817905400b11a05d8123e8b2a1a021014a01701bba4911438403b058428900e813122e9cd8b04b9cb3402c01e39aac)) (by decide +kernel))) (join
    (certifiedScan gaps 166912 167424 (eval% prepare 512 333825 (repack 512 333825 0x100680609512fc0808c08d954b0c02f02174edd454188023403104a749e43148813a041800339cb6010c0805c0408d02342e30ad70020cd403e0477280d2042892201681696192a342818a042f2012008068080590202f81753555900bc09910500740504816a809c042c90bfc0811c0404405862c2b476499ea74412015820a9489a0204d1d1203b81b22ed00b0105ab046915d6403301211996215d74088023508503481967a254c91d562924338c805c08cc972542ea02016021ac69214a3b402fb2610490aba0fb)) (by decide +kernel))
    (certifiedScan gaps 167424 167936 (eval% prepare 512 334849 (repack 512 334849 0x8d0a0490203400c51401b816a06301011411d920380100ac08912666b16d3c5310c1c179d24d080920452e643450092040390228d81048809d14247e7043812b0287ce50358083ea04e95e2019817218478c8496eaf4f29330402d04021013120d00ac0809c059ad0254c98000000345d91e4c404302286b202740aa0201c812a34e89bc3403403e62912ac56aa120218100a80ba6c848953ce804002053820a01d815c01a02c201b819c68cf55436682ee04e85111004868329a27)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 167936 168448 (eval% prepare 512 335873 (repack 512 335873 0x15600a80808e0419a02f7b656a0228000000021158142f54c292032031ca51011e0525864cb674252dd4a2402b02031010ab4280740402d02abc023262c525c3127399caa1c95291fc2803d02a3d00c81014205d15e2033827b847617cf44fe00c804802c80906b21294e9500d808494084c64b56080a208eca2c028016206a815234d5550481240805e0201981026c0b106140ba020c0c90120114902951484289b160a0b38c991c6402f02024014354042022a4807e040300304ee94424f125c9)) (by decide +kernel))
    (certifiedScan gaps 168448 168960 (eval% prepare 512 336897 (repack 512 336897 0xa97245689924406f034654d0330080c6047112b200c722282b59284cc62a5609e1664281a808eb54201d821a2804c02558a99ca52818004f451d672930a448bca60402a02017819514c5844280680449d357402c0623c2c4802b02017014244751f2027010194141120198122026817123d0b6433104390a522e804504023010aa802b052416b022453d32c4a807c04f053c6529935c98852a1240100b80b5023013572442ee232803303d40750432c8a019812202e823c1402b020448154766d5010010dbc6)) (by decide +kernel))) (join
    (certifiedScan gaps 168960 169472 (eval% prepare 512 337921 (repack 512 337921 0xb62a18cb67a24ef501d80ae139424f0427e8a3bc4a81a80802d020178182948892a01f02021c0ad02fc0805404a9d07cc0a18a7ac8090080cb0464700f0091ceaa02282ba18a806404f2900bc0ba0c2711d2b34036021604818038043408c0418043020d781222408c020458122215010010508000000570dd458d116a040020a05c8100cc0ca1233c420190194024015a24888ec05c994214880d20409804019811ca4b006a05aa9541f28d01600a1dda86d12a015012a1a0015496a807a0)) (by decide +kernel))
    (certifiedScan gaps 169472 169984 (eval% prepare 512 338945 (repack 512 338945 0xa911619ea3406c0414a820c042c90c84812037bd126a069809092e01ec096122978d3a381008c04e95837a08b0a10a8322148c94b6407504744a653558e91a0980113944926354335230403d025628d7d056c12c254b11a01a032a08a02a921500a80eee2244954268280fc0a89a3aa8af1043418549615db18cb72c842b9012c0a0b02db2a3803e03a9c811c05ca500b011564a4248027025a02d821394680620)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 169984 170496 (eval% prepare 512 339969 (repack 512 339969 0x2f2272a13a01c028c08c00904807e04046020168201e808afa48033020528264015020d64399330511d7438ab5620200114d405e02f8e80c0024624470058042bd1c440f702b430d01001006c083090180115041c0b112a45053de40570268481560403502670b50954089158809ea1232bc01501ce1402c0213b0103741190a0ae028497110b0c91aa056812b140840424a913a0318162f8e9962b4c8d621fe810b684805e0609e8a242d1038019d1126a1a036825359915232591d01141005404881ae04d152304280bc0)) (by decide +kernel))
    (certifiedScan gaps 170496 171008 (eval% prepare 512 340993 (repack 512 340993 0x10a3a08a1a6406704942911201d81820460162045015c9449502f010500cc0ba00ec09a2920d0af888a0aa0d0c7403404030811a01700909805a061855a0340200e80805404235040190109d01a9012c080ec066bb0ab404802c86808006e80d40d2feb201601024808d00e408370083009c05884b0a8d9474c80dc0c884000000289f010e9411d1201882044c0a51a020014277e857ca9e853e6404702b4d1d01000e93a033811ad4e85d2350a500d4080f0040320236900f00d0892b0668bf20220104cc0857269495a4f)) (by decide +kernel))) (join
    (certifiedScan gaps 171008 171520 (eval% prepare 512 342017 (repack 512 342017 0x81530344f252bc4f1d548407f0244712032408082052bd01500854235d319a01f8162d4032025500000002425528ac39588a00ac0805c04f009c04c8503f80ad2a03d01f2592b000000044406c03f56dd00e80808e0588e44d5480660870500bc0930c01d022d2408084041c902568a9a20978115b4100740be8d880a280760670912e80895c28aa52233c81332246a342e92a033015d501b92c744e0906b61a86c028e84ade013009502d009d041808a23244c5e3f42805e05691c203a810a500955c01f012a28280540)) (by decide +kernel))
    (certifiedScan gaps 171520 172032 (eval% prepare 512 343041 (repack 512 343041 0x92f19015012500dc14d94144813c0670913f80640282c22276ee93144a18a4468d2c585008205400b4091ba01e0112840370374208037240a0210100b40d9851589565980fd7464ac26442c3b34f0982c80600201e0101b0117ba1c2950140099a234e80a605f21b22828086060a56ac76f55201682331802c04524529405c02d509e012415600bc081640751112348a404016810d7803a02164026354e8544942a25216db1031c0910a54c80c008c809600000000805e0)) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 172032 172544 (eval% prepare 512 344065 (repack 512 344065 0x5505141402f0486a48286808e066807805705016c131948c2a901b00c5647407a0202c81723403602050011c24d350a03a8212644ae0a240670445c000000200b005834ae10164080580b10901fc0be01100a5540198100f80914a040540486b3d54842a1140348100c00c562b5280b808ca51354aaa13457090a242890a0310152b4c806a0a2806407290bc0409902e5e85a4b4035025453d173429e320e401643431e08f808600ac080e604182040e2016c02d015160904b408516f241a143dd0594aa1102be15f7d0e260)) (by decide +kernel))
    (certifiedScan gaps 172544 173056 (eval% prepare 512 345089 (repack 512 345089 0x80640a6c2c2142e92a3648523b4516c419c85f0000000449a0b5509d4a294a5019808d92142f20368c806c0468798082b5229404802c468080070c1d4188a5a201c813120a3a24883dc0a483d6098d2b228b355a072010128080f80ccadaa0370103b40a9244729100e410500ac0c114f54808c02c0e284c523a7080ce055090c7843f0201d8101d81322296a9a4414a87440403d022803f03151290a01e0109641725a030021b64ed3a284ea53a040818aa)) (by decide +kernel))) (join
    (certifiedScan gaps 173056 173568 (eval% prepare 512 346113 (repack 512 346113 0xc95a168ad03c00fa4bf43116ac6caa3659a2415891321ed0262a403b0347699033813134c802c0202b81c5344923298e8900ac0be24250de720180352147815a0480154e0e335691100ac08080044b491880680628a33a40430203c025a19280cc04a9d016010533342a502400805e07c915a02202723818101140a572d54c1149848f52044891a5405e0209481540180101dc080a4041cc04d70b51201c024245aea9a019813caa6a282e9919021c0aa1a146805c0403202b908501080856a0)) (by decide +kernel))
    (certifiedScan gaps 173568 174080 (eval% prepare 512 347137 (repack 512 347137 0x2a68c722559bd229404e02754d201b8084000000401981022c000000024c84e805404708908814802413d688e01b4115c6142b100e40da8cd48ad0a03e809109b150241211b018a18602137404603e82581449e15b40300254b2e02f402f034a2a11de4b09212006c09680540802c020220090045020158100d4113500cc812004042049802a045d89501b811d013008542342809004aa973b54ae121404a026ad3e1a7402b022528cb04995d040a005798b501401e92a10e010a740340206a81011808ae20a09a0962c000000425c8900b01005e02c0a8)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 174080 174592 (eval% prepare 512 348161 (repack 512 348161 0xc532089811444032028553d32017016a44a81400632511dc08c8c0571d12019020a74043020150100e41210108101160405302c804204021813a6549100dc091da94506c34428e116614b2829523784809804a858464d25502c742186890bf552682047010a24086012610a029013427a805c0473891880a80988d4a7428506800b500b40aa0af403b020150101200482a145eac403d02066029ae35823201e02531948a0a34eab15b48de3201d82dd4245a0190114a450d01b80b5bbaba9d10a919cc40580424085043653503480805e055092b24057022c6807e0)) (by decide +kernel))
    (certifiedScan gaps 174592 175104 (eval% prepare 512 349185 (repack 512 349185 0xd54ce0000000817405f592c03903124852622023017000000042240263c0a01901078411d72760c500b008daac47009a08ac57a2a4f58a03e021a15084c40404104e54cd5428280680402f02443d803070818a0aaf500c01410a0268100f00b925082b15234480f4041dd0226d991a0e98100c0080580a68900f81c63a0e0010218101840516112548805a06280780968a6b14f098a0460100e412135040a70213082a5746915a0d0024d04039020180214035013414b8623e98806e0709501400ae32161052a09f830a04e824212c139509912a)) (by decide +kernel))) (join
    (certifiedScan gaps 175104 175616 (eval% prepare 512 350209 (repack 512 350209 0x160514146a5015c0d1014c10d3524e952a282808404a807a05c806404e80820949a3a94ebeda2828d121404102a4a81dc046d95c15080de0471500e00e9ea0158124027012a2b6d501440806e04886a52550066042b103c00483a480aa0803e0535d006c05291ea02b030800000045154394700580756d120910100b409500bc081220403804017811401e8100e010d122a90104b011d138473100b01b92a7803c026c2aa4a02f8243150de521403c0161905d408d00f00487)) (by decide +kernel))
    (certifiedScan gaps 175616 176128 (eval% prepare 512 351233 (repack 512 351233 0x23a785310a03c0100a80cd6a28af56204682a201e01149000000085121428064040350645d314a25d35a41e60109441006c05a99034c0a30a022835475d0b2a38c861c026012c01d014b652994c94299ba0bf025268751010c0806409100ca0448963550814a04c8e8ad4e89daae7005e0244253c0deae80680788082088f52207281d328a81b607f090140100540241a8405a02174815485d55221510d135511d02700c1ca24d090c344809a080970424a806a05280a00512a6203f813814100aa065155634ea522054014a015010a5969b726)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 176128 176640 (eval% prepare 512 352257 (repack 512 352257 0x9a85dc6693112168bd0ae4ab11800000050a59c7a105c16067c9405104c5502ba044c5028c0a103c41094b3528512c75da664748d126958a013c0c1e426a8060082a212a404806c4cb0b02805a0550d01cc0c2ba2dc9522e4f0662348879e058806a045007a0415c039404202343ec02652817405eb900cc09a0aa969200ac1094d262919201a0122020821258c805e05081000402d04d434901ac080a4040840202181e2572961268cb11c2)) (by decide +kernel))
    (certifiedScan gaps 176640 177152 (eval% prepare 512 353281 (repack 512 353281 0x132022011cb62b2c2a4a81d4040850204e019c2415f02440650216a025a59a85633402d041ce8094044d196640c202024816ac9485144467854e84000000201b021234cd100ac080580403a06d8721014408066040320374c9100bc080740a0891a462ce0a01e8102b01020c084853a16d01360709d0c5c2ad56683158469f00a40403f0385ea900b01016c040560234ca400000043658a1a01c0100ac1421a3404f020430110b191cc50951a03c8200b00806002414a40a70203f013a24a8e12dad8000000040168100f01156b04071033508056090da524)) (by decide +kernel))) (join
    (certifiedScan gaps 177152 177664 (eval% prepare 512 354305 (repack 512 354305 0x448a859a01a81010c080900b88e00f808500c01071c8456500fc091dc759bc016198309089ca263113a3433102301766a488855316c8054046ea00b80b67258c80600908d07000ad51209144408003b428f12a770d063810064042be02940420210f810158080580495f1b9402d020420100c40d544c40540304b21ea02c0134252a10ff81093160d029c0a10114080e00a68500c8111340520100ec0b23a148020c94ae102d4092014008f2204b811588ac12be9b00800813204945950a3)) (by decide +kernel))
    (certifiedScan gaps 177664 178176 (eval% prepare 512 355329 (repack 512 355329 0x10120099010808e243cae1f6282a1018c0f15b54300840528d74040350160a4ab7280cc05680a8086a624b403c059404d04473110a023028294c806c0434302b4030048402b02c452d01000b100cc0b9120290100bc0815c0468a8006495f26c68d14642b149e1101d008901140b9221a6f100bc080da044a4f0400000029a09c011a4512a6417f3a7a06602922405902a828942b8c807608e99421454900b00a503780991121e00f00d51a24030025571a6a01c012218caa0ca404e026)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 178176 178688 (eval% prepare 512 356353 (repack 512 356353 0x20438101280ee35380d70414309135402c045bcb19c04001b2c423104e44874e044805a08280e6044bd00dc08501c80b5b4480380401681140218100bc08144040a104e409005c433900c80be4214492025c09562b84806e05c48394806c0c2815805280dc046865b842a11a2c880fe041490444df702e93291354050044a2e12a352892335299d2324329241a01b814338680700403b0384449e404504028811498483c60488d01bc1628a5803103e889500e80892305694f80b0912232c9c1403a050428100082806e0b081680804f033508500c40993a648ad5484248540bd0324280640403d04f)) (by decide +kernel))
    (certifiedScan gaps 178688 179200 (eval% prepare 512 357377 (repack 512 357377 0x257792620158272a42805c05f596e140690466d353c27a824c046b5380000008c8cb804a80740403404194dd0a791a2046c08096040ee026803b02015811c242b514f2c3af72806a06d16d2023011205281ca09202451c495260688edb2430c9172153c5afa6c1404301225013408110096807e0708a0c184a100c40b501500d100d808e42d424c0202c816395921323a1013c752bc000000454280820911d128011943689006e04d212a45c82e006280a405f2a0ca0000000fd0b68858f82a85406403548e1051c0b272a)) (by decide +kernel))) (join
    (certifiedScan gaps 179200 179712 (eval% prepare 512 358401 (repack 512 358401 0x337a8db47888074086a101e40c8b02b5144402c0205b81da28b124a0198100e8101540ae80d80803402356b922141f102054020aa44da015810144080d206458140330238f2500e00806207b092ba66ba3a740320207d011ad4b492a4548e00f8099ed9a1458ac40590215521322d895a2342000000100b80805406aeac202a823a27d8e0c2629d6a5405e023403504a40430202301010410a7be8c857c740a402067011a0228215b9300580cc9504c808082098b5120fb0100c408e5a6c7ad0158139ca54480a00402d02547d122b4c9d017c0811c0c2b572019012a093011236680780)) (by decide +kernel))
    (certifiedScan gaps 179712 180224 (eval% prepare 512 359425 (repack 512 359425 0x2ca44a971208d823a68a58469959202581a204c02043c09118dc0b15a942bd43280a91c062009078644150893a019830118080d80a0d50c940320246a808c0452d341bb692bf45511bd41160205e821265ab0b0add758e0853240000000aa00ac0918b2496642a86d95a857f7027b4c5010c08098088f5246802a0203581244807502016013cb8b0952d9a8900f80c174017015c02a01247428501a8081ba0a89892a930a09800b0e86b689085041809d3bb5aea5a842917a2)) (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block229376 : Covers gaps 229376 245760 :=
  (join (join (join (join (join
    (certifiedScan gaps 229376 229888 (eval% prepare 512 458753 (repack 512 458753 0x1ba445bf03c40dd02016010a0de8200d80808600000000da1a7809803456b500b01654a02d013b14491823c8c55278cf543f4485a20158100e41211a940420464ca212030012ac6f90f0491216268216cdd4a033827dd402b03c4ed504675019e043855478cb51214c9500d80844809288f60803e0206e012a2a3092af4075050828d01d8080b2086806e051465203d814201e817402c016203e8212a60c501280ae32038031214e95012c0ba0a01f014162d82b5480a808ad16b2406e0484080022828501200926214d4d0a023811aa)) (by decide +kernel))
    (certifiedScan gaps 229888 230400 (eval% prepare 512 459777 (repack 512 459777 0x24234096022151ba52be1a0640105681190c980510202c01328403104388d5bc44b25592111a240530201b02220b782621802b0201701123989500f0103300ca808e0410107c4c8126048a93a348896a03c82132729192447490a8440bb92d11a175094ac44b20d240ef027868692574d10af000000115e2e54a6231404603340d803e403202e4c920ad802c02683190a88499aa7a52600a808572018816a07b01fc7802d02019012b4470098055111514cbd23340500203b81256)) (by decide +kernel))) (join
    (certifiedScan gaps 230400 230912 (eval% prepare 512 460801 (repack 512 460801 0x829e0404e02246c93b36c8e9aae60100d80853b6b69a1201d0105a40ca00c40b523387005e0448226083161202b81843403802544b004148991294280940c33900cc1005a0446a958ae1a1708188080390229aa543374fda4152809a04c950f9808d12a4880760450d720be811088d031c09150b21102872a0210122c568d53a249434929634630d52794825209eaa92148808a08c9a0d242dd05fc0a10440105c26469212a8f006404eae4294481020)) (by decide +kernel))
    (certifiedScan gaps 230912 231424 (eval% prepare 512 461825 (repack 512 461825 0xee32950992a3405c0161ada01e0142019813a25ca59a0278194142d13be9a995c036010264115421608072055150aea485013c0891a9402a04a40a004c40710214038038408f02028026a2802c029609e4226c85dd654c92a066026a1687845ca74ad4d592a36e8222286a102bc0ce01540a5c20268201201a14614d1e0a292b50f241094ae4a9d92940c10444a9a6a05f0100ac12a0800000042913a15ca100bc091086012e1454153047402c02352bd4a018013ba60a6223402c049448166000000018500d41014002463a44e5242)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 231424 231936 (eval% prepare 512 462849 (repack 512 462849 0x70b511219ea03f0174f411963f416b027802d02146c932d402e03784808008289053c080980831490ebe00e00805e090893bb8899eae409a031508060082d52a74449b5705920150112a90c59aa876902ac0487429e1a01a020a388ad6bc670a1aab4851202881035c13db2448c500f408a9298039022508144042806004a861ac6f064a0a7812a034020a644923201f8100b809e320168114342000000100c00d9ea37f1112ac2fe3a4248a0e881927)) (by decide +kernel))
    (certifiedScan gaps 231936 232448 (eval% prepare 512 463873 (repack 512 463873 0x808a0897d1284af11c6428a236154c880330216abe2202e0100bc0c10124155045c0a1fa016028295efe52b2c44548ad01401390a101030ae52a13a0200212556c904280b55a142023a033021d140c602015021228c8503081211125d0a440990122154015814a05f8112384aa5ba40330275058020ac0253d4648f92b901600a634017020a2ff0214548ce3120d0c243360a16c48286c500b80891c440490206981018808a00a80858c3457900b805816d0d280000004f0068066d632a402c0484372921)) (by decide +kernel))) (join
    (certifiedScan gaps 232448 232960 (eval% prepare 512 464897 (repack 512 464897 0x2050812a01a814dbc0cd88000000708a53e4c8542a80430215081720528952566c51de40480284aa11e440d804c6a824404eb902e00c1423458ace16291fc019012be243c5802c020338153ec7006608cce1678ac2420238126157751277ad1daa48824604ef5d48402b020210105440a91201b8101b80809a04a8a1a1585814219024802c02d402e05486b70a7b68126590b942740380254f41680000005900780806302022016201b811201c03143911924344a500dc0aaea458807606e8400000042)) (by decide +kernel))
    (certifiedScan gaps 232960 233472 (eval% prepare 512 465921 (repack 512 465921 0x13a021810318125ea0170182016013c640b302049011204082e217d00840471942262805c0434402a00000011a5a038010c594806604e9512445050a04f01b224057033402b02058018a031019214fa92a78ea11a459260aa46992c948810204c80aa0807902a408b038411d04578aa4c940770201b0144d00c51a0740122462805404e8900bc1352424aa502181b14a0418101880861a15d5692018011ad5506123406004037818c82c222428702030823474c806802422182822608480a005e80900)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 233472 233984 (eval% prepare 512 466945 (repack 512 466945 0x58b501580a91a26af000000020b20200a809116cc081b40407501200c009eb508880b56a02e01b294c808e04d054348c80580a08612a80710494480e20448d220158202f00c9345a480b4057210800000050c5022014653170806a0550e05dc085f60509c9003a0399085ea03a015a140720444050047402f0201f01026c080a202c3a44a80620548500b808e3a01a02ba68280de0d295d4185ad220280201a80c122018814a018016aa542b1407602245250ac403b0401c81082016e3204581da288a5fa15b810108089dc44d059a6489503480e901a008e00b8080c80ba9782e)) (by decide +kernel))
    (certifiedScan gaps 233984 234496 (eval% prepare 512 467969 (repack 512 467969 0x95b485bb5ba25b0d15542ea1203d817238a9aac2240a14092020160100d819a01380b502b00d600a80b53202f014a2b8020cd4ab512017810a5403004023825206e0100a8080dc0571a1a65f16161408f030c280ba05f1d4a9a0c12ac3c0b75cb23202000b26a1624fe821a342a090cce23e712d3401e009080000001084410d01700882405302b42806004cf5036808a00c8116b624f1601c0080800879d83366896a288913de40a0040318112342be04655007e0b95503f8085423405002549625a255150a75d8a331)) (by decide +kernel))) (join
    (certifiedScan gaps 234496 235008 (eval% prepare 512 468993 (repack 512 468993 0x7a80f80805a02140c202e4ea11e0402e0201680000000401581220198201480897206f815254046068829a52058a404ec4853a03402b1205247931522043820a4409f0265f61022010e0a8243399ca5dce551e84a6685d458acd1201d810148089012409602ec08e9a01e00915050a486ea620ab010410089bc015028418480ce04042020160103b4080a00241594e86fba2c143450702c6a80a806c91016408a22c46e1a4580a802188a61c8405f038402d021407802958805a0242203e01145402a04345166229f8100b81095627a992215a806a06cfa0bdb3114a01f013cc)) (by decide +kernel))
    (certifiedScan gaps 235008 235520 (eval% prepare 512 470017 (repack 512 470017 0xbe4404001021c1007a04e80ae048805a0453b12c770d00a80c5420208100a80e502680cd7bec09ea204098034548501080aa3c01601019c11d7ca40ff016250b68ae14c0330101800821e0673104700e502080818205500a40829d116091403401015c0a17aa9e899a142a32a0e4811349489b20438100f808e3202a012b9548df3d405a022c6dd76501009a046d5fe019013244ab1923402d02e44b300b4080920412805740db0208c810c015800000002c431142a44582549e33ac49d6a34500c2056c50298080780545834eb70a3)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 235520 236032 (eval% prepare 512 471041 (repack 512 471041 0x56528512340840424a8c2c065055458cc51a5473900c808072098e11202281b3a6ea9ca155ae00ec0959a0318102701294c29e8130056b58274c920a5513d34884a57234aa114f46e5a42742226ca1123403e02d5d090ab80000000172a489e1201781a2b4c806808e855ad40fa03a5911e279895018007801c01421489d018009cb09a604340dea2540b00596b19aa0190100fc08d3a64480bc04281200402b03762d1422412f0000000082c1226410105e4280d80469100dc0b10154100ec05b152b0)) (by decide +kernel))
    (certifiedScan gaps 236032 236544 (eval% prepare 512 472065 (repack 512 472065 0xac9522384850210139011c0819c0405505a45073ac4e80d604a81300809c065a711030c058152a8f3c952584ab501201383728054084a94aa8a9ea265c8224044de00a80584608058052b23a652c1bc4428a92021017646f1d016008d00dc08e44343640202301f20628206e80a1227c0808404031035403602349553aa40b40625386010812d01740a5136406702440890225abe5a026011a0150103c0100560429900e018a12652806404f126202701aa540a8021407a0489689a49c03f061)) (by decide +kernel))) (join
    (certifiedScan gaps 236544 237056 (eval% prepare 512 473089 (repack 512 473089 0x3c625404e036531e1203f8101d80814a052b93206d011db402e03150b92401d01f4f888d00d01011004067023568a1a0ff810158092ba01501010c048594890a96b4910a825604a80780650542e48e212abb00c004ede140238196241030201f026476c489af008405088ea09c9a010c09500b808e1aac288d60448da201981324808082040300268285018808a12946807208c9a1c140eb0204302629805a0202282f206781022809e24020815c1828140042a21aae50094058e22214034043243a01701ba94e80540403702e5f28902805a042a17a01581d40198117f)) (by decide +kernel))
    (certifiedScan gaps 237056 237568 (eval% prepare 512 474113 (repack 512 474113 0x2883556ae46833e049851a1431c0248f2143456482403102055811a01e0100dc0b19cc7a80c00832142027830a05080911194a01c013c842809806c966d6407f0246f0a2a4ca99423891d0c6013d44023016a08601641402c021402e012211a0012d3c87881aa0448078048d69a82c00dc0b900ec09a120520311251015c09101540806806105c8000000d2808008280f60489e42015030c87c9d11aa61a169009804a9ae638385b31488ea4e5a9dd485082260c02f03647158233c12019813a1403c044402b0201701141)) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 237568 238080 (eval% prepare 512 475137 (repack 512 475137 0x20f3418b02c57005a04480560407a0201e811414891d22058101c80dd54b802e02015814215f0e5b84f429c01581138848536b6f09aa155ad0a01b011ec5c806804aae24033810a028015ce40370234b894c8809e03984aa5a282c5012408dca2a080740414c023c2a69c5c4919a5693500ac083a4084e9e2052810a01d015a98e80c808b212268eca00b00805e0408d02285a9072c09e363948519e212ba242246c80b205280600a6b90a14e89620178100d80806808f00a4040430201b01344510112d403a02f431e00c00a662151851a2)) (by decide +kernel))
    (certifiedScan gaps 238080 238592 (eval% prepare 512 476161 (repack 512 476161 0x2a5048545b50434c9a127bc810e058999b2408406e402a02940e20255d166121e1305d8a0b79c81080b7221254481a206c9d0a24074021408a02d4555015c0813402c2295505019411910a805c05e80f00a28054042919c016816269d262d4471256c8abb1a08582016c08a0bb756f13c406d022469903fc0f115a40bb0201a823c02b0102ec0c8b02812404fa15402e02ba3708096051289058500ec112920650200c4100640402d04670808a09d096a3889a5c07d032a0300100cc0a1120210282155dd02a470d442488d3a9)) (by decide +kernel))) (join
    (certifiedScan gaps 238592 239104 (eval% prepare 512 477185 (repack 512 477185 0x409d032b089fba248227a81da045150afa50d01480c534f92b500f80805a08480a8088d100ec080660488d3445695508998bc449d72180b8047402e024405d0427d0d4295f41010011500b004828aad14047014b04ec60cc830a3201c814120500cc0a213a2cf4340330424087028fb015b6110b20000000a1022808d6c343061b852a11b250995c24d00820c4805e041d10264b99014c0fe629ab85680000008c899414a81c4067005c0803501e0a1a1409f020f001322888d00b41008c0)) (by decide +kernel))
    (certifiedScan gaps 239104 239616 (eval% prepare 512 478209 (repack 512 478209 0x102d811d52a47290a874e109cc0807c04c813e0488d00b0100ae064910208119123403d04148d11d546859a1403f02058823ba49a12ac46ce14f470903780898a01c010c0218200b008176091096a400000010a1b248ba5c46ace34649dc0704aa98a666817002c02f40581429e01001026e04880be068805a04044049403303a888d2a041021a240d5057403004545850364080800b2b0902890bd488500b4161acd90c11922d2a01b010a370011a0a58101981009808045057802c0215880aa0805c01600cc0b689028009e3202b027204a02cab62e1010410d323448d221)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 239616 240128 (eval% prepare 512 479233 (repack 512 479233 0x6f62806c084c916297192b75085026813d9202301a401f029d341c50402d011266c58342bf0201c8112140340402c8112156890a0150101c40857387a9d32c5386336c57e12063013201e01ca3808c029428ad0040440201d81426802d052450d00b0080660402b0228c9504000c233154b11201681e616f017c044a100d80b95ca4ac9123ccb5a6019810d941ba0201a82c201c024920a22d406c04142990dd510d3201b813d264a502c813090885248668501a00f6822918d00e41805404b950100085522240a01f0101c412d00f01009c084850358185b0482260)) (by decide +kernel))
    (certifiedScan gaps 240128 240640 (eval% prepare 512 480257 (repack 512 480257 0xcde29404e02140580201b0114556809c084951161a9c84086042828542b40380401c817205f811f280a0b1680660402e0424050020a5812d75c8b424557deaa9292138a4850534102160408602142a513a40330201a812cb448fa2015812214a911a03c01017809d00cc08088080ba0201d82a4544817405331ca62c14f4a95a20168212abe9a9a292a17a583292a04d01bb9748622211220228109e39752428d1a04b8100b40808e07cc962019010418095fca403b03f449901a808900b4109b3a83590a018810a2802d055)) (by decide +kernel))) (join
    (certifiedScan gaps 240640 241152 (eval% prepare 512 481281 (repack 512 481281 0x28ad4e89019c1005e0802a02682aa324c2805a0888278096990a82400dc1192a015011c015812229691011c089744531d017c0b101f41213669c4801f82126403002b40560424068043948500c408a1c88888f00b2fd2a34480b8040460214d2134036811202d8101b813e5296e964402f821344a80d4056eb1418495021408515152ad00d409a3a1a048017020a01d813a57d0d72540d904d44a500a810d128668088024120c8022a06b011e45c8500e414d937489e01000805c0c285f294a8d05101006c0)) (by decide +kernel))
    (certifiedScan gaps 241152 241664 (eval% prepare 512 482305 (repack 512 482305 0x1541547a58e9a0c852b8914da0a1405a02048810130104b08955b24e99024c0b154018023a0808101100f9a35488514017814424771068448e00d8115aa490aa52021010a0578162d453e121402e06daca514d8cc50e2e78a0120080a80cc956a016011ac4081000988d02fc048940390401a0114a40530546d070a015818a240b600000000404d02a994582b969a453888188090a16b04e9a00fc0856284a9d4ac403d02282d900b41296234098069954d3286080a60448d0aa8ac90a186b56212432025017ae)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 241664 242176 (eval% prepare 512 483329 (repack 512 483329 0x325a8d14190a5017808054068ea0a01d01011c0000000104d4080780403303440c402184a901300b59a02b820df40bd2a0170101a4122a354042045a8f14245abe00c80484403c0121500b807814299c27c8ba0c1530e4a40000000c97201d81425409804142a11401e819214c6302f8ed98bb4cb0b0f350a84f292a54858177411222432131013da4442d403402343211a483296ac448b121406f021340142948ed2a68b19e279495140188101fc080a4090000000212148aa00b4080e8098c5223432de2c5d0522c62fa0170080fa0)) (by decide +kernel))
    (certifiedScan gaps 242176 242688 (eval% prepare 512 484353 (repack 512 484353 0x1025019972140d10201c81b120501e80480180200e40830c0402e0203101242448a0a64281b405eb504f0155928670064052869265136523ef01fba52581a52d01200806c05abeba680490401d020ac4500a209280a2084b900bc09100e409500d01150c01501013010d6ba82e93201b018a2471101140ee1214d0ea425a80bc04cbd02340b306d405002b3501019412195148c501380ba00ec12511581005a0803702055816f041232264306d2a429d00dc0806405e9570096d11a8508e3960aed2242201e0200f0080a20404002499054203e8091084e00878e321)) (by decide +kernel))) (join
    (certifiedScan gaps 242688 243200 (eval% prepare 512 485377 (repack 512 485377 0x185b725a817e0402d0401d0114858480180112695891b2429aaa029821c0cd023201d813b25c9525a9e807004f3162a508a0c26895122806c021459daa357005a0469100f80805a0403004643005c04c8d9db8719014808a4a1040182975050c84ab9e401b811ae650101140a800000000000009a854394034045407702847093225fc100ac095341477e0214482642404b0207481525402d04e40540425280bc0440000002a4059824201b8101f81007a04030021510d46100805604092020188200b014d7e440b40215a833c090b9627)) (by decide +kernel))
    (certifiedScan gaps 243200 243712 (eval% prepare 512 486401 (repack 512 486401 0x1227c89a62c5100600403f02313010a03381d328319ea466be12017023a9402a02a6a9a3365ea500ac0809004b31ca1320182122810270080b2058aea355d1d01c0081960402e0201a810ae00d5623449e2228051021416203750be820198200ac0c702181167294b0e1584c815e0405202f551df2148b5a22802d03a98fe1214062000000006aa0b02f6121871622015830cc4b3004062812a031013a7403e0201f8101180810a06d094204a011d17080c20988a1b74453042c02a04c48837404f092a9)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 243712 244224 (eval% prepare 512 487425 (repack 512 487425 0x859e0402a01215177408504640f504a4c8060044a51c44aa90a6420502948bd6a04f0104141007608485bd844998207d8202440da0b1608901040e972982c122388852a01c020178096a3db28d242568070040b402146a62d15a80e404280580802e02f62890ae4d052c132013164afa04481527b2d89068505c408068046819c044c12800000064aa1a09c012ccba96226805302b41110472c521b14d4ab9f1901dc0484588ae4b405802f436102a4060051403f0201a815217e809e05059147006808b00560)) (by decide +kernel))
    (certifiedScan gaps 244224 244736 (eval% prepare 512 488449 (repack 512 488449 0x4880a40448d00ec0a11c4533924e456d80000000408f023d28101100c2bc017811474687f40548eaa34a9100e409a5c1c6be7d17cbe14388b500b80806a05700f0048adec0470192340d807694c501f408086040b004962f174016016a4404102a8f6101bc0808c047222ac45007c04077020190113182f902bc0807c05eb500b81115492413d58ad94d52488968500a81062a5ae8a22942d40274f4c91d0d00bc0b100d40ea161407f04a730056024323c381fa546280288700b004284b408cb5920160100a80806e0405a04654805a0)) (by decide +kernel))) (join
    (certifiedScan gaps 244736 245248 (eval% prepare 512 489473 (repack 512 489473 0x417ca13b187052a8402c0415aad00c012500c8083b60802d022469105340b55394049020c88092080580404905640320161d0a386810808a805604032012053c95321135403103760b9ca88689900802c02462a090681e6061298c2608e7228049038403302017013a26b094a36d151360056042da00e409e331689d4a557005c044f56f740a900e0145948403804d4285c4740ac0295f00a6044fd00ec1156375c952c2428b3517e9d00c80805c04f0a1a016012a01781f12052201882a2574807c05aa0f03b1143)) (by decide +kernel))
    (certifiedScan gaps 245248 245760 (eval% prepare 512 490497 (repack 512 490497 0x9922a58e5c1206e2b6c80760688062090bd2120056040340216080ae0423e023409d0211a02010c1a916cc0808406499ea079018b1488d00ec0807c050d90318880e60550d522440a95648262a11a1435c0401f811c640f3028804c02018027050066089005609c8514147121aa57510ba9a807800000000a90924100a808d00b40f500b00c100bc081bc08c805e05480e404880620805d0254e807804e80de041160295500a60402b02446dd345409703740b8041848501980ee94590e10180105011809e2ac7c9b1ab243a1405a0201c82a2e40690214ef91c78c9600bc10900d8080bc06cad45e9680f00)) (by decide +kernel)))))))
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block49152 : Covers gaps 49152 65536 :=
  (join (join (join (join (join
    (certifiedScan gaps 49152 49664 (eval% prepare 512 98305 (repack 512 98305 0x4015810a2b280c60403e02540620278aa100bc0ce012808512548cd52340b4025416301215b4059010c47ae9021410058040ab02d402a036590a2a01f0100e80cdf51a2a51420000001790a0150342d86c553c4b00d4074932a02f82722429e4a55880a206500a208a8505a411134b5b006205a80fc05689431489900ac08900b8048142806a0402f0247f006c04a81de0403d0201c020a2403602940a003b5ed916282c542a5cc542375459c67aa17af52995921500b4101b805a85953)) (by decide +kernel))
    (certifiedScan gaps 49664 50176 (eval% prepare 512 99329 (repack 512 99329 0x4a8060040e204042014a846b92da47050c8403702343617a9407102442aa538ac891c2488062080470424d06362430912a0d00bc0bd4c88081f2569957214b110b251891264afd32aba91aa01c8201180b5933c6910a01c014204f8101941111295480cc077050a44f3d1202982bc8bc9e2c45aa925686a51266891faa45e5540178142e)) (by decide +kernel))) (join
    (certifiedScan gaps 50176 50688 (eval% prepare 512 100353 (repack 512 100353 0x2020011245086460870076058ecb002d04a7078342806407729ea01f011a69201010408500a808058083118254054022509e5a286f53288c8564a405b020c3038a01c82d2660806c02422094021b548bd1a01b0122964cd736406f04254a94a4245c6430d12ec0320404681021010e0c04801023808d345429d03100b542141fa0402a01d40390105040924a18c8a0a76a911c2c8990f9c0c22227d03560802e02016010a867009c062f11a240900214453048)) (by decide +kernel))
    (certifiedScan gaps 50688 51200 (eval% prepare 512 101377 (repack 512 101377 0x214d2112248ad00ec0807c0405104242897c34067028c2a9a219682ee0405c0121a3a02902fa03c010a2b291520a082820da0200b40b50184095011011d9a5402c02486805e04066048407302a8037026403b025c8a633c47692a78dadba02f810130159018810d3cb828076040cc02c8c8d13c8480b204489011c081ec0803802062024402d812201981246403805068e200e408975fc08574d62a12bb63150af81a4022928900fc0805c07d45017814100b415909000807e068db145)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 51200 51712 (eval% prepare 512 102401 (repack 512 102401 0x14a054825267880ea0b54d12a40d702406811aa40b12ce1a448f3028a6ba4e141960201e8262a0000000a58206e811201d81040810d1a01981e2243266a0298107841028604c805e040980498900ee0402e06067012b862ba0a1869a01e00910120126335402d02026022ba848532a0500dc0807c0574d243ceb5068808dd297d81220208200a810d0ab80805a0550066042e100d01158a0250102a40997a8410904c4d006e049013805a8114098910c24289017c0805c0550db519087fc094806c040330349889431)) (by decide +kernel))
    (certifiedScan gaps 51712 52224 (eval% prepare 512 103425 (repack 512 103425 0x9d2a15f32aace4853ad4030027805c020198100d809d00b00a6ea476a994c629932060810a041010c64c863a64a806c08c80d00475d12176807c0402b0201d011c1b4806a09e8923949098a2c034020238214c3c0a4e0e6335403b0120d2a04281128b200000013a1c2819a0848e180ae8096048807c0629e262404202021811c017017519485fb4589d724440a1db012a24b9b02246990290105ba14c80d00a4c564294897305ea6cb8)) (by decide +kernel))) (join
    (certifiedScan gaps 52224 52736 (eval% prepare 512 104449 (repack 512 104449 0x402b024c3421444a8dfa32d813aec7090a44699aab9c86a8040fb02772e13a01c81329608d22d2c0a03401ea07b01017414d1e356b201180810008d1e0aec69500a808d1123a6201f8141e0e5298e8900b000000002e4019810a01c812cf9f192402501025c0b11aa403402567006805f3402150a93374cad2af83152275ad900bc0d914240a7024405004982f503f40840000002e8cc542742c900ac0807c05b05349)) (by decide +kernel))
    (certifiedScan gaps 52736 53248 (eval% prepare 512 105473 (repack 512 105473 0x12da7075455401780b109d0a692809406295d2a450a54884aa0448f2605099892250c06c811a2803f0224231022802b02150ea42c402e027c08212940ae03644951ad46853a019818c094811ac82c114049021c02781ea01901bc24c8500b40fa5a5588d5227a0c642ac0214715626ce58700000012db3979b5023011490e8d0a26f590118100540242401f814a40000001110a54eae265402e022)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 53248 53760 (eval% prepare 512 106497 (repack 512 106497 0x413404f58814e042000254e8e2634afd01000a6220198101780829a08c8158050892c00000001512a03e018e55f0d020c08084040690365c92220789505241c114e402b0288489b3900000009a420cb830a0ac0100d00d092a850480091d3d0000000806604f007c04a8a46542892203402010c08500c011e22c40f1026802d020c6829a2fa0124842bb0201b0100b417100f014d015c0f10d4c10643148ad023c0bd3201803ea160809604036033549daa84b096a7a52091892ca023831b54ed57c4)) (by decide +kernel))
    (certifiedScan gaps 53760 54272 (eval% prepare 512 107521 (repack 512 107521 0xa10a968ba544449a2c24a8062090b1822b19900bc083dc086a900e4114926cd0d680f5122405f0315d0600d00c69af404a04240600244127033404b0284e8501000916c1989500a81313249680f008484902865a0453d546402c0226e9244b4ca72c03c815e37280620403002840320234509ec26c8056067110264100c8090954a024820ba4a9e0374d2900b8085527628170052fd0180080700529100c00910a01d0101441490190105049c08e5364485a22)) (by decide +kernel))) (join
    (certifiedScan gaps 54272 54784 (eval% prepare 512 108545 (repack 512 108545 0x203b0108141006204c891a0180112148ad2b1402a0238e9501780a900ac0827204268040288172166ad0b8a10e8bc40410201f810a03481f2285d52a01b0102040808008a9d1ab805802038022a240db05c72929a6404302440bd0465a9933bc945068c0d94484a890c03c013c25a810c046850174109183008d080000004037030552d00ec0e1fca403003340ab0203001ec480c103aa09d2c03981ae15ad9026409a2c01b02523)) (by decide +kernel))
    (certifiedScan gaps 54784 55296 (eval% prepare 512 109569 (repack 512 109569 0x2725704834d00c4086b5012808d0af404404191007a044854c100000008dd2242808205a9a015004814711aaaa6b5e4c405c0446a88b169100ac082080489512f8058012212b0471133d4a998004d3902781a6822403004051813374e5858c8d12352992a8848a0f0402b047cad5014811932b50a53dad080880889500b80000000243a24b2078014a04e812a01c023c01b01012811d02a00898a02903c205203120218101241411424884ea048807a058826c0802a0445b853594037043ae8903580dd549)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 55296 55808 (eval% prepare 512 110593 (repack 512 110593 0x226e4855701640429105601364a290c102fc0be6615991d284a807a04515823848d2bf9145015c083be09e811004c7874b25322218108600ab3a30000000995ae40690285a83dc0468d0a80149045c0b212654806e056de00b009900ac0b600a80951c34038027529222284c705c83091a26c80fc0868078046ab2cfa895436402c03cac806806abec402601fc7649994990de162b1150b0cb4d01400b4b02d94418c952394491528)) (by decide +kernel))
    (certifiedScan gaps 55808 56320 (eval% prepare 512 111617 (repack 512 111617 0x404a0218e8115f40ef0237a805804c910a24d192a02f0242196011c14a816201e8112a4249039402e029806e0201b817c24d4490685015808d15541c10434138021673a1ad40520298391ca4403d050403504e6a91125d9714a9498501e012d520a2018cc54841e0416503548ad02cc0ba0b400000008084044e13aa82851425b3200000000569a00e80c152025010b8770900e00d19a24a8a6c22462d)) (by decide +kernel))) (join
    (certifiedScan gaps 56320 56832 (eval% prepare 512 112641 (repack 512 112641 0x201881545733dcac51f004544805c042806a0848601680ba1216078d5a819c0bc8b6a0958182f404004a9e88248b102700a101500a5aac404902670b100f409572948a55a021836d44c8a3344eaa2a04d8201700f52206c819a02082d37803202246805608c807e04d5d016c0822a0408004041810a48888ce0440e02b448296048854268485300808d42440d7024413205356851474a806a05d1d0a0490152e8339ca34a80700)) (by decide +kernel))
    (certifiedScan gaps 56832 57344 (eval% prepare 512 113665 (repack 512 113665 0x1722a2b1ca01701034c0b954342b0932ea4a240fe027744837800000019288b0080062b57628f2d01fc0891e84a910444081f80a8807208715ea0158104400a2a380000000806c046ab227a5410a3a0896229e959a684a58c1688d00b81191520000000c98e45d112a245690ac5a862a9404204740380444a81640448d00a811201440830009295e257d0600cc09d9a9)) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 57344 57856 (eval% prepare 512 114689 (repack 512 114689 0x809005a91c805ead25300809c0ca80620549900a80a500f812153358891b67880ea0a500b00404b0205882222b1354a04482b2a9095217c0aa00e80a500b81005404d050c5c2817208848343805809c806804e825e05858152a1322cb0ac80000006f09c2442c101c01007e046a5d2035814203c0142b40400634fbf02340a4020298200a80898cc405c0394062027550e42898bc91cad2c58481860405802026810a01802ea148ad920d5010b2)) (by decide +kernel))
    (certifiedScan gaps 57856 58368 (eval% prepare 512 115713 (repack 512 115713 0x223a8280740de895a015010ab464868a9a6a02f823d76686de00000000a9da282808604d008004aea4d640720201e8232d449d00e4080580488274040410469a8a010008506400805a04e991a45d8a0a5469d018c098b0eed0c036824c025814202e813201c01a2582952338689c2a41590274ab53161d00a808d35584808c0473d0af01054a0448100f00b54203081945908d200000004286d404eab73f60de3a57f9101340912a020024a02981216153c54287580403e042)) (by decide +kernel))) (join
    (certifiedScan gaps 58368 58880 (eval% prepare 512 116737 (repack 512 116737 0x14a5a01a016a0728200c40d522d48b2ba4120213968860a8d2a900cc0b102f408500c014d01980481668926e5e8914c82d5c202c8253d789d09ac0bd00d00c500a8049a46b143640490201b832a0318192752e1b23406202f402d02a889100b4169322848d5274c58e404b02c668a00b40ba0a94e9a729405e04025015401d012a89d6d019c0911014085b20158124798e501080a90b8470922030813214f0d13d608e4684b9d00c4080ce046f9722475eb35)) (by decide +kernel))
    (certifiedScan gaps 58880 59392 (eval% prepare 512 117761 (repack 512 117761 0x48cd2a792e13c2402c043408204059010ac43157206f00f0a80d604a80a008280aa072896a4413d06444a5052c1693214030021b081d120d00e808522554b100a80811a042897a5611f1ce40bf02a54b2ab74eb94e14700e4092a9020c0ae01d00a572b92f900a808562246b5a75808a02542c1fa288a83569c7807489ea01e82da01c01125069254d007e082a16201882521869b32b44912ac498d0424d154c244b9523428a74040ed02a402b028)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 59392 59904 (eval% prepare 512 118785 (repack 512 118785 0x246700f004500920245a03b0103b41617352c2ab46851c7c8f59a5750d43596da0c146ef024404d032b08170041120202601335407a02024811445325023c0e13d1412207f452d00fc080540405502ae482d2024622431901d80ba12018012a0bd8100f80891c16485555406a02038810210049282a572077817c4804602034829a541be0258a894a2803303d4888c80871101a80814804052023402a03297058a6d08282a8295c4c7ca55a68b690aa50890120106320af811a6)) (by decide +kernel))
    (certifiedScan gaps 59904 60416 (eval% prepare 512 119809 (repack 512 119809 0x2449008c041680201e8124801650a027019a5405002375013604280600b7054a54e8905700d517380ad01700855af4c4904c8d0b45549fa2c29ef21409e0401b8162242853202a832214d361aec2806e0775900d80ce012810a9b6402f02029010c740300458448a404a02020821a37a808c04680d806080e604512b20458201b40ad02000486589200c00850260105013c0a1010012182f448cb037363152913214045030528ddae)) (by decide +kernel))) (join
    (certifiedScan gaps 60416 60928 (eval% prepare 512 120833 (repack 512 120833 0x105ac34d5142019012201f010a2242201c01bc744fc026a389014c0808009f113535c8d2c64050027a9096a02f0100b414a0a4864824a8264040500264ec890ea14bf44a552651055a483250bca45885280cc084ad0dd44a23297d19161708e220178154a40be02754b1c214d153a556b5220a901b1609c2017813c64036020260200c00498409b02a4d15dca8e806a08a82240c3422d4530a00cc0814e040460444c8a0a462812a14506120248101cc109442)) (by decide +kernel))
    (certifiedScan gaps 60928 61440 (eval% prepare 512 121857 (repack 512 121857 0x1051c650893bd50ea035c091043c0809c0246a29d021004a88b0c9122252be2164090497ec0448d0a28881360407202b55214214c872c06b01ba04f01e803c0a01c012201681748528501140ca0a64885050009d62a868542f5d098c24030034805f02540410402601124404303b8a923bad485860414e0204e0090a812e0402a0259cb52201e81149468b02030813403301aa0490232ecc80760c2897a0729ac2053014ae4290e008480c4040890524708000000383c2a2)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 61440 61952 (eval% prepare 512 122881 (repack 512 122881 0x40368154b40f6029804502663093201682327570cb169535092813c0403702876b962a5491ea3a0e890c9d01ec0a90d4412e129404d036403c04484a53a69aa15a5c2000000200d808a46017815a01c0122148de5bd6ea0200828094040e505e8e833008ea90aa831922bb885029008d01a80bd5ce4280880d4c1024c0caba79e8782088eb1c19c8106040710268c911a95529018011e01381190a1a361e424aa0f33125a24035020190101201093a34078041405903d4f007805ca526140680498480560)) (by decide +kernel))
    (certifiedScan gaps 61952 62464 (eval% prepare 512 123905 (repack 512 123905 0x8c30083006007ae9029808eb22868176056992a027811a150be06e80c9c474c81ce0405604b44deb0000000aa485404f02e40ec048407f02b24241609a01441005c0849600c8085349749114484485402a0256a00000016a01581017809d15642c11c64e806808a918b8908100088896407c588c5060ba4a853c0402d0462443a4680600848226048885802a024402a049908500b40a500b80de1208681139405202b5b0086082b500f809a3c015020e5)) (by decide +kernel))) (join
    (certifiedScan gaps 62464 62976 (eval% prepare 512 124929 (repack 512 124929 0x9a0aacb2900cc0a95a0158102e4169010008500b809dd188b380b3435a017822324a80940479100b011b1a0318161e1112018812a85a891203380000000201c827360d0b44a8e00bc1158201c8242016014b042500725091ba2408b02a628500b0080b6051199266e8508f81861c1405f0249c9519e00919ae8e821e0404604455007a04a806c02400bc080580448a0a841b10232463d4699920168212645096aa405d02aa7194b044b401609011c09304044c66284aa514940400218319dc69712130a082f00405502148850100089014c0850c0)) (by decide +kernel))
    (certifiedScan gaps 62976 63488 (eval% prepare 512 125953 (repack 512 125953 0xc501240caf409c01347478900bc083f40c3017c059851a040020a051013201882344bc80be084805808e806804448750a59a6404602b988522e80485404502100000009992450d60a0350100a8080a20802a057458a0df596946141b104255010804680ea08480b009e8072040320214038039806a02d98a682558ae212114800000044cde3396805604880c20552e6c060010a02b011c02801573403502a8281360552e6201f81027410a0374142ca3558101100807a05c87140728d140198100d0048d44e242f5c4856f092a45c8506b80cdb29)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 63488 64000 (eval% prepare 512 126977 (repack 512 126977 0x232264808a0528902bc0909002b021428a0e1588092080410203802531402c0668a80740440a0318223e8e80de048944a04064020218103a80ee7121100e0078140920345d00a60c2781803202684a9e214521451408b02440390401901016010601080808e056b9018c081040410902186896a0180101c80816e042d501500fd2606f8222040012b08c86ca24a824e042584508f22558ee320de01850418c02033018a8417504a528a8a842806c04041042404a02740b50201e820965600c411901681290cd4080b00)) (by decide +kernel))
    (certifiedScan gaps 64000 64512 (eval% prepare 512 128001 (repack 512 128001 0xcf006804032000000008cd962d402c0534034022406b0286280fc08c8178056a1012c0bdea140630279efa00ec19daaf23030ce4d520ceeebcbe068805a084863a07a0242475216ab72b94402d812a8402f02840470474c80920888a3aaa2a1aa4552512017812a9fe0200e40a502e01aa7a01a80f20e942f807602286914c3752562283392ac80b402188d502041014204780740571112144850148080d00b88d623411404e427302c46cd340248200c80a55508b4d00f010064082a1028c080cc0408104496890b56ea8b057956a4057028802c0214485426)) (by decide +kernel))) (join
    (certifiedScan gaps 64512 65024 (eval% prepare 512 129025 (repack 512 129025 0x8d54252a503bc085e235a9900c01d5ea018020c6452301440851de55a5ea01f014a262d15aa2c3207981018809513646be241844814b1500b80ad14755230ce6cb900a810d4587288d00832d12242910a940815604d12e920d2a015011a68685e2a55ae6ca5280f206515259929509d807845c586c28501000d12ac5509506e53ab42bd5c275356a2969a2a024025206b000000005558de22e9cd53d44068049)) (by decide +kernel))
    (certifiedScan gaps 65024 65536 (eval% prepare 512 130049 (repack 512 130049 0x9a3cd90855228c811235abe9401d8090ad172446aa2228e9100bc17932057812406d824634af50230048259006808041028243c148a15201b81d493c5a1448d01a41221d341050514749120168100b80813604728f02fe3a060010168191d43573900bc0912c3451500cc1050c640400201981a2180450418499a234481d406a90000000227315644acd70c01b013415ca8a405a02d40300675a80f2096aa9202f0000000025406f0266c013ced09a3a03701526)) (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block114688 : Covers gaps 114688 131072 :=
  (join (join (join (join (join
    (certifiedScan gaps 114688 115200 (eval% prepare 512 229377 (repack 512 229377 0x896a046025a026022a5689d6a24cb5a20f78100b80a9243409b0201f018dc5c80d0082806c06a482803f021430d04b01050c017819a26081ee07cae00c008642649840000004641130308f092b4431912b88949229581e051d09f0501280be1c017021206281015c095362410f040c901b2d60891a2488d0a5008088042ad322c52100ac0852425ca12a74d1652031030a242ad332484e06347f702c42809008b005806511012409a5a7508066050bd32016018201f81648)) (by decide +kernel))
    (certifiedScan gaps 115200 115712 (eval% prepare 512 230401 (repack 512 230401 0x2242e100b40812004680560a0806c0c95e1201a021201e0100fc0919232c1a16099020c0a11ba4e80740402f020230109c0080de040d904442d004744809c05e80560806a04023829279535229448094042e12df4c862a028814b69c917c01a0132246850c340ca2a8670082088808c0671900f00856564d1d12b404b0254066023452500cc0a2b22868060040cf020190100b010e76986890a44280b008a81ae0403102196807403c0af95060c02881324e29e8a01d021b548c952a)) (by decide +kernel))) (join
    (certifiedScan gaps 115712 116224 (eval% prepare 512 231425 (repack 512 231425 0x100d4080880689522672894ac774214018816a352e91a1403a02a90807e0412f02440670208c8201140a2126829e1a2804a02d90806804a911bf5d750a01d01ba016020ac802c020d2023e38480c60402e02791c201000853c2448cf10b9347c6f64398c9504d00818e0448f232488652143e202680310264515ae140810684aa15a018822283f80b033d02000dd054808e3ae402b0339b7907bc0806c09b9d00dc080dc040710401b0100dc15d2a02181db248932c6)) (by decide +kernel))
    (certifiedScan gaps 116224 116736 (eval% prepare 512 232449 (repack 512 232449 0x2342998a4ca84520b6da42050021b18c9916b4681f00b105025c0824c0671d02700b942788a50120111eab80c90380000001690a276994a05c81d365b0900e00e2445c301300429100e00924c442bb0202d010ba014e0bd7cade40240115c5b00d8087009a0402e022668492287ca044dc0454ca100c416d6385ee944840f30208e8262018012a01b0101b40899401902729470090054a10a01a011f042570244aaa9c898a5120290300e808a180240a6dea5da0818100b009e3202c0101a01256426d005e082926d460806004916425)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 116736 117248 (eval% prepare 512 233473 (repack 512 233473 0x100d81192c01a82329b881240408804021014abbcc90bc46a5018005820000000d145f01073a544ed0a06581e614f0078042360208e016ca428552784808604030026709e921555d019c0d18235301017009f2449680c0044813e0e1600000002c777152049816aa49009e0488156040460278c811808289d63b4850cc4f510a020022a021014a242f23434d3d2af7480740)) (by decide +kernel))
    (certifiedScan gaps 117248 117760 (eval% prepare 512 234497 (repack 512 234497 0x4540c6021802a04021833a5589d7435a8ecb2444824d498b46c4855e270248c80980488176042a942e804303384e52c74561421450515a803a021413002d4e9dc21406e02780840122d05380d5b278036021488092088b901a00893c7552b0ad242ab475c05776e514848a52201a8224140410464a80b40804a02540580474800000012c8241a08d8230a80920a09a00a81092a01501db76ce53b680b30204581019809d33567792a01f81220188233190f97e1c0807204c808e040640207d8100b80ad00ac0809004480f604120021)) (by decide +kernel))) (join
    (certifiedScan gaps 117760 118272 (eval% prepare 512 235521 (repack 512 235521 0x4e52fd722949934b5a9e12b40650202f81016808d1a165150f3c0b00000007c404004152b1fc77ac14a01682422589100ac04846d2900c808812086992214f00ea0595801615012c08b1a0150120b01890a02f030cc42b91202501daaa69a05b81a502580ba3254ed95c01e812294042021805f03540d10254d01220406402286856b780de02e8b197498185da49699b72402a023403c02852e9420188192016013b1870e2a98d55c23488308058b52224048043acc4000000223a01040c0807404f1100cc0ca3c9)) (by decide +kernel))
    (certifiedScan gaps 118272 118784 (eval% prepare 512 236545 (repack 512 236545 0x82fe0405804262850aebb156a02a81712494a035013c76458662805c0403d0574d56025008b0c065111202a010788082b20a911014808d0130082960cb450ac4061023406e02794fa1acd684a6050951201c82a4942c119a416d04e00b900dc080d4054805a099469ca729d6b6c515fa578e92a84e95012010d0220104904811e047009e046fe0148080e8080320201781e4600000009154b8b798ac402d0202e017c39b91c2f52ce13e9a951401a810a1406a0202281127532161e29e48cc805c096bb12d588900cc0912a644faa)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 118784 119296 (eval% prepare 512 237569 (repack 512 237569 0x2940bc0203b01082814d54344962201781f42441f14715069816900f00805e0414602022812a49b008e052807406c80600cc80de0449200c40850118099d2f6080b204f8eaa44f33847a106129688d6a046029ae403505194805e04105040280100e012d2a8448060047cb034950d1c6448f1ac468a22644ad8a0410294745005805a89b203e012424d192b344782494d1a045020a1803b0125f5a5b101014c0e94c14053037242201f8102d8081aa06494f0ab9342402a02b0000001005804280540802b044708d9a5403a0244282122)) (by decide +kernel))
    (certifiedScan gaps 119296 119808 (eval% prepare 512 238593 (repack 512 238593 0x45aa2a15e84ec0571d00cc115826453f3c58481ce048ad3414145049803802190f51a24080900510500e40ea00b409e521416a02f8480e808ac51e8828a24a48a8908951232c62e968908fc080cc04680880548d1a898ba2428480b604d31a338108021210151e0d5a140690202e02ba64a8900b009100ec080d8098807e040e60528e80d804043023ce817e04f09f121924558956d191910bc413eca75c48146b53262c3c01c01aa36e829369ce500e0081c406e80be04889c20)) (by decide +kernel))) (join
    (certifiedScan gaps 119808 120320 (eval% prepare 512 239617 (repack 512 239617 0x40940204e031484abd0a4803603a4d122d27b005402400b40a50284119b6684b51a2437dd2546aac6ea7114ab8c960da5a7814e8066042d50202802a21f280de040450214280ec04f224ce408b0565ca61e350cecaf803003d403202e7f19132469a6a68b00600407d02d40540447691015c081dc04689520320108000000421403340af02e6f1b6208202011c0805e05e8506bc0a14a024012d258920a3aeb23394e80660)) (by decide +kernel))
    (certifiedScan gaps 120320 120832 (eval% prepare 512 240641 (repack 512 240641 0x82a60408604b5c8d1b8c2a500b00b15207f8103080811a04c8523b4919011c08d1a558cd011012d01480ad0cb4d1501c008054041850201d81d20468124452843205ce51c1419a02a4282f4040390203a01d2b42f90108094b04b57c442c500b809d00d01050a853329217280740421d0265d07229569e332403c07a4aa55454077021fb0102340890a7404c0218480b8044483408e02549014205c9502001294a245bd5294a8058048910e68185ba6403202156be6c2429a2b9)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 120832 121344 (eval% prepare 512 241665 (repack 512 241665 0x10a044813201701013c138b19350a1008244087015ce7880e809058362809c05ed9b414280bc08c8b1614a910134048840640120d00ac0bd00c010662b90b912019021a69b00640241bc5cde1b6a28060042be33286c5812090b44488440cc0214abba80574202d00c13425a80cc057129a01e01ca0178101180814206a996ac40cd02a40420304f223a24ae1120d5816ae4a80fc04f008407ce223994956000000044b11acc082fa0429a62750b544792846604f094ba445a01903d614c3d04280c90201501533890d00b00c19c747290200100720403702abc8500d811a1a2c500a00)) (by decide +kernel))
    (certifiedScan gaps 121344 121856 (eval% prepare 512 242689 (repack 512 242689 0x2016810a2404602244490574516a2015811a016012b14680680416b04f42a802246b11437c80ee040360210e80b10ea3ce5280540571174882a500d80834a0972109480de620160100cc09d3aace80560509d342403b0342444cc70601b008500c8080a00488d010c0890c28e860d650a51492c129477d00d01350c15519d4948c6126b3811a026012306080820ed0d0a02d016a54535103c1005808e81080572900cc0889208f0562960819208b1905fc08064056853c64037012163a36bb100bc0818a042b901241006802c3c1)) (by decide +kernel))) (join
    (certifiedScan gaps 121856 122368 (eval% prepare 512 243713 (repack 512 243713 0x1053c017010a28cd5c6029817c624140288114f802b0246309120318132a2ca579884ec067393317f49b4548b55ab910900dc11d17d010e22442896aac54d00fc08cb0ea5b4c670934165190340080c207d310c89485460f50102001520bc78892a45d1232d4d11342488e02c8089220518122b403d02682b92207b8100d410d0150132ca86c5838c81a00403404019820d24035020c881724405402e4a806e0508914242805a04d550ae5135220c28200f80954a02682543)) (by decide +kernel))
    (certifiedScan gaps 122368 122880 (eval% prepare 512 244737 (repack 512 244737 0x2288b30a01a020a0158102340a6aca7089aa016812a06c025c984913cc44807004033027405c05cce000000000000023ca0000001b3e508eb2543da03840ab0201a8213e41ec04d4f1d121468900b011500d0100800240c348ae4268e933a2258101d41112a35c022a19295a3f42806c046f5540410122ebc8512b5a911abad006604ab27a19cc932596a90d5c0000000101b4088c8044ca22461011cc42a205740ad8a01f01529913d00e0088168aea439a80ac05a000000116a404b024404702f00029c2c04202d8d8eea560aa15b)) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 122880 123392 (eval% prepare 512 245761 (repack 512 245761 0x8f2c01d0102fc0ba1c02c01080000005f2300b808288052805c05cb50e1e10500a808e01800e94b8a48a2b4403d02046011201b011ac443b0204d0100f41092dc0100ee0689502280ae01f00b52a168810a01e02fcd6b0d9404e8123040410202401e201b8112030823a840670384ab198000000806e021403903344951514c9d134405204015019207e00906b900c41210cc5095a2756d56204f81e2340840201b0104cc0928a035021ca84950a9803a0426a812c04c808007b8b0b54aba2c483490b4407c0415f29aa9)) (by decide +kernel))
    (certifiedScan gaps 123392 123904 (eval% prepare 512 246785 (repack 512 246785 0x5291017808a0c44680ce0402a023804c0222412442a15401f8212f650d12540350465d21aa03a8202080cb33268000000212016013c372809004681080802b056670a1354880f2045112a1568a1c01581dde2412f94a19d05495018011984184bd14165090a33c612194a3402b04b54c11b2d4806c04030021f88d033008922c9c983808a855aaa898f408480800406b0454480d20402a0254e8515786ba018009255382ce22028810c016021a19c026b04081043402b03c)) (by decide +kernel))) (join
    (certifiedScan gaps 123904 124416 (eval% prepare 512 247809 (repack 512 247809 0xb103d410901801319b39880a8042813407d36121a292f21803202d403804023811454ad8904c9ea02e81524404b0214a813804880de051666203882826c69e43a42b9bca6a84e80404d02a44805c0870076042170264040028c28d0a64c805a086d9014c081e40411102a46a5223ad052a03a823a082021c1451d1a01f81a2e448056067915416a807c04e807a02c625240a2118101a8081c205a8a3380000000863808ec90c480ae9aa50a305fb2830a088950130080aa096b93c2402f0201d81147c09d01001006c092c101d408534051010a4)) (by decide +kernel))
    (certifiedScan gaps 124416 124928 (eval% prepare 512 248833 (repack 512 248833 0x828e041520401601d2231816264c80740403404886b91a01581144405b030c33a329565824880be0405e020160232476859402f821294d1102880e284252857406685335a48a1a540360224e80b804085025403d0329a786608e32e59121b28f1600d80b5c578a968a58e81f8046814a044bd2c156b603c00a554fa3007805a9151140b14a36d1e634517d017012100dc0b12ae83089030078044a95c03601022c0e100d4100b406c8d4a45488b0082e9b21)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 124928 125440 (eval% prepare 512 249857 (repack 512 249857 0x52be2434500b0052ce82d4d050c6b08942d404a04265150a0188152442838404030025588d3445e807e047911b501118ab84994a232810b2402c02442a22c1408b0203701bad403804b5ab19401e012b38aa1012c08d0be00850af92807006d209028b1e05e805a0428268062808c04f38908ed01cc08062098b500c017200bc0816e069110148101600d10d3202a01ab4402d02472a73a50000001114a145360114080d8083094a015000000002148807204aa900cc08d5a578b50174086022414582343d0024eb814434500580)) (by decide +kernel))
    (certifiedScan gaps 125440 125952 (eval% prepare 512 250881 (repack 512 250881 0x55050a880440559880940404104f7d71c12150c7448532258991c16680560489e02200a63a018023920e01c00955c018814b78285848cc99ec0468a2a183852a7247214042062628120063091601a81c33832100d4084b0a8d025c0827c047006c0402f0253c0aa4eca3214040025608e24b98b142780d30264a915c8490084042a13df009d420af01d2016811120904ec0bd52c241201901dc6404804244bf00f808a2a14d21121678104b80aed254546e20638194b48856a1e302236484885a81500)) (by decide +kernel))) (join
    (certifiedScan gaps 125952 126464 (eval% prepare 512 251905 (repack 512 251905 0x31218ab692c6e950170080940a0a923050a554015824ebca9491a806e058805a040530201e8172025023a1406a02240450418880b2080cc020270102a4085d2340340448699bda42b52d040817008ab51db404802f4b01d8040340438ca64328f150b84eda5c97281520407404041012346ea50270156423460f00000000405c031509e2216169c27803503f5ca30c646c31a14042023ae806004efa12a)) (by decide +kernel))
    (certifiedScan gaps 126464 126976 (eval% prepare 512 252929 (repack 512 252929 0x8f10906a56a64c82860402e02344926239680900244a01781c225b75102808e04880a204f71025c0d901d40869805e818602400dc08e4205602331404202a44cef25405805d51a1019c0d13b85ea500f809901340808e00000001d21a144995a023821254174020808252e4356025402c044429584e24c3e768134088b632aa3110a64d9100bc08414046aa242409f0337500c609485da02301c235285220a082925869d3298d257b652f11a01f81d444680e2043025608496a80)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 126976 127488 (eval% prepare 512 253953 (repack 512 253953 0x89aa67cd15a080821cc4036012393201882343553612169a6853403e02449190ae403702757616a45680780469b020210212262816408c814004991566a36900dc0806c04e9960000000548c906b11206a8252aa69d0a031811c42c220c40154640ab032c495220908222d40340407d0091e9100e4132321459e0485d221206b830a19285bd682a944842b490cad2e040e60238689421403a049405f0201d011c25d29032c17d94242c70206f01320158182354f254127020ce810a060011c25b716a022810140100540)) (by decide +kernel))
    (certifiedScan gaps 127488 128000 (eval% prepare 512 254977 (repack 512 254977 0x5eb6b12a375212a571006404a808008f3901340893419c8060050c2242489e0a2430d22bc09fac02c00c808078044a1060c0851564282c4040fd0221402154968068086f103e4139b5f530953579090aa42806c062e534a40490424b2d3468571e20170154c243af4b3d7544a80a0024331405302e50805c0409f0203f013a02e81547597954025020a47088482899c0404002f40af02248860a01701525403d03a4053021509eca752a50a64280d406c80920)) (by decide +kernel))) (join
    (certifiedScan gaps 128000 128512 (eval% prepare 512 256001 (repack 512 256001 0x85636511142158f52c47080ee0489d12016015c5489d12292805e042c99201f816b64280ec08c89320278124a44d51af752662045011aa83890b04e80fe069210a3538f0202101520218262694810c0464884038029407402015010a44065046b884be05c9898060810c0448290080690401a012a94114022ac850a8012493f008406e8900dc080bc0000000081c80472500ac0807204c4828e9a12647007c0428901dc080cc09aa52274c899ae42807c0469de20170115e40a542b40580401b02131)) (by decide +kernel))
    (certifiedScan gaps 128512 129024 (eval% prepare 512 257025 (repack 512 257025 0x48878807a0888b1a97b1e82b88a926140a10314ce51d4804502e2c0a017814334480e60429a0a02f812201a8172015824201803143805204546e900d81252614205041402a0394f094ca5aa2223b1094219c9784354b19237c0152f807c04476814e05880d20833e0220081560852dd49404002384ad0a900821a0425815cf100d4119124402d02022020cc403204754992a01e81c2a402b020e2011201682ba2890a740188122016810a274811c045090ac570a8b151f532e)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 129024 129536 (eval% prepare 512 258049 (repack 512 258049 0x4875e8e2d242805c040e90202e015a02a03925488503e4048440500474c80b402c6a047810d7402c02349953e4403f02018023c4442f02063019d04a805804d9302b98a992840790204b822a64a817404078041492544748950298081ba0a0808804e8efa07402a429889730c28d03640914a840300504aa53a15781d40540100ec0810c04a9a912250b7c11103a014d0a019013c84c817e03c2a9749501bc080fc0402d0264285c26403c0237c4884a8f5004909a20180142015813a01a00924aa4a1452542a4500f8042932a840a8043)) (by decide +kernel))
    (certifiedScan gaps 129536 130048 (eval% prepare 512 259073 (repack 512 259073 0x1420338164244f13214a89bc68a809605681300959d44c8e80680c7092c54311aa0470139541518a291090a256b60a642a15128532442dd16440e70388f090cf409d02583192a2802a02a0d011c0c17234ac11a5403a052430e4615299924b48a6cc68c60a7c078b46851b36a8a0a017817a0320354568815405695620de8222a802c061450b03f44b504e8199a20350103801a20c0150101740852484499017010500dc11902301520a02d0100ac085940d681db142b98a748ad341)) (by decide +kernel))) (join
    (certifiedScan gaps 130048 130560 (eval% prepare 512 260097 (repack 512 260097 0x807004a9e92026022a3789972c404404d48f51c24055022828900bc0910270105047c0818c0420d04358d4041528d112099ac70ddaa06a0090c806604a9962441390402882c222d00b40a100f809f0134080d404f33342428144057120922916381954c9403f028551500f41290a667999a8610b74044ca820170201481006a042825c05fc61d5568646041b6020168152546806804058036803c06e404300000000403c0238a817c040690214281200448a0b647007004a80900)) (by decide +kernel))
    (certifiedScan gaps 130560 131072 (eval% prepare 512 261121 (repack 512 261121 0x2141400201601aa06a8354174d500a81975a01f8101d808b126818702e678132146993254e95ad36280d2042805c06aa1d37a721ea02282520258101680d97e474a61201d012a05401baa40590434c9503080805a052e96256501020448503d80d6cb5402e05749852c5411303a9280ac056ad4a0160106f4078368d574f8a85e6043ca02ac480de0802c020ce01011c0cd12162b900ec080ba084853c240fb06190481406b03f42c4000000202c823a4468a5334e80f608036022)) (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block180224 : Covers gaps 180224 196608 :=
  (join (join (join (join (join
    (certifiedScan gaps 180224 180736 (eval% prepare 512 360449 (repack 512 360449 0x4b156ac412d05d52911aa57296a2910101d41195214801164658f2a3403c0458cb113c41a27c45a48140820213c811609a81c207d8100d80a91c7b28a2ac240a01b021a598807804d08b0ad500b80853123d0af8077041408305a40500256f19242407f0201c8101d0080a604e8500c00f12a0210133254d25a68480c408c8535158c6010818054087614a22d0200a80853c019816a08f000000004c42ca2c64291b201d819b6471d73243250104121512158b086a10ab5500540402f0201f013c498918265a820c087094a01a821414047042)) (by decide +kernel))
    (certifiedScan gaps 180736 181248 (eval% prepare 512 361473 (repack 512 361473 0x25a650860ca55054a844a53ca889522b42940249a92ea1489e1224ed5aa0d4010c35495059808a0a03d8106f00586df396a342807808040035802a021f4024d3410004d42809404ca5143447829f31011c0a1fae88909289b1a372c934250ae2214680660403e027802a0204301dab23019b48281560402b0203c01565803902740e10201a02021c09101440e890681360488100044a542744996e1792a01040806005e805e040350424b6d0a484484)) (by decide +kernel))) (join
    (certifiedScan gaps 181248 181760 (eval% prepare 512 362497 (repack 512 362497 0x143aaa8910341110be82a78c64c818604f293236a80dc06708000000000000040f902020011a5438a02020011c54685160409902942b13a01a8201e8080ea084a61248e9a5244f21c2158dc000000203a81e52d0b910486335406002358806002452861092a2a480660759e124403502017817446ab100c00805a024222428084056996ac404d04017010ba803d02c4ef12a6802e02470809a0c888905005604a81320b48068090a5c0000000488062053250b4848aba02c8100fc085720a4000000090d11825403202ab1021c04589823)) (by decide +kernel))
    (certifiedScan gaps 181760 182272 (eval% prepare 512 363521 (repack 512 363521 0x10084086b101081bd018c149040009943a4d9d22540dd036495f02477093a30080a60402a0348a80d6000000009600dc0ce1206a81d4b4086020388101500868a382a8022ce8525180807009300ae06081b2044807404b054a84a000000153e57198b74d0d34460816209115017011522442d8b048316050ec90891d00608b6a04280d8045bde654b1e00f810576281054a03d013a2407706142d0b128062057152a450d900b00cd24bff010a34038042412702018811ba48a56276cbd12c728d2d9)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 182272 182784 (eval% prepare 512 364545 (repack 512 364545 0x430502180809c0888511f4085f40810200b00809e02c2c025010a6446f0209301d24e68500d8080a00968068057007c048babc341d604350838c0405104e546476cd60a0210282192858b300000013b0a02181d401581312192201a82322404802b84784402f030471300d808a0c02b8100cc08104045222a855008a046807c040430201c823a2872890485e404505222428168000000008e1296d005e048805e0408202698a5f506eb64a9434302f4301120a89144021021a282999d224cb38ab502f4095723d68056047090aa8288b2e4814680940)) (by decide +kernel))
    (certifiedScan gaps 182784 183296 (eval% prepare 512 365569 (repack 512 365569 0x16a01a828c242be3d578ad02000a0b08853a9412f0230a00904b101501094b84680e208889232749a4ab403a0201c82f2024020ac404f024411c03564a114a41cb02742893e46283e40889942d689e9a04c9ad257100700488070080360394a9a0bd5500580403b0202a020d34034043807802568aa725774d12d508a2cd407802a56850948089013c0a13a244806204c483403303886b900d40998a0158152b40bc0264b017a0)) (by decide +kernel))) (join
    (certifiedScan gaps 183296 183808 (eval% prepare 512 366593 (repack 512 366593 0x23c0a9818a454d6332c2000000274744a5fc03501024c0806805d05013c0813c057320c24291da14cd1827ac810e0489ea201f822c7541c92c0b058f1018c0808406f19ec78a807e068b907600ce824402f06db480c00aea112a802f03a45e202018813401c8314f40de0238f066201501fa45886019c0829e048ad541405b04440680414c85da1447a02018022315709941404104c8e989002c02d510914a8ee96a45721015016512b42d1f48488d1220a621403003040ed022)) (by decide +kernel))
    (certifiedScan gaps 183808 184320 (eval% prepare 512 367617 (repack 512 367617 0x19475c8e0540081960609a2b9404202396ca00bc0a5ba01682014808900ec0845c02c0c01d018a68aa160000000802e0225515050c111143407b0000000041b5020220101141195203a025254858940d103d7080ea040670364680600406702876fd2d980340214480600433900fc081c2040fc02744805e078de01940811e0405a02ea280a609cda125403e044a689f00acd5325471104c01009a0559deac869900bc0808c0408d0235c8573b403a023648914022029d148f10c06681f344d0d1c26d1522023814226efabae407f0284e993c34d0501ac0a87c084a92213981e202a0200f0081860675d762)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 184320 184832 (eval% prepare 512 368641 (repack 512 368641 0x2645052a01881522831903ec0809c0428d00ac0ed0a05c022a4414503a80350328ad55c790a18a0a501b538b399b240800435a855405e8a2a340900436b810b89081aa04f30b10b890c829e050807a04044042405f02019010b64f2600b0000000014203402c2882eaf4020812fd009241200820acf53a01781ac2428900cc080740403504640d30161500f40997c01681c204f81a2b50dd01ec0808c0402d02a84807e040340203b830bd8880620802c0325d363378c80ee084826808e991c2509d63946e518e010692460954444d006408280540)) (by decide +kernel))
    (certifiedScan gaps 184832 185344 (eval% prepare 512 369665 (repack 512 369665 0x1a16253c7802c021402a022804e038b888f0ff52a345050af5d5552d402e03a7a851960a3cc402f02021010c94032021000000081ea074912af407802e40360464a81160590d51e1a4c64047025550682484d95234033020748156e8ed10be5f5d00c80cd01cc080d20403004744b21ad806a021408c05840860464ab0b0aae12155853202a01244430900dc0f9fc36c81860511134342834c04f0090063090a697614498b29012c0b1050008d01e00c505b410904b008080056e21a01c810ab)) (by decide +kernel))) (join
    (certifiedScan gaps 185344 185856 (eval% prepare 512 370689 (repack 512 370689 0x403d02034826224a9db554f5ea4054010a74f896a01c01524403a020288110680cc04317023cf010214081b804458f4043046403b02021014a262ae3d88300580dc85423c08100a809d9202581748488d3228c893a15905aa78289cc14310906a53c02801125888d049c081c00729200e8084b34892de5458348815e078857b90000001005a0408c0211d0132016012a448b502244a52c12422d45a9220cb81b2062812201882c2e830500dc10900e0102660a0b67684a89333b481300403706d)) (by decide +kernel))
    (certifiedScan gaps 185856 186368 (eval% prepare 512 371713 (repack 512 371713 0x94908b914045830a463818201801363848500b00da0c64a4819080860cea27245e806808ad1da2928054060951dcae931221e81141434500c412972440bb03060ad7c02f81016c0913c47480960000000108f0032020a801ea0190152744e40258495212051b28e850a9409952015830a0158100b01b10bc4686da0898100b80bc00082b9264689e9a650d106d40894298885c201a821a28aa54225e80e802c159406b0450000000ad10d120a019811d243be02d009501340f516382b100c40c61ae82b64a04082153c4810a08035045)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 186368 186880 (eval% prepare 512 372737 (repack 512 372737 0x20a06381b45240a560bd122b68d6b2cd05525407e03456f50464c892214eaa8b2802c0000000056a9d4949007406a8054076a51486300ca04c48160810207b19123a285225591500f00a102401461123d24344beaa68aea00a80839402c5201601cc540470203101e2a92b507d80be52e58d52293c011c64ad524020810184119d4fa8e500c80991205701019c08a014808da265280fe094952c3247a1508548066de01100a66a017015a0340284150913be489e12a)) (by decide +kernel))
    (certifiedScan gaps 186880 187392 (eval% prepare 512 373761 (repack 512 373761 0x2842805c0c28d7401c822a01b0108fc0481804404563006004c8890705034c0805a082910bc4fd1d160a53d420a0464281c004689220cd8100c40c682847007008385bc86d0900ac0a224c829502d808900f018900a8095cd652b11c18d0a1bc40b102d5521056c08974d4043042242ad40760338a809604880920ac8076044a50a2803b0428909033c0b21a0458223e804202e402d012096a87b0506ac091fc022811345a8d9c016015474880a204ca92a956850c4b6915a04f8164442492)) (by decide +kernel))) (join
    (certifiedScan gaps 187392 187904 (eval% prepare 512 374785 (repack 512 374785 0x12a022022201801229404103540340335ad500b009922e5a813808700f80402e0224f008408e8a4a5404e0202a810a25a01420598225b428d01340a94a45736c406a0100c809d016808e45f405703e4625052429a0a34d0e91e1500b41311547e8086050885430514d50c542d407404543e60202b8282a44919bd9da64a01c011c2728baa045050cdc0805c000000011d00b018d4d05cc500a808072042a90cb4ca101e40806009712017c095a4340380161a42b42b90c254bd23b41380405e011414ecdeae)) (by decide +kernel))
    (certifiedScan gaps 187904 188416 (eval% prepare 512 375809 (repack 512 375809 0x62405602540320279e88f06ee84744587402f027807f023404402846808c051016005cca1395f0d01c409501580805a0ae80e8074e522b8052047803e02940d204864991279c9a02f41292a7802e02a4033023403402d4f0901040896201981b3040b102078014a02881327428800000016113a01b834afa0a5ea14908f10ea221908a2255e9104941235a19691a201a8200b8085520e40108dc080b405719f2896992c24c9932740440201a02423402b04026021a74884f028692456822805087fe04c7e0704a80a80)) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 188416 188928 (eval% prepare 512 376833 (repack 512 376833 0x42805c04e81b20b05817280fc07280a0045005e05881b60449d6a03a0090ccdf44402f02e828088074824e048806a0405c04862a5a33ada100d0100b207a8d00ac0aa3201981213408060058805404561bc025010c029816a02f013d680490203d0200b8058889855c6428601340806004ab232140d404124010808110083412b14d8a0a15081080402f03b40420203b813c65289023c1857921112e4a808c0403c02f8c82660b08140046858bd4ce9aa44d490429e8a00e411400000028403104a6c968438755045c081640450062048c682020022c25f050118080fc0403d042)) (by decide +kernel))
    (certifiedScan gaps 188928 189440 (eval% prepare 512 377857 (repack 512 377857 0x200fc082780570922a928500e811e6414a808c077006404d1d755848512c408504019010a4403205140af02c448d2223c52a798234941120235c82a2140680596281e0043293a0158134d58adf226e895c2402b02b40ac0454500560511dbc026010a36280b405f00700c6f564480450415080e204e8a1a57485c2046025a68258017810a03102a4f49052ac450d02dc0807a08c420aa028212d8141651524a280d404d00c209aad72788805e084807604064048404e0215c9500cc09e1a2889d5a18495421408242699012006aecb3085a27)) (by decide +kernel))) (join
    (certifiedScan gaps 189440 189952 (eval% prepare 512 378881 (repack 512 378881 0x1ea027015cc433004b65190ac572942260785405b0226480e40468a00b40960a017030a74be8029431a1000000056cab2019813c65080960468923463150138086ae0409602168811514880dc0a48912f888e5244f31321402a016050420125aab804c05741b2020188102001112236aaafa548b556140450214cca0bd78ca421402a02940500489aa934e433d02c96026c240530246298916ae1228ca5017410d92fc045041402f03455892a02f01725403c02772808a04adbfb181180202e020a017015b8)) (by decide +kernel))
    (certifiedScan gaps 189952 190464 (eval% prepare 512 379905 (repack 512 379905 0x21890d123242bd449e02001912a03e015d452a5143402f02019015b5648776075267201781447ecb922d9e8058041030215b011ae8ec16db5509b2e853c1571900bc080a4040380121e0a95e809a04280b40805c029403702a4055026805c029403004588b64b06e8058079b69bd791114549918a84069050496c031803202024016a6402f020170091a8e1259ab9018011d0bfc082a404038025449550f00583cea624b4f59ea69b492f49a805a084e1012012100a805914d00740)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 190464 190976 (eval% prepare 512 380929 (repack 512 380929 0x47190a28886121588e250404303044805a08515aad4036039488d62196d900d418500fc0b11bf00850a4c8b98a055013a75a8060093150ba80865209cc98a0178100e40aaba088820150085015c0b1010c0aa01dc080c60472a4c940c004d89006207e9622360a500b01009c040b3023a29502080ce1a030025e14031021438404741310254cc1b5140570202f01035408a50000000aee5423403902162d132a80450264056037a68901780a51cc8a919a54a81240985904d051120dcb68f29241)) (by decide +kernel))
    (certifiedScan gaps 190976 191488 (eval% prepare 512 381953 (repack 512 381953 0x2f54ad42d80b53b2a09514b40584402c0201e0100ec0912b641a4029405702488853262c2a019826203a0124c4b052a01b0232940f40316121544ab0800000025803b022b40213d403903a82818c08480780c5114c03381223648501dc0a1b4f8120021403e026628501181190a01b022d26e808e048814405f1a6b0406202294b5c3bc880700890542c4edeaa24031029453601221f2017811ad00000008e64542812c0573d8a01b82011811d14942b2040560100dc08d00f41114a544c2019c096d20278101381314e6804b0245680c002414342805c04283780)) (by decide +kernel))) (join
    (certifiedScan gaps 191488 192000 (eval% prepare 512 382977 (repack 512 382977 0x22828e01401a16b280a70619099e1e157c2408c04145512a2c48d0430099220178103c40ba00b8165aa46689cab67350e183054a44b04120649143d450906141190710134906a1da2418a0201c0142032020138081d405ea52a131022202d022a940d0047c73900f010d3335858162c9cb7509d1a020012bc80660214a0200b4082c40402c04742fc04140b90202581f245ab29c01a021402a81820170112148b57a348c11a1809f02150805a05caa0b74a84980)) (by decide +kernel))
    (certifiedScan gaps 192000 192512 (eval% prepare 512 384001 (repack 512 384001 0x5c9e4a033815c4969a09600b20410303e8729d41dabe622de852a24e855a84a000000109741510170080d008c805606e9a0b87aa4e405d1d2255ae9fc01a8194a82a5c2e4700aa042831c0402d04f45054ab00000013633154a26ca407702c570a1ba92850140111b9e056a01f010b2771b120590132182d501880aafa348b50168081100908d099c080cc040e502112021a84700f8042898239cb922768a4e00802c05e4f114212a82a454c8106041aa0434eb561e05540c980b049584b5d518b5)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 192512 193024 (eval% prepare 512 385025 (repack 512 385025 0x4f0056042846a040740202b0282a93791aa406a04c4a8a0a870d905441112428f3d0a78ed9aa1670100f4083880911900cc08370063110150091039c0808208c809004a9d120158152035016aa403504e6c48b8b84000000428680840242bb90da3c14c8d00bc0f93ae62d102001892a02001d4594b51ad8aa18a44d254338e994b646f992360789479100ac0890838080e20c5252a01f01dc682853207001620668200d80c54aa40ca041a109011c081540248a6468068046b10a89088f0064022848e2326c81440)) (by decide +kernel))
    (certifiedScan gaps 193024 193536 (eval% prepare 512 386049 (repack 512 386049 0x1090b29095822403102a50781bc8514035810af53322ac403d02e80350485e818e04f320c8402a04248c500b0099341c0d100b409000000022a080b805728f0a95c20720211e55e4023022a8509e229805903680490201b8166b52c19f8a28ad20150212a4e95c2026810c180f7024468501800809e04b4d04243007a05d6103241099432c5c5489a019008968ec0805a0875d023c080c405c815a06a890a01a810cf5459e70c500f808e827638124354ef1a065813c189090a244806e024ebba8aa01141213a58448e42805405d3101600ae7247581420208200b009a00fc119ac057018be86dd4a4)) (by decide +kernel))) (join
    (certifiedScan gaps 193536 194048 (eval% prepare 512 387073 (repack 512 387073 0x60ea1be43194a2804a0644aad2a472b32bf803803d82817e05d7e22d4719d454281cc05e919a64a9d2a16b0101500e201ac0c524029029a280380214a8a3a3b280ec04111040170114b72911a03781e64428098040460612c6a9437004a432d00e80853e045010ae01050750086aaa40d30246f093401c016a28a8900e0151427805002684d491081d60404d0427aad1c031818a440f9028403b03042a57201a82010804801701ad18a000000162fa10500cc11700f40a500a80b9083c0812a0b485010c0807c08046021)) (by decide +kernel))
    (certifiedScan gaps 194048 194560 (eval% prepare 512 388097 (repack 512 388097 0x10b24048022bf8262140c00201b011aa50821e04cfd4a2803502141cd046551101a80ae030c089046809a3235505021c0823a09889221404d0648715015c0ba4203b8171e0d00ac0930a438823b29ad184244b91d24a8324046812605885013007875a9152050016325cf112840d50226aa93322474f62865c0848078046d58cc612200f4106120568212e56827e0788a22033022b95882e0082ba7205d023a26485d604caa19e752a02c8222e90cd2aac5054a74a8a4da4ad5621d00122f)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 194560 195072 (eval% prepare 512 389121 (repack 512 389121 0x22404702a9700ac042913c2b28d033c09200a80806e057096a246f322159251a648805e068ed01d010900cc0a91c01903a264092020e281aa440a902a56809004e89fa16b82ba28080021408a0264700d004043020200192542ee2d4532934b528e62496e114354b20a99480d80ae85b57550511dc1007003c5af4280f4084962a023811aa44851664ad5d216080620baa5328804a043403202690a5e2b869f1cf5c80540)) (by decide +kernel))
    (certifiedScan gaps 195072 195584 (eval% prepare 512 390145 (repack 512 390145 0x15120e1a2473e12642a59ce4a9e12a241a01781221889103cc0808c0a0b09048a637805402541a6033403c04015817a452814c0405903641ab02846e535d9a9502040ba492091454280680809a06784a500c8080b208580540d4854ac549d046448802202f2168a97de5ad901c80fe1ad57191e95cb17a29b057dc5d005604b4e00a80807404d1e01480b522018019aa948084088ca135805e0225c854d182a62394044028612500bc0d9fa24036035242b683094224302720890076050995c3)) (by decide +kernel))) (join
    (certifiedScan gaps 195584 196096 (eval% prepare 512 391169 (repack 512 391169 0x14a4ec025aa4e80960848268047006c06500ac040e3022761a0280232c7eb942252809c0988e00c40f93205882d29402a022062209802fa4402d03a8945040c0a8904e134f4280840403902155005c08074031404e02020018c01f0300ac1092db46ce5db80d9031c09110000000b086934e1258ab458a00b416665682ad01140861c01981023c0815a088805e076d93161d4b494a932d40f60238ea900c410902ac080800608d8236c87020948b74652b501d808d01300807c09080780ef005e042895c016021a61801d244284700)) (by decide +kernel))
    (certifiedScan gaps 196096 196608 (eval% prepare 512 392193 (repack 512 392193 0x200f8000000011c05b8100cc0e153f9081de066de520178101900c9ba015811e022024b1402a0201881141529e62e88be3201b8122018022e3449500e81135203381015808e00c40805808e000000112d405a02a8686e80403706a406f02c4d0989225010408954440600284ae10354122d00000009146120570112059010a285712a2249b45aa30a38cf501d008e3c14a80860550d2b543452754a917a0420122d402a03244f5a23ac833804e82c206c8814ac95524056021e88200b8098b002c0402a822a07781200000007280f8024d201b8101d80809008037040350166000a32a7)) (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block245760 : Covers gaps 245760 254601 :=
  (join (join (join (join (join
    (certifiedScan gaps 245760 246272 (eval% prepare 512 491521 (repack 512 491521 0x930aa0aa40af0278751629588e62597054a03d013d7645826286fc041bc0215880aa042c91a463798444b0d7a14881120404404144ecf1eb551640a9ea8803d02017011a084020ce52ad00fc09905840fa00e80a1aa684961a1803f02544921a1510b54027020d6de84b2acf8401a81f4340450268e805604047023c02d02580460226c9952b403702b63019b28e890a4408505f528d016c089831590346042a5460458232286a65202181b203401c3542910f7408078090808407280f00402d03682950160119140150102140481804102018024a462b99c2)) (by decide +kernel))
    (certifiedScan gaps 246272 246784 (eval% prepare 512 492545 (repack 512 492545 0x1611203a013a01581dc640380264047022403502019824214eb12a26095223451601181063234c99842869a22340640218da1146403a04e4491016c0c12ae8e8084077113ac7ca6012c0806e0c02b020708134025010a2573905e00919c7449a450428f0a5f6805406ac54a840410547d1d22c4f2e0ad54ad00b016501ac0810c04721ca8668418074b0b0a9524474992a114810cf4e955d49a90902ad3345a806a081c204018828c1508dfc48eb96ac5e81500403304016016c1988066064814808a95c23)) (by decide +kernel))) (join
    (certifiedScan gaps 246784 247296 (eval% prepare 512 493569 (repack 512 493569 0x61803c02a83bd8a444833e04491ba0588236240f5025788d32f9c80560b6993b54880aa08480a80488501ac05858c893a02381822428b4c344c100d80820204063045cea5024c08d0b389092a17c4801c8131bc0b890b15124244c5455702021026a0cf8102280e91455966325510912b40770202b01035408900c008d26ec0917329b2900f40ca2a0198165a548e4244682d4054fe00c40ca020c048144d1026869a0e1402d04c869d00bc0a10144080e809b190a02482fc142b11ae805c0354a99aa841690354044031b4b5f414680f40)) (by decide +kernel))
    (certifiedScan gaps 247296 247808 (eval% prepare 512 494593 (repack 512 494593 0x90806008cd1137b3110d6c4990a9403c04f402d02017816205601d202181a23402c0402d02016c0d54202a82529548a321403604255320a55100a00428501cc0fd032c0a9aaf4ea50c252b10354122220518182340380538c9544a402f0424a8b52660813a0454232049811ce728900e812752e52912a0e701195408506f009d26741e304448fd142a7152a1348100e00856234290054488a3a24600000011a1550491c9d0a02c022ca64a1940238103b808072080c40255506729)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 247808 248320 (eval% prepare 512 495617 (repack 512 495617 0x201c021e4403702442962515892421435d02878824e068485411d02026021202d825c0170101dc080b4043008602c12cb9009a0405a0229c8192148aae4740360244f0d01c00b9011c0b1ba01a015da412a02386aa2c424425402e023406404019818296cb122282ef0a022826c652a23aa804103a8ad5da18681340540bb4087034668905ac10d4ac40730428ab521e459485d21621508a14aeb81aa84ca90d2009e72031819aaa68a32c7f009c0403702054010e14aca0a6)) (by decide +kernel))
    (certifiedScan gaps 248320 248832 (eval% prepare 512 496641 (repack 512 496641 0x238c585404b0280000000891a24b007607085e42402f02e8e91fa01e010a95a1804184f52ad811232031810178100580d89600ec191010808a2255b6d01000ad0a74d0512025812335f056b44c95016819500e41093486f196a7d880600dc808c088fa1201581125536a1c4402f0201b01126ca82200402f02e4500be048feb162104801154b541d603354921c6508d0c1428164040350205a010a8802c0514a805608b1900ec04814aa944148809205a8060056851a2a48060045150a0370125040320424c58298995a02c022a6)) (by decide +kernel))) (join
    (certifiedScan gaps 248832 249344 (eval% prepare 512 497665 (repack 512 497665 0x110ca100d019e320cd812268a485408901e0e014c080ee0542bed4a51a244e12a01b0102d01352209802e2160bd0c34cae017c0d5226803502945461aa5a8232044b1a203e83c627e91dca968680053161624a807a04a805807454c40430203d815201a823456bb500b409a623402a0215d005a056b100b4119b2548992314e7944cb25254448746130201c826266500b40241c16880ce0406a03b6cad4c26d007a045258a027011216d5d02e00e802c81cbb4d38b0490903110c02182012c0c13c240300416b4cb0e8076048ad149402d0484480540)) (by decide +kernel))
    (certifiedScan gaps 249344 249856 (eval% prepare 512 498689 (repack 512 498689 0x806b02017010a01501724430d00e00b564c41d8028669e3af488a5e078806a0985e0201981e2068810aacd722a01d014a041011aa424e0206a020a034810a18680ae040360435c8e64e62806c04a813809c4837085c2057063288eba1a84046037a30054052b13cb433d1205380902be1214cc101e411d00f809503f4080600b106332480000001521da80720408804015016b2403a02344815e069110a01a020a95896c9205ea03d00f0309f474039040560100c00a15216c0101c00813c04045046424828031020410114d488dca2)) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 249856 250368 (eval% prepare 512 499713 (repack 512 499713 0x4cc90b0a448a7e785949a5a3803102a86940000002f449a0a3df81a2788a9337bca5e4388c1ba212e415ab101a4109014012d727802e0254280fc0415c020278182546805c02c92d4686aad4f11035c08d4a022015d85891124428d2a0650100e00bd8a48e80580528d2a021014a01601011c08a01ac08542113013d490b522b44e4054241a16d8212646c505c80aa1c9569a00d40861298d060a54b10916805c0411602140800404b010b5649aac57480de047006804030027402a036)) (by decide +kernel))
    (certifiedScan gaps 250368 250880 (eval% prepare 512 500737 (repack 512 500737 0x84806802452d9721860158100a808d104e5015012632015816a6958900cc0fc9004202ace9d00dc080ec0770dca0290100d40d5427403d021bb0235746950a01e0101c80806604880e00a19d0164119011808d011008dca45681e00404504a8485856402b0434a5849c80b6058840000002f45056a840590426248648aea279085030410907580806a044b890480c605d6929ac11a9a09e0142ab7091c3410a0335cd500b80be22a8a9527d8085b4680be02108011a044812d1)) (by decide +kernel))) (join
    (certifiedScan gaps 250880 251392 (eval% prepare 512 501761 (repack 512 501761 0x5b5d0190161d26407a016152d086807804c8da51403b02020020a94f694c244a1033c0f30b3559aa000000050851a50000000c12a89d4d2a0248132e5cc2426405a06015811ae5306139402e0274c95014c0ed35e0115121407f02027010140115a202a02aaa178100f408570024129404a020428101100a12b0a0a91d780ba32039812269689212595c64c92de0403602374a103c0113439406a0649c953a74a992401781520158115f6cb16a756a5aac7361112214c696991e25281440411902a7cb1ca025025684043025)) (by decide +kernel))
    (certifiedScan gaps 251392 251904 (eval% prepare 512 502785 (repack 512 502785 0x14a0a2832201e028a25a80b404054049423a03e4880a004ead6c85d052aaa2a542d568068082999ae5a80740667867aed143469d0ba48a522784ea2b6407905783054a8650d0c000920c0b60101c810d4a4628170072ed2a250c100c0095017c0cdea02e0091c85421d4b500e808d00c00806e040360201e014b24d091dbc080b2094fa72e6a8522028800000004144493452e220438100a80a942780820202601010409774d851112382950598080b20)) (by decide +kernel)))) (join (join
    (certifiedScan gaps 251904 252416 (eval% prepare 512 503809 (repack 512 503809 0x95a5255051299c783402f02017011925e6c63c0b4838d0a08b0102c415192ecab53ab98806e0403e02112811260000000b1b4c5cb1034c080f4042810a0804904188805c048be4494035021458b0a6804e024240a6404503fa4f500d808090094a900b0100ec082869be918d6a4468900cc0d53a02d8272a404b02c8691a50c880f00870076084b502181210a05a0194d6300700871912ba4863c2d4a562542780205d012c01f8222017823a282a52254506120fb81027410d01c00aa8a85080c005a80a2054e492281e2080bc041)) (by decide +kernel))
    (certifiedScan gaps 252416 252928 (eval% prepare 512 504833 (repack 512 504833 0x955ca802d02288cf1295188902e565686805808f0066062810c040b9040180100f008e0b8404702b98db5225ace3a2890524fc0b2580000005683f604f61134429d1ce4caee47b70054046d500e80de44144a5145498d0ab4c9100f00f162e82a58201802c2480500201d821402b829122d827453e235612d04701654a02101146c0bd022009a0aa8a911b54ec5155c49500cc111bc27b2101101250a01f01010409d00c818501e41223cb4f092aa68f500d8048155124a01582031409a1e54880860894002151810c3809e00f008b220c3830bba7319a0318213e)) (by decide +kernel))) (join
    (certifiedScan gaps 252928 253440 (eval% prepare 512 505857 (repack 512 505857 0x2078027a3402a03950877c040f303f65156acea9d6201a025a03981a2154a13a150805805c82de040340123d00ac08e7b24d0068053110b2404f039610952658b5822488501080a91a3798194152a1fcd9ce51c0300144240760401a01cb44711b416280b4049250ac4a89429404304049016a04201c208082243404602031811a548934e048ad00b0175046c0808c044edb21408a02e94950198080d2042d5ca642865aa24120478200e009a9c24b06929411d042968056040a505f9295422)) (by decide +kernel))
    (certifiedScan gaps 253440 253952 (eval% prepare 512 506881 (repack 512 506881 0x29452100b00891bca081060573104900890a048813da4050025588e0a201818122102e018d017808d2aa8a80f604c86100848512e00000013d01700c201d81151e350807004033025753100f8080e6062c94a0288222d5d0900c0080f00408b030402d0314d00e405248240fb028408506282b1ea340870204a81b62828066047007c04046022411902e50832c0403d039407102841170210d02227511d14026821610083820428e3008a809204a58541290466d1601b808f0ab429942d404803d70e91ac2c0c016012a1)) (by decide +kernel)))))) (join
    (certifiedScan gaps 253952 254464 (eval% prepare 512 507905 (repack 512 507905 0x1b2152c11a0228112140560202a8292016014201982b2d46950e280805e06cee3e1404b040170111e012542546808807f00780403e0214e023c01b8100f80820a0828076040ca021508122440450405481340278222017816401b0114340300314f110920d01040862c2570d0c9413a0274c82c0040a904742a11a372b1c678c88b1cfa0bb4a806009e805808057021568098042985c045414b04e814a05299011c0d15a01681940178101580808c0848066050a903a408501f009b7c9403e028a6805805091010c080dc0468082052b100bc0807c0248c27d4601180892402414039822275a8e13d8f290a4)) (by decide +kernel))
    (certifiedScan gaps 254464 254601 (eval% prepare 137 508929 (repack 137 508929 0x13ae7d95024808d32075015a26f3a429405f02a849500a809e00c00a96201f81c236ac10bf4000000013c6f8c6225)) (by decide +kernel))))
end RieselBatch

open OMA.R_wp_is_509_203_the_lowest_riesel_number_R1
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem combined : Covers gaps 0 254601 :=
  (join (join (join (join block0 block16384) (join block32768 block49152)) (join (join block65536 block81920) (join block98304 block114688))) (join (join (join block131072 block147456) (join block163840 block180224)) (join (join block196608 block212992) (join block229376 block245760))))
theorem table_equivalence : H1 ↔ ∀ k ∈ remaining, Success k := reduced combined
end RieselBatch

namespace RieselBatch

def folded (k n y : ℕ) : ℕ :=
  let a := y >>> n
  (y &&& (2^n-1)) + ((a%k) <<< n) + a/k

theorem fold_eq (k n y : ℕ) (h : 1 ≤ k*2^n) :
    folded k n y + ((y >>> n) / k) * (k * 2^n - 1) = y := by
  unfold folded
  simp only [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
  generalize ht : y / 2^n = t
  have hd := Nat.mod_add_div y (2^n)
  rw [ht] at hd
  calc
    _ = y % 2^n + (t % k + k * (t/k)) * 2^n := by
      have hu := Nat.sub_add_cancel h
      calc
        _ = y % 2^n + t%k * 2^n + t/k * ((k * 2^n - 1) + 1) := by ring
        _ = _ := by rw [hu]; ring
    _ = y := by rw [Nat.mod_add_div, mul_comm t]; exact hd

def fast (k n s : ℕ) : ℕ → ℕ
  | 0 => s
  | j+1 =>
    let y := fast k n s j
    let m := k*2^n-1
    (folded k n (y*y) + m - 2) % m

theorem fast_eq (k n s j : ℕ) (h : 3 ≤ k*2^n) :
    fast k n s j = loop (k*2^n-1) s j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [fast, loop, ih]
    generalize loop _ _ _ = x
    have hh := fold_eq k n (x*x) (by omega)
    let m := k * 2^n - 1
    let t := ((x*x) >>> n) / k
    have he : x*x + m - 2 = (folded k n (x*x) + m - 2) + t*m := by
      change folded k n (x*x) + t*m = x*x at hh
      have hm : 2 ≤ m := by unfold m; omega
      omega
    change _ = (x*x + m - 2) % m
    rw [he, Nat.add_mul_mod_self_right]

theorem fast_prime (k n t : ℕ) (hn : 2 ≤ n) (hm : 3 ≤ k*2^n)
    (ho : (k*2^n-1)%2 = 1) (hb : k*2^n-1 < (2^(n-2+1)+1)^2)
    (h : fast k n (ladder (k*2^n-1) t k 19).1 (n-2) = 0) : Success k := by
  rw [fast_eq _ _ _ _ hm] at h
  exact ⟨n, by omega, loop_prime _ _ _ (by omega) ho hb h⟩

theorem large_ok (k n t : ℕ) (hk : 1 ≤ k ∧ k < 509203) (hn : 21 ≤ n)
    (h : fast k n (ladder (k*2^n-1) t k 19).1 (n-2) = 0) : Success k := by
  have h2 : 2^21 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) hn
  have hm := Nat.mul_le_mul_right (2^n) hk.1
  have h3 : 3 ≤ k*2^n := by omega
  apply fast_prime k n t (by omega) h3 _ _ h
  · have he : 2 ∣ k*2^n :=
      dvd_mul_of_dvd_right (dvd_pow_self _ (show n ≠ 0 by omega)) _
    omega
  · have hl : k ≤ 2^(n-2) :=
      le_trans (by omega : k ≤ 2^19) (Nat.pow_le_pow_right (by decide) (by omega))
    have ha : k * 2^n ≤ (2^(n-2+1))^2 := by
      rw [← pow_mul, show (n-2+1)*2 = n-2 + n by omega, pow_add]
      exact Nat.mul_le_mul_right _ hl
    have hb := Nat.pow_le_pow_left (Nat.le_succ (2^(n-2+1))) 2
    exact lt_of_lt_of_le (by omega : k*2^n-1 < k*2^n) (ha.trans hb)

theorem by_trace (k n t : ℕ)
    (h : (1 ≤ k ∧ k < 509203) ∧ 21 ≤ n ∧
      fast k n (ladder (k*2^n-1) t k 19).1 (n-2) = 0) : Success k :=
  large_ok k n t h.1 h.2.1 h.2.2

end RieselBatch

namespace RieselBatch

theorem extend {x : ℕ} {xs : List ℕ} (h : Success x) (hs : ∀ k ∈ xs, Success k) :
    ∀ k ∈ x :: xs, Success k := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl|he
  · exact h
  · exact hs _ he

def extraA : List ℕ := [1211, 8681, 10451, 13451, 16033, 19507, 22889, 24839, 24959, 29819, 36761, 43543, 44669, 46439, 46901, 50227, 50729, 50801, 52777, 58753, 59473, 63463, 64213, 65519, 76237, 85933, 86437, 94439, 94589, 96367, 97723, 108817, 115151, 115915, 122879, 125707, 126389, 129119, 131321, 132217, 136421, 139183, 142619, 156101, 157957, 164921, 164981, 165491, 166483, 168907, 169709, 175121, 180133, 183523, 186059, 192581, 194527, 194819, 195875, 204397, 205781, 207311, 209647, 212321, 213553, 217499, 220829, 220931, 225689, 228509, 236893, 237659, 239887, 241987, 245563, 246731, 247597, 248047, 250091, 253507, 260261, 263669, 266459, 282395, 283481, 288943, 290707, 291463, 293647, 295303, 299909, 300089, 301267, 303689, 305377, 306637, 307631, 310843, 312869, 317969, 322877, 325571, 326047, 335353, 345967, 348037, 352123, 353375, 355693, 363119, 363359, 364079, 369163, 373573, 375097, 379693, 400093, 401969]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneA : ∀ k ∈ extraA, Success k := by
  unfold extraA
  exact
    extend (by_trace 1211 25242 3 (by decide +kernel)) <|
    extend (by_trace 8681 8458 3 (by decide +kernel)) <|
    extend (by_trace 10451 19246 3 (by decide +kernel)) <|
    extend (by_trace 13451 10562 3 (by decide +kernel)) <|
    extend (by_trace 16033 8547 3 (by decide +kernel)) <|
    extend (by_trace 19507 9713 3 (by decide +kernel)) <|
    extend (by_trace 22889 16692 3 (by decide +kernel)) <|
    extend (by_trace 24839 20436 3 (by decide +kernel)) <|
    extend (by_trace 24959 8976 3 (by decide +kernel)) <|
    extend (by_trace 29819 13052 3 (by decide +kernel)) <|
    extend (by_trace 36761 12018 3 (by decide +kernel)) <|
    extend (by_trace 43543 9419 3 (by decide +kernel)) <|
    extend (by_trace 44669 8560 3 (by decide +kernel)) <|
    extend (by_trace 46439 15088 3 (by decide +kernel)) <|
    extend (by_trace 46901 9346 3 (by decide +kernel)) <|
    extend (by_trace 50227 11893 3 (by decide +kernel)) <|
    extend (by_trace 50729 14788 3 (by decide +kernel)) <|
    extend (by_trace 50801 8970 3 (by decide +kernel)) <|
    extend (by_trace 52777 8333 3 (by decide +kernel)) <|
    extend (by_trace 58753 11955 3 (by decide +kernel)) <|
    extend (by_trace 59473 10187 3 (by decide +kernel)) <|
    extend (by_trace 63463 17219 3 (by decide +kernel)) <|
    extend (by_trace 64213 13839 3 (by decide +kernel)) <|
    extend (by_trace 65519 11148 3 (by decide +kernel)) <|
    extend (by_trace 76237 13085 3 (by decide +kernel)) <|
    extend (by_trace 85933 14383 3 (by decide +kernel)) <|
    extend (by_trace 86437 8933 3 (by decide +kernel)) <|
    extend (by_trace 94439 12424 3 (by decide +kernel)) <|
    extend (by_trace 94589 13436 3 (by decide +kernel)) <|
    extend (by_trace 96367 9409 3 (by decide +kernel)) <|
    extend (by_trace 97723 9447 3 (by decide +kernel)) <|
    extend (by_trace 108817 9429 3 (by decide +kernel)) <|
    extend (by_trace 115151 10930 3 (by decide +kernel)) <|
    extend (by_trace 115915 16389 4 (by decide +kernel)) <|
    extend (by_trace 122879 8812 3 (by decide +kernel)) <|
    extend (by_trace 125707 19021 3 (by decide +kernel)) <|
    extend (by_trace 126389 15576 3 (by decide +kernel)) <|
    extend (by_trace 129119 19584 3 (by decide +kernel)) <|
    extend (by_trace 131321 16910 3 (by decide +kernel)) <|
    extend (by_trace 132217 15281 3 (by decide +kernel)) <|
    extend (by_trace 136421 13534 3 (by decide +kernel)) <|
    extend (by_trace 139183 8419 3 (by decide +kernel)) <|
    extend (by_trace 142619 18716 3 (by decide +kernel)) <|
    extend (by_trace 156101 10798 3 (by decide +kernel)) <|
    extend (by_trace 157957 16065 3 (by decide +kernel)) <|
    extend (by_trace 164921 13258 3 (by decide +kernel)) <|
    extend (by_trace 164981 17806 3 (by decide +kernel)) <|
    extend (by_trace 165491 14486 3 (by decide +kernel)) <|
    extend (by_trace 166483 16243 3 (by decide +kernel)) <|
    extend (by_trace 168907 9225 3 (by decide +kernel)) <|
    extend (by_trace 169709 18856 3 (by decide +kernel)) <|
    extend (by_trace 175121 13402 3 (by decide +kernel)) <|
    extend (by_trace 180133 19879 3 (by decide +kernel)) <|
    extend (by_trace 183523 15387 3 (by decide +kernel)) <|
    extend (by_trace 186059 14932 3 (by decide +kernel)) <|
    extend (by_trace 192581 11006 3 (by decide +kernel)) <|
    extend (by_trace 194527 11573 3 (by decide +kernel)) <|
    extend (by_trace 194819 15256 3 (by decide +kernel)) <|
    extend (by_trace 195875 9350 4 (by decide +kernel)) <|
    extend (by_trace 204397 8673 3 (by decide +kernel)) <|
    extend (by_trace 205781 8334 3 (by decide +kernel)) <|
    extend (by_trace 207311 8998 3 (by decide +kernel)) <|
    extend (by_trace 209647 8561 3 (by decide +kernel)) <|
    extend (by_trace 212321 13838 3 (by decide +kernel)) <|
    extend (by_trace 213553 12771 3 (by decide +kernel)) <|
    extend (by_trace 217499 11244 3 (by decide +kernel)) <|
    extend (by_trace 220829 15960 3 (by decide +kernel)) <|
    extend (by_trace 220931 8930 3 (by decide +kernel)) <|
    extend (by_trace 225689 10800 3 (by decide +kernel)) <|
    extend (by_trace 228509 9980 3 (by decide +kernel)) <|
    extend (by_trace 236893 14751 3 (by decide +kernel)) <|
    extend (by_trace 237659 15856 3 (by decide +kernel)) <|
    extend (by_trace 239887 13473 3 (by decide +kernel)) <|
    extend (by_trace 241987 11277 3 (by decide +kernel)) <|
    extend (by_trace 245563 10319 3 (by decide +kernel)) <|
    extend (by_trace 246731 12078 3 (by decide +kernel)) <|
    extend (by_trace 247597 9917 3 (by decide +kernel)) <|
    extend (by_trace 248047 11613 3 (by decide +kernel)) <|
    extend (by_trace 250091 15690 3 (by decide +kernel)) <|
    extend (by_trace 253507 10833 3 (by decide +kernel)) <|
    extend (by_trace 260261 16202 3 (by decide +kernel)) <|
    extend (by_trace 263669 9864 3 (by decide +kernel)) <|
    extend (by_trace 266459 8852 3 (by decide +kernel)) <|
    extend (by_trace 282395 11218 4 (by decide +kernel)) <|
    extend (by_trace 283481 9394 3 (by decide +kernel)) <|
    extend (by_trace 288943 9227 3 (by decide +kernel)) <|
    extend (by_trace 290707 8457 3 (by decide +kernel)) <|
    extend (by_trace 291463 10791 3 (by decide +kernel)) <|
    extend (by_trace 293647 11225 3 (by decide +kernel)) <|
    extend (by_trace 295303 11711 3 (by decide +kernel)) <|
    extend (by_trace 299909 8828 3 (by decide +kernel)) <|
    extend (by_trace 300089 15160 3 (by decide +kernel)) <|
    extend (by_trace 301267 12493 3 (by decide +kernel)) <|
    extend (by_trace 303689 10916 3 (by decide +kernel)) <|
    extend (by_trace 305377 11457 3 (by decide +kernel)) <|
    extend (by_trace 306637 10273 3 (by decide +kernel)) <|
    extend (by_trace 307631 8254 3 (by decide +kernel)) <|
    extend (by_trace 310843 10775 3 (by decide +kernel)) <|
    extend (by_trace 312869 16116 3 (by decide +kernel)) <|
    extend (by_trace 317969 14300 3 (by decide +kernel)) <|
    extend (by_trace 322877 8328 4 (by decide +kernel)) <|
    extend (by_trace 325571 10610 3 (by decide +kernel)) <|
    extend (by_trace 326047 8801 3 (by decide +kernel)) <|
    extend (by_trace 335353 14591 3 (by decide +kernel)) <|
    extend (by_trace 345967 10269 3 (by decide +kernel)) <|
    extend (by_trace 348037 9113 3 (by decide +kernel)) <|
    extend (by_trace 352123 14995 3 (by decide +kernel)) <|
    extend (by_trace 353375 9382 4 (by decide +kernel)) <|
    extend (by_trace 355693 10203 3 (by decide +kernel)) <|
    extend (by_trace 363119 9712 3 (by decide +kernel)) <|
    extend (by_trace 363359 9788 3 (by decide +kernel)) <|
    extend (by_trace 364079 9052 3 (by decide +kernel)) <|
    extend (by_trace 369163 9099 3 (by decide +kernel)) <|
    extend (by_trace 373573 9167 3 (by decide +kernel)) <|
    extend (by_trace 375097 12421 3 (by decide +kernel)) <|
    extend (by_trace 379693 9655 3 (by decide +kernel)) <|
    extend (by_trace 400093 12815 3 (by decide +kernel)) <|
    extend (by_trace 401969 14732 3 (by decide +kernel)) <|
    (by simp)

end RieselBatch

namespace RieselBatch
def extraB : List ℕ := [230017, 233227, 236377, 244841, 262391, 278713, 302047, 306749, 313777, 318463, 323737, 329413, 353999, 360817, 414373, 415559, 417937, 420239, 424631, 430439, 434099, 435269, 437009, 449143, 457213, 459701, 463961, 471547, 482711, 489367, 491017, 501209, 502979, 507613]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneB : ∀ k ∈ extraB, Success k := by
  unfold extraB
  exact
    extend (by_trace 230017 20045 3 (by decide +kernel)) <|
    extend (by_trace 233227 16517 3 (by decide +kernel)) <|
    extend (by_trace 236377 19693 3 (by decide +kernel)) <|
    extend (by_trace 244841 17890 3 (by decide +kernel)) <|
    extend (by_trace 262391 19766 3 (by decide +kernel)) <|
    extend (by_trace 278713 17159 3 (by decide +kernel)) <|
    extend (by_trace 302047 19737 3 (by decide +kernel)) <|
    extend (by_trace 306749 18916 3 (by decide +kernel)) <|
    extend (by_trace 313777 16713 3 (by decide +kernel)) <|
    extend (by_trace 318463 17707 3 (by decide +kernel)) <|
    extend (by_trace 323737 18001 3 (by decide +kernel)) <|
    extend (by_trace 329413 16947 3 (by decide +kernel)) <|
    extend (by_trace 353999 16932 3 (by decide +kernel)) <|
    extend (by_trace 360817 18285 3 (by decide +kernel)) <|
    extend (by_trace 414373 10703 3 (by decide +kernel)) <|
    extend (by_trace 415559 11444 3 (by decide +kernel)) <|
    extend (by_trace 417937 14725 3 (by decide +kernel)) <|
    extend (by_trace 420239 9488 3 (by decide +kernel)) <|
    extend (by_trace 424631 13166 3 (by decide +kernel)) <|
    extend (by_trace 430439 15600 3 (by decide +kernel)) <|
    extend (by_trace 434099 10420 3 (by decide +kernel)) <|
    extend (by_trace 435269 16060 3 (by decide +kernel)) <|
    extend (by_trace 437009 10196 3 (by decide +kernel)) <|
    extend (by_trace 449143 13347 3 (by decide +kernel)) <|
    extend (by_trace 457213 12839 3 (by decide +kernel)) <|
    extend (by_trace 459701 8706 3 (by decide +kernel)) <|
    extend (by_trace 463961 9794 3 (by decide +kernel)) <|
    extend (by_trace 471547 15141 3 (by decide +kernel)) <|
    extend (by_trace 482711 15046 3 (by decide +kernel)) <|
    extend (by_trace 489367 11393 3 (by decide +kernel)) <|
    extend (by_trace 491017 9141 3 (by decide +kernel)) <|
    extend (by_trace 501209 10008 3 (by decide +kernel)) <|
    extend (by_trace 502979 9044 3 (by decide +kernel)) <|
    extend (by_trace 507613 15019 3 (by decide +kernel)) <|
    (by simp)

end RieselBatch

namespace RieselBatch
open OMA.R_wp_is_509_203_the_lowest_riesel_number_R1
def extraC : List ℕ := [367543, 370991, 376303, 391679, 406423, 419729, 435101, 439811]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneC : ∀ k ∈ extraC, Success k := by
  unfold extraC
  exact
    extend (by_trace 367543 17831 3 (by decide +kernel)) <|
    extend (by_trace 370991 18522 3 (by decide +kernel)) <|
    extend (by_trace 376303 18335 3 (by decide +kernel)) <|
    extend (by_trace 391679 17432 3 (by decide +kernel)) <|
    extend (by_trace 406423 18155 3 (by decide +kernel)) <|
    extend (by_trace 419729 19632 3 (by decide +kernel)) <|
    extend (by_trace 435101 20382 3 (by decide +kernel)) <|
    extend (by_trace 439811 20290 3 (by decide +kernel)) <|
    (by simp)

def residual : List ℕ := [659, 2293, 3817, 9221, 10391, 11519, 14347, 14459, 16829, 25079, 25229, 25825, 26773, 27253, 30689, 33569, 34631, 37837, 39269, 40597, 41983, 42779, 43541, 44107, 46271, 48703, 57311, 57359, 63877, 64387, 65531, 69059, 69301, 71009, 77099, 79273, 81313, 81517, 82987, 83323, 85919, 86833, 89707, 90595, 93839, 93997, 95411, 95561, 97139, 97919, 98939, 103259, 103811, 104549, 104917, 105569, 105697, 107069, 107167, 107347, 109897, 110413, 111253, 111763, 111883, 113983, 114223, 114487, 116531, 123547, 124439, 124663, 126667, 130139, 130297, 131227, 131623, 132071, 132599, 133211, 137951, 138097, 140921, 141941, 144643, 144817, 146561, 148151, 148901, 149467, 149797, 150103, 150847, 152713, 152729, 159371, 159821, 162941, 162943, 164789, 170069, 170591, 171607, 175379, 177073, 177479, 178747, 179743, 182939, 184031, 185767, 189463, 190229, 190979, 191249, 192089, 192971, 194563, 196597, 201193, 204223, 206039, 207839, 209227, 212893, 213719, 215503, 217807, 217963, 218651, 220033, 220063, 220511, 222997, 224891, 227441, 228071, 233833, 234847, 235601, 245051, 245533, 246299, 252191, 254587, 256267, 261221, 264403, 267763, 273809, 275293, 275377, 277153, 278077, 279703, 281143, 281891, 285191, 288907, 289409, 296321, 297581, 299617, 300389, 300611, 300637, 301151, 302111, 304207, 307211, 308351, 309817, 314203, 315433, 318431, 320503, 320531, 321043, 323579, 325627, 325859, 328687, 331139, 332201, 338321, 341443, 342673, 343079, 345067, 347201, 348059, 350107, 350173, 350617, 353159, 353557, 357491, 357659, 358243, 358889, 359923, 362707, 364331, 368467, 370421, 372311, 376993, 381193, 382229, 382691, 384791, 385627, 387223, 392317, 392737, 392923, 393209, 397679, 398023, 398533, 399281, 401143, 401617, 401879, 402539, 403537, 404429, 404527, 406253, 408247, 410489, 410803, 412717, 415267, 416413, 417643, 420067, 423403, 424499, 428639, 431173, 438071, 438523, 443857, 444847, 447367, 450193, 450457, 453433, 453581, 456959, 458743, 460139, 461861, 462079, 462967, 464909, 465089, 465869, 466783, 467639, 467917, 468311, 469949, 471127, 477311, 478837, 483479, 483907, 484241, 485767, 485773, 486677, 487811, 497647, 499031, 500621, 502541, 502573, 504613, 505649, 508979]
theorem residual_length : residual.length = 282 := by decide +kernel

def further := (extraA ++ extraB) ++ extraC

theorem further_ok : ∀ k ∈ further, Success k := by
  intro k h
  simp only [further, List.mem_append] at h
  exact h.elim (fun he => he.elim (doneA _) (doneB _)) (doneC _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem partition_ok :
    remaining.all (fun k => decide (k ∈ further) || decide (k ∈ residual)) = true ∧
    residual.all (fun k => decide (k ∈ remaining)) = true := by
  decide +kernel

theorem residual_iff : H1 ↔ ∀ k ∈ residual, Success k := by
  rw [table_equivalence]
  have hp := partition_ok
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
  constructor
  · exact fun h k hk => h _ (hp.2 _ hk)
  · intro h k hk
    exact (hp.1 _ hk).elim (further_ok _) (h _)

end RieselBatch

namespace RieselBatch
def extraD : List ℕ := [456959, 483907, 505649, 508979]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneD : ∀ k ∈ extraD, Success k := by
  unfold extraD
  exact
    extend (by_trace 456959 20016 3 (by decide +kernel)) <|
    extend (by_trace 483907 18089 3 (by decide +kernel)) <|
    extend (by_trace 505649 18644 3 (by decide +kernel)) <|
    extend (by_trace 508979 17088 3 (by decide +kernel)) <|
    (by simp)

end RieselBatch

namespace RieselBatch

theorem fast_add (k n x a b : ℕ) :
    fast k n x (a+b) = fast k n (fast k n x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, fast, ih]; rfl

def start (k n t : ℕ) := (ladder (k*2^n-1) t k 19).1

def samples (k n B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | j+1, s =>
    let y := fast k n s B
    y :: samples k n B j y

def sample (k n t : ℕ) (l : List ℕ) : ℕ → ℕ
  | 0 => start k n t
  | j+1 => l[j]?.getD 0

def Track (k n t B : ℕ) (l : List ℕ) (j : ℕ) : Prop :=
  fast k n (start k n t) (j*B) = sample k n t l j

theorem track_zero {k n t B l} : Track k n t B l 0 := by
  rw [Track, Nat.zero_mul]
  rfl

theorem track_step {k n t B l j} (h : Track k n t B l j)
    (e : fast k n (sample k n t l j) B = sample k n t l (j+1)) :
    Track k n t B l (j+1) := by
  unfold Track at *
  rw [Nat.succ_mul, fast_add, h, e]

theorem certified (k n t B : ℕ) (l : List ℕ) (j : ℕ)
    (h : Track k n t B l j)
    (e : (1 ≤ k ∧ k < 509203) ∧ 21 ≤ n ∧ j*B ≤ n-2 ∧
        fast k n (sample k n t l j) (n-2-j*B) = 0) : Success k := by
  apply large_ok k n t e.1 e.2.1
  unfold Track at h
  change fast k n (start k n t) (n-2) = 0
  rw [← Nat.add_sub_of_le e.2.2.1, fast_add, h, e.2.2.2]

end RieselBatch

namespace RieselBatch

def need (n : ℕ) := n/2+9

theorem short_ok (k n s : ℕ) (hk : 1 ≤ k ∧ k < 509203) (hn : 21 ≤ n)
    (h : fast k n s (need n) = 0) : Success k := by
  have h2 : 2^21 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) hn
  have hm := Nat.mul_le_mul_right (2^n) hk.1
  have h3 : 3 ≤ k*2^n := by omega
  rw [fast_eq _ _ _ _ h3] at h
  refine ⟨n, by omega, loop_prime _ _ _ (by omega) ?_ ?_ h⟩
  · have he : 2 ∣ k*2^n :=
      dvd_mul_of_dvd_right (dvd_pow_self _ (show n ≠ 0 by omega)) _
    omega
  · have hpow : k*2^n ≤ (2^(need n+1))^2 := by
      rw [← pow_mul]
      calc
        _ ≤ 2^19*2^n := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by decide) (by unfold need; omega)
    exact lt_of_lt_of_le (by omega : k*2^n-1 < k*2^n)
      (hpow.trans (Nat.pow_le_pow_left (Nat.le_succ _) 2))

/-- A candidate generator. No property of this function is needed by the proof. -/
def advance (k n mask m : ℕ) : ℕ → ℕ → ℕ
  | 0, y => y
  | j+1, y =>
    let z := y*y + (m-2)
    let a := z >>> n
    let x := (z &&& mask) + ((a%k) <<< n) + a/k
    advance k n mask m j (if x < m then x else x-m)

def guesses (k n B j t : ℕ) : List ℕ :=
  let gen := advance k n (2^n-1) (k*2^n-1)
  let s := gen (n-2-need n) (start k n t)
  let rec go : ℕ → ℕ → List ℕ
    | 0, x => [x]
    | i+1, x => x :: go i (gen B x)
  go j s

def atIndex (l : List ℕ) (i : ℕ) := l[i]?.getD 0

def Chain (k n B : ℕ) (l : List ℕ) (i : ℕ) : Prop :=
  fast k n (atIndex l 0) (i*B) = atIndex l i

theorem first_point {k n B l} : Chain k n B l 0 := by
  rw [Chain, Nat.zero_mul]
  rfl

theorem next_point {k n B l i} (h : Chain k n B l i)
    (e : fast k n (atIndex l i) B = atIndex l (i+1)) :
    Chain k n B l (i+1) := by
  unfold Chain at *
  rw [Nat.succ_mul, fast_add, h, e]

theorem prove_row (k n B : ℕ) (l : List ℕ) (i : ℕ)
    (h : Chain k n B l i)
    (e : (1 ≤ k ∧ k < 509203) ∧ 21 ≤ n ∧ i*B ≤ need n ∧
        fast k n (atIndex l i) (need n-i*B) = 0) : Success k := by
  apply short_ok k n (atIndex l 0) e.1 e.2.1
  unfold Chain at h
  rw [← Nat.add_sub_of_le e.2.2.1, fast_add, h, e.2.2.2]

end RieselBatch

namespace RieselBatch

theorem nonsq3 (a : ℕ) : a^2 % 3 ≠ 2 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt a (by decide : 0 < 3)
  generalize a%3 = b at *
  interval_cases b <;> decide

theorem cofactor (m F p q r a : ℕ) (he : m = p*q)
    (hmod : (m+1)%3 = 2) (hd : F^2 ∣ m+1)
    (hq : q < F^2) (hr : r < F^2)
    (ha : F ∣ a) (har : p*r+1 = a^2) : False := by
  have hcp : Nat.Coprime (F^2) p :=
    Nat.Coprime.of_dvd_left hd (Nat.Coprime.of_dvd_right
      (show p ∣ m by rw [he]; exact dvd_mul_right _ _)
      (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left m)))
  have eq : p*q+1 ≡ p*r+1 [MOD F^2] := by
    rw [← he, har]
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans
      (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd ha 2)).symm
  have hw : q = r := (Nat.ModEq.cancel_left_of_coprime hcp
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) eq)).eq_of_lt_of_lt hq hr
  rw [he, hw, har] at hmod
  exact nonsq3 a hmod

theorem prohibit (m F p q : ℕ) (hp : 1 < p) (hpq : p ≤ q) (he : m = p*q)
    (hmod : (m+1)%3 = 2) (hd : F^2 ∣ m+1) (hs : 4*m < F^3)
    (hc : F ∣ p+1 ∨ F ∣ p-1) : False := by
  have hl : F ≤ p+1 := by
    rcases hc with h|h
    · exact Nat.le_of_dvd (by omega) h
    · exact (Nat.le_of_dvd (by omega : 0 < p-1) h).trans (by omega)
  have hq : 2*q < F^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := F)
    calc
      _ = (F*2)*q := by ring
      _ ≤ (4*p)*q := Nat.mul_le_mul_right _ (by omega)
      _ = 4*m := by rw [he]; ring
      _ < F^3 := hs
      _ = F*F^2 := by ring
  rcases hc with h|h
  · exact cofactor m F p q (p+2) (p+1) he hmod hd (by omega) (by omega) h (by ring)
  · apply cofactor m F p q (p-2) (p-1) he hmod hd (by omega) (by omega) h
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 2 ≤ p from hp)
    rw [hx, Nat.add_sub_cancel_left, show 2+x-1=x+1 by omega]
    ring

end RieselBatch

namespace RieselBatch

theorem cube_prime (m s j : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1)
    (hmod : (m+1)%3 = 2) (hd2 : (2^(j+2))^2 ∣ m+1)
    (hs : 4*m < (2^(j+2))^3) (ht : loop m s j = 0) : m.Prime := by
  by_contra hn
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : m ≠ 1)
  have hd : p ∣ m := Nat.minFac_dvd _
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have pe := le_antisymm (Nat.le_of_dvd (by decide) hdiv) hp.two_le
    rw [pe] at hd
    omega
  have hx := (loop_mod m s j p hm hd).symm
  rw [ht, Nat.cast_zero] at hx
  have hh := v_separate p 1 (s : ZMod p)
  have h1 : v 1 (s : ZMod p) = s := by simp [v]
  rw [v_frob, h1, sub_self, zero_pow (by decide : 2 ≠ 0)] at hh
  have hpp := hp.one_lt
  have he : ∃ a, 2^(j+2)*a = p+1 ∨ 2^(j+2)*a = p-1 := by
    rcases mul_eq_zero.mp hh with h|h
    · obtain ⟨a, ha⟩ := v_dvd h2 j (p+1) _ hx (by push_cast; exact sub_eq_zero.mp h)
      exact ⟨a,.inl ha.symm⟩
    · obtain ⟨a, ha⟩ := v_dvd h2 j (p-1) _ hx (by
        rw [Nat.cast_sub hpp.le, Nat.cast_one]; exact sub_eq_zero.mp h)
      exact ⟨a,.inr ha.symm⟩
  let q := m/p
  have hmq : p*q = m := Nat.mul_div_cancel' hd
  have hpq : p ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [hmq, ← sq]
    exact Nat.minFac_sq_le_self (by omega) hn
  apply prohibit m (2^(j+2)) p q hpp hpq hmq.symm hmod hd2 hs
  rcases he with ⟨a, h|h⟩
  · exact .inl ⟨a, h.symm⟩
  · exact .inr ⟨a, h.symm⟩

def depth (n : ℕ) := n/3+6

theorem mod_three (k n : ℕ) : (k*2^n)%3 = (k*2^(n%2))%3 := by
  have h : (2:ℕ)^2 ≡ 1 [MOD 3] := by decide
  have he : 2^n = (2^2 : ℕ)^(n/2) * 2^(n%2) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [he]
  have eq := (((h.pow (n/2)).mul_right (2^(n%2))).mul_left k)
  rw [one_pow, one_mul] at eq
  exact eq

theorem cube_ok (k n s : ℕ) (hk : 1 ≤ k ∧ k < 509203) (hn : 60 ≤ n)
    (hr : (k*2^(n%2))%3 = 2) (h : fast k n s (depth n) = 0) : Success k := by
  have h2 : 2^21 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by omega)
  have hm := Nat.mul_le_mul_right (2^n) hk.1
  have h3 : 3 ≤ k*2^n := by omega
  rw [fast_eq _ _ _ _ h3] at h
  refine ⟨n, by omega, cube_prime _ _ _ (by omega) ?_ ?_ ?_ ?_ h⟩
  · have he : 2 ∣ k*2^n :=
      dvd_mul_of_dvd_right (dvd_pow_self _ (show n ≠ 0 by omega)) _
    omega
  · rw [Nat.sub_add_cancel (by omega), mod_three, hr]
  · rw [Nat.sub_add_cancel (by omega), ← pow_mul]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by unfold depth; omega)) _
  · rw [← pow_mul]
    calc
      _ < 4*(k*2^n) := by omega
      _ ≤ 2^21*2^n := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by unfold depth; omega)

end RieselBatch

namespace RieselBatch
def points (k n B j t : ℕ) : List ℕ :=
  let gen := advance k n (2^n-1) (k*2^n-1)
  let s := gen (n-2-depth n) (start k n t)
  let rec go : ℕ → ℕ → List ℕ
    | 0, x => [x]
    | i+1, x => x :: go i (gen B x)
  go j s

theorem prove_third (k n B : ℕ) (l : List ℕ) (i : ℕ)
    (h : Chain k n B l i)
    (e : (1 ≤ k ∧ k < 509203) ∧ 60 ≤ n ∧ (k*2^(n%2))%3 = 2 ∧ i*B ≤ depth n ∧
        fast k n (atIndex l i) (depth n-i*B) = 0) : Success k := by
  apply cube_ok k n (atIndex l 0) e.1 e.2.1 e.2.2.1
  unfold Chain at h
  rw [← Nat.add_sub_of_le e.2.2.2.1, fast_add, h, e.2.2.2.2]

end RieselBatch

namespace RieselBatch

def stepWide (k n m z : ℕ) : ℕ :=
  let q := (z >>> n)/k
  (z+q - ((q*k) <<< n)) % m

theorem stepWide_eq (k n m z : ℕ) (hm : m+1 = k*2^n) :
    stepWide k n m z = z % m := by
  unfold stepWide
  rw [Nat.shiftRight_eq_div_pow]
  dsimp only
  rw [Nat.shiftLeft_eq]
  let q := z/2^n/k
  have hle : q*k*2^n ≤ z :=
    (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans (Nat.div_mul_le_self z _)
  have eq : (z + q - q*k*2^n) + q*m = z := by
    have eq' : q*k*2^n = q*m+q := by rw [mul_assoc, ← hm]; ring
    rw [eq'] at hle ⊢
    rw [Nat.add_sub_add_right, Nat.sub_add_cancel ((Nat.le_add_right _ _).trans hle)]
  exact (Nat.add_mul_mod_self_right _ q m).symm.trans (congrArg (· % m) eq)

def wide (k n x : ℕ) : ℕ → ℕ
  | 0 => x
  | j+1 =>
    let y := wide k n x j
    let m := (k <<< n)-1
    stepWide k n m (y*y+(m-2))

theorem wide_eq (k n x j : ℕ) (hm : 3 ≤ k*2^n) :
    wide k n x j = fast k n x j := by
  rw [fast_eq _ _ _ _ hm]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [wide, ih, Nat.shiftLeft_eq, stepWide_eq _ _ _ _ (Nat.sub_add_cancel (by omega)), loop]
    congr 1
    omega

end RieselBatch

namespace RieselBatch

theorem wide_step {k n B l i} (h : Chain k n B l i)
    (e : (1 ≤ k ∧ 60 ≤ n) ∧ wide k n (atIndex l i) B = atIndex l (i+1)) :
    Chain k n B l (i+1) := by
  have hpow : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by have := e.1.2; omega)
  have hm := Nat.mul_le_mul_right (2^n) e.1.1
  apply next_point h
  rw [← wide_eq _ _ _ _ (by omega)]
  exact e.2

theorem wide_end (k n B : ℕ) (l : List ℕ) (i : ℕ)
    (h : Chain k n B l i)
    (e : (1 ≤ k ∧ k < 509203) ∧ 60 ≤ n ∧ (k*2^(n%2))%3 = 2 ∧ i*B ≤ depth n ∧
        wide k n (atIndex l i) (depth n-i*B) = 0) : Success k := by
  have hpow : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by have := e.2.1; omega)
  have hm := Nat.mul_le_mul_right (2^n) e.1.1
  apply prove_third k n B l i h
  rw [wide_eq _ _ _ _ (by omega)] at e
  exact e

end RieselBatch

namespace RieselBatch

def chooseSeed (k n t : ℕ) : ℕ :=
  let m := (k <<< n) - 1
  advance k n ((1 <<< n)-1) m (n-2-depth n) (ladder m t k 19).1

def residueAt (k n : ℕ) : ℕ :=
  wide k n (chooseSeed k n 3) (depth n)

theorem residueAt_ok {k n : ℕ}
    (hk : 1 ≤ k ∧ k < 509203) (hn : 60 ≤ n)
    (hr : (k*2^(n%2))%3 = 2) (h : residueAt k n = 0) : Success k := by
  have hpow : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by omega)
  have hm := Nat.mul_le_mul_right (2^n) hk.1
  unfold residueAt at h
  rw [wide_eq _ _ _ _ (by omega)] at h
  exact cube_ok k n _ hk hn hr h

def eligible (r : ℕ × ℕ) :=
  decide ((1 ≤ r.1 ∧ r.1 < 509203) ∧ 60 ≤ r.2 ∧ (r.1*2^(r.2%2))%3 = 2)

def zeroes : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k,n) :: rest => residueAt k n + zeroes rest

theorem zeroes_ok {rows : List (ℕ × ℕ)} (ha : rows.all eligible = true)
    (h : zeroes rows = 0) : ∀ k ∈ rows.map Prod.fst, Success k := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    rcases r with ⟨k,n⟩
    rw [List.all_cons, Bool.and_eq_true] at ha
    rw [zeroes, Nat.add_eq_zero_iff] at h
    have he := of_decide_eq_true ha.1
    exact extend (residueAt_ok he.1 he.2.1 he.2.2 h.1) (ih ha.2 h.2)

end RieselBatch

namespace RieselBatch
open OMA.R_wp_is_509_203_the_lowest_riesel_number_R1

-- Exponents from http://www.prothsearch.com/rieselprob.html
-- Parameters are trial inputs. The residue checks remain hypotheses.
def inputs : List (ℕ × ℕ × ℕ) :=
  [(267763, 264115, 3), (27253, 272347, 3), (130139, 280296, 3), (159371, 284166, 3),
   (245051, 285750, 3), (39269, 287048, 3), (376993, 293603, 3), (235601, 295338, 3),
   (220063, 306335, 3), (42779, 322908, 3), (189463, 324103, 3), (104917, 340181, 3),
   (148901, 360338, 3), (443857, 369457, 3), (398533, 419107, 3), (416413, 424791, 3),
   (46271, 428210, 3), (299617, 428917, 3), (277153, 429819, 3), (382691, 431722, 3),
   (201193, 457615, 3), (401617, 470149, 3), (465869, 497596, 3), (144643, 498079, 3),
   (43541, 507098, 3), (401143, 532927, 3), (458743, 547791, 3), (98939, 575144, 3),
   (89707, 578313, 3), (357491, 609338, 3), (222997, 613153, 3), (103259, 615076, 3),
   (279703, 616235, 3), (126667, 626497, 3), (109897, 630221, 3), (215503, 649891, 3),
   (261221, 689422, 3), (204223, 696891, 3), (220033, 719731, 3), (212893, 730387, 3),
   (246299, 752600, 3), (460139, 779536, 3), (659, 800516, 3), (93997, 864401, 3),
   (170591, 866870, 3), (309817, 901173, 3), (162941, 993718, 3), (150847, 1076441, 3),
   (412717, 1084409, 3), (504613, 1136459, 3), (500621, 1138518, 3), (350107, 1144101, 3),
   (152713, 1154707, 3), (71009, 1185112, 3), (502541, 1199930, 3), (192089, 1395688, 3),
   (149797, 1414137, 3), (325627, 1472117, 3), (234847, 1535589, 3), (110413, 1591999, 3),
   (469949, 1649228, 3), (357659, 1779748, 3), (417643, 1800787, 3), (345067, 1876573, 3),
   (467917, 1993429, 3), (196597, 2178109, 3), (114487, 2198389, 3), (450457, 2307905, 3),
   (275293, 2335007, 3), (26773, 2465343, 3), (342673, 2639439, 3), (113983, 3201175, 3),
   (191249, 3417696, 3), (428639, 3506452, 3), (485767, 3609357, 3), (65531, 3629342, 3),
   (415267, 3771929, 3), (123547, 3804809, 3), (141941, 4299438, 3), (353159, 4331116, 3),
   (252191, 5497878, 3), (398023, 6418059, 3), (304207, 6643565, 3), (40597, 6808509, 3),
   (402539, 7173024, 3), (502573, 7181987, 3), (273809, 8932416, 3), (146561, 11280802, 3),
   (9221, 11392194, 3), (2293, 12918431, 3), (206039, 13104952, 3), (192971, 14773498, 3),
   (93839, 15337656, 3), (97139, 18397548, 3), (107347, 23427517, 3)]

def Other (k : ℕ) : Bool := !((inputs.map Prod.fst).contains k)

theorem inputs_count : inputs.length = 95 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem inputs_fit : inputs.all (fun r => decide (r.1 ∈ residual) &&
    decide (1 ≤ r.1 ∧ r.1 < 509203) && decide (21 ≤ r.2.1)) = true := by
  decide +kernel

def ZeroTrace (r : ℕ × ℕ × ℕ) : Prop :=
  let (k,n,t) := r
  fast k n (ladder (k*2^n-1) t k 19).1 (n-2) = 0

theorem h1_of_traces (hz : ∀ r ∈ inputs, ZeroTrace r)
    (hu : ∀ k ∈ residual.filter Other, Success k) : H1 := by
  apply residual_iff.mpr
  intro k hk
  by_cases he : k ∈ inputs.map Prod.fst
  · obtain ⟨⟨a,n,t⟩, hmem, rfl⟩ := List.mem_map.mp he
    have h := List.all_eq_true.mp inputs_fit _ hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact large_ok a n t h.1.2 h.2 (hz _ hmem)
  · apply hu k
    exact List.mem_filter.mpr ⟨hk, by simp [Other, he]⟩

end RieselBatch

namespace RieselBatch

def halfway (k n : ℕ) :=
  let m := (k <<< n)-1
  advance k n ((1 <<< n)-1) m (n/2) (ladder m 3 k 19).1

def restPoints (k n B j initial : ℕ) : List ℕ :=
  let gen := advance k n ((1 <<< n)-1) ((k <<< n)-1)
  let s := gen (n-2-depth n-n/2) initial
  let rec go : ℕ → ℕ → List ℕ
    | 0, x => [x]
    | i+1, x => x :: go i (gen B x)
  go j s

end RieselBatch

namespace RieselBatch

def completeSeed (k n x : ℕ) : ℕ :=
  advance k n ((1 <<< n)-1) ((k <<< n)-1) (n-2-depth n-n/2) x

def markers (k n B j initial : ℕ) : List ℕ :=
  let gen := advance k n ((1 <<< n)-1) ((k <<< n)-1)
  let rec go : ℕ → ℕ → List ℕ
    | 0, x => [x]
    | i+1, x => x :: go i (gen B x)
  go j initial

end RieselBatch

namespace RieselBatch

theorem resume_end (k n B : ℕ) (l r : List ℕ) (a b : ℕ)
    (hl : Chain k n B l a) (hr : Chain k n B r b)
    (he : atIndex l a = atIndex r 0)
    (e : (1 ≤ k ∧ k < 509203) ∧ 60 ≤ n ∧ (k*2^(n%2))%3 = 2 ∧ (a+b)*B ≤ depth n ∧
        wide k n (atIndex r b) (depth n-(a+b)*B) = 0) : Success k := by
  have hpow : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by have := e.2.1; omega)
  have hm := Nat.mul_le_mul_right (2^n) e.1.1
  apply cube_ok k n (atIndex l 0) e.1 e.2.1 e.2.2.1
  unfold Chain at hl hr
  have hj : fast k n (atIndex l 0) ((a+b)*B) = atIndex r b := by
    rw [Nat.add_mul, fast_add, hl, he, hr]
  rw [← Nat.add_sub_of_le e.2.2.2.1, fast_add, hj, ← wide_eq _ _ _ _ (by omega)]
  exact e.2.2.2.2

end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def halfway504613 : ℕ := eval% halfway 504613 1136459
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def prepared504613 : ℕ := eval% completeSeed 504613 1136459 halfway504613
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
def begin504613 : List ℕ := eval% markers 504613 1136459 1536 32 prepared504613

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem began504613 : Chain 504613 1136459 1536 begin504613 32 := by
  iterate 32 apply wide_step
  exact first_point
  all_goals decide +kernel

end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def halfway500621 : ℕ := eval% halfway 500621 1138518
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def prepared500621 : ℕ := eval% completeSeed 500621 1138518 halfway500621
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
def begin500621 : List ℕ := eval% markers 500621 1138518 1536 32 prepared500621

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem began500621 : Chain 500621 1138518 1536 begin500621 32 := by
  iterate 32 apply wide_step
  exact first_point
  all_goals decide +kernel

end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def halfway350107 : ℕ := eval% halfway 350107 1144101
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def prepared350107 : ℕ := eval% completeSeed 350107 1144101 halfway350107
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
def begin350107 : List ℕ := eval% markers 350107 1144101 1536 32 prepared350107

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem began350107 : Chain 350107 1144101 1536 begin350107 32 := by
  iterate 32 apply wide_step
  exact first_point
  all_goals decide +kernel

end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def halfway152713 : ℕ := eval% halfway 152713 1154707
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def prepared152713 : ℕ := eval% completeSeed 152713 1154707 halfway152713
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
def begin152713 : List ℕ := eval% markers 152713 1154707 1536 32 prepared152713

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem began152713 : Chain 152713 1154707 1536 begin152713 32 := by
  iterate 32 apply wide_step
  exact first_point
  all_goals decide +kernel

end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def halfway71009 : ℕ := eval% halfway 71009 1185112
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def prepared71009 : ℕ := eval% completeSeed 71009 1185112 halfway71009
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
def begin71009 : List ℕ := eval% markers 71009 1185112 1536 32 prepared71009

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem began71009 : Chain 71009 1185112 1536 begin71009 32 := by
  iterate 32 apply wide_step
  exact first_point
  all_goals decide +kernel

end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def halfway502541 : ℕ := eval% halfway 502541 1199930
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def prepared502541 : ℕ := eval% completeSeed 502541 1199930 halfway502541
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
def begin502541 : List ℕ := eval% markers 502541 1199930 1536 32 prepared502541

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem began502541 : Chain 502541 1199930 1536 begin502541 32 := by
  iterate 32 apply wide_step
  exact first_point
  all_goals decide +kernel

end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table267763 : List ℕ := eval% samples 267763 264115 4096 64 (start 267763 264115 3)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness267763 : Success 267763 := by
  apply certified 267763 264115 3 4096 table267763 64
  · iterate 64 apply track_step
    exact track_zero
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table97919 : List ℕ := eval% guesses 97919 20872 4096 2 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness97919 : Success 97919 := by
  apply prove_row 97919 20872 4096 table97919 2
  · iterate 2 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table387223 : List ℕ := eval% guesses 387223 20951 4096 2 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness387223 : Success 387223 := by
  apply prove_row 387223 20951 4096 table387223 2
  · iterate 2 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table79273 : List ℕ := eval% guesses 79273 21107 4096 2 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness79273 : Success 79273 := by
  apply prove_row 79273 21107 4096 table79273 2
  · iterate 2 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table171607 : List ℕ := eval% guesses 171607 21117 4096 2 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness171607 : Success 171607 := by
  apply prove_row 171607 21117 4096 table171607 2
  · iterate 2 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table300611 : List ℕ := eval% guesses 300611 21194 4096 2 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness300611 : Success 300611 := by
  apply prove_row 300611 21194 4096 table300611 2
  · iterate 2 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table63877 : List ℕ := eval% guesses 63877 21409 4096 2 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness63877 : Success 63877 := by
  apply prove_row 63877 21409 4096 table63877 2
  · iterate 2 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table90595 : List ℕ := eval% guesses 90595 21643 4096 2 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness90595 : Success 90595 := by
  apply prove_row 90595 21643 4096 table90595 2
  · iterate 2 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table343079 : List ℕ := eval% guesses 343079 22092 4096 2 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness343079 : Success 343079 := by
  apply prove_row 343079 22092 4096 table343079 2
  · iterate 2 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table447367 : List ℕ := eval% guesses 447367 22149 4096 2 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness447367 : Success 447367 := by
  apply prove_row 447367 22149 4096 table447367 2
  · iterate 2 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table484241 : List ℕ := eval% guesses 484241 22158 4096 2 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness484241 : Success 484241 := by
  apply prove_row 484241 22158 4096 table484241 2
  · iterate 2 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table114223 : List ℕ := eval% guesses 114223 22463 4096 2 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness114223 : Success 114223 := by
  apply prove_row 114223 22463 4096 table114223 2
  · iterate 2 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table359923 : List ℕ := eval% guesses 359923 22463 4096 2 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness359923 : Success 359923 := by
  apply prove_row 359923 22463 4096 table359923 2
  · iterate 2 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table384791 : List ℕ := eval% guesses 384791 22598 4096 2 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness384791 : Success 384791 := by
  apply prove_row 384791 22598 4096 table384791 2
  · iterate 2 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table149467 : List ℕ := eval% guesses 149467 22949 4096 2 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness149467 : Success 149467 := by
  apply prove_row 149467 22949 4096 table149467 2
  · iterate 2 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table450193 : List ℕ := eval% guesses 450193 23059 4096 2 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness450193 : Success 450193 := by
  apply prove_row 450193 23059 4096 table450193 2
  · iterate 2 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table315433 : List ℕ := eval% guesses 315433 23183 4096 2 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness315433 : Success 315433 := by
  apply prove_row 315433 23183 4096 table315433 2
  · iterate 2 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table190979 : List ℕ := eval% guesses 190979 23244 4096 2 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness190979 : Success 190979 := by
  apply prove_row 190979 23244 4096 table190979 2
  · iterate 2 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table184031 : List ℕ := eval% guesses 184031 23906 4096 2 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness184031 : Success 184031 := by
  apply prove_row 184031 23906 4096 table184031 2
  · iterate 2 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table194563 : List ℕ := eval% guesses 194563 24343 4096 2 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness194563 : Success 194563 := by
  apply prove_row 194563 24343 4096 table194563 2
  · iterate 2 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table227441 : List ℕ := eval% guesses 227441 24590 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness227441 : Success 227441 := by
  apply prove_row 227441 24590 4096 table227441 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table462967 : List ℕ := eval% guesses 462967 24757 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness462967 : Success 462967 := by
  apply prove_row 462967 24757 4096 table462967 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table328687 : List ℕ := eval% guesses 328687 25357 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness328687 : Success 328687 := by
  apply prove_row 328687 25357 4096 table328687 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table34631 : List ℕ := eval% guesses 34631 25390 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness34631 : Success 34631 := by
  apply prove_row 34631 25390 4096 table34631 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table350173 : List ℕ := eval% guesses 350173 25523 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness350173 : Success 350173 := by
  apply prove_row 350173 25523 4096 table350173 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table148151 : List ℕ := eval% guesses 148151 25790 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness148151 : Success 148151 := by
  apply prove_row 148151 25790 4096 table148151 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table14347 : List ℕ := eval% guesses 14347 25997 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness14347 : Success 14347 := by
  apply prove_row 14347 25997 4096 table14347 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table177073 : List ℕ := eval% guesses 177073 26147 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness177073 : Success 177073 := by
  apply prove_row 177073 26147 4096 table177073 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table320503 : List ℕ := eval% guesses 320503 26627 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness320503 : Success 320503 := by
  apply prove_row 320503 26627 4096 table320503 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table25825 : List ℕ := eval% guesses 25825 26961 4096 3 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness25825 : Success 25825 := by
  apply prove_row 25825 26961 4096 table25825 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table403537 : List ℕ := eval% guesses 403537 27505 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness403537 : Success 403537 := by
  apply prove_row 403537 27505 4096 table403537 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table397679 : List ℕ := eval% guesses 397679 27540 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness397679 : Success 397679 := by
  apply prove_row 397679 27540 4096 table397679 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table347201 : List ℕ := eval% guesses 347201 27574 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness347201 : Success 347201 := by
  apply prove_row 347201 27574 4096 table347201 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table228071 : List ℕ := eval% guesses 228071 27662 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness228071 : Success 228071 := by
  apply prove_row 228071 27662 4096 table228071 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table486677 : List ℕ := eval% guesses 486677 27910 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness486677 : Success 486677 := by
  apply prove_row 486677 27910 4096 table486677 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table95411 : List ℕ := eval% guesses 95411 28454 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness95411 : Success 95411 := by
  apply prove_row 95411 28454 4096 table95411 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table85919 : List ℕ := eval% guesses 85919 28516 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness85919 : Success 85919 := by
  apply prove_row 85919 28516 4096 table85919 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table372311 : List ℕ := eval% guesses 372311 28974 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness372311 : Success 372311 := by
  apply prove_row 372311 28974 4096 table372311 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table207839 : List ℕ := eval% guesses 207839 29140 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness207839 : Success 207839 := by
  apply prove_row 207839 29140 4096 table207839 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table368467 : List ℕ := eval% guesses 368467 29221 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness368467 : Success 368467 := by
  apply prove_row 368467 29221 4096 table368467 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table281891 : List ℕ := eval% guesses 281891 29950 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness281891 : Success 281891 := by
  apply prove_row 281891 29950 4096 table281891 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table218651 : List ℕ := eval% guesses 218651 30314 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness218651 : Success 218651 := by
  apply prove_row 218651 30314 4096 table218651 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table323579 : List ℕ := eval% guesses 323579 30324 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness323579 : Success 323579 := by
  apply prove_row 323579 30324 4096 table323579 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table131227 : List ℕ := eval% guesses 131227 30441 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness131227 : Success 131227 := by
  apply prove_row 131227 30441 4096 table131227 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table69059 : List ℕ := eval% guesses 69059 31344 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness69059 : Success 69059 := by
  apply prove_row 69059 31344 4096 table69059 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table350617 : List ℕ := eval% guesses 350617 31493 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness350617 : Success 350617 := by
  apply prove_row 350617 31493 4096 table350617 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table410803 : List ℕ := eval% guesses 410803 31895 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness410803 : Success 410803 := by
  apply prove_row 410803 31895 4096 table410803 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table10391 : List ℕ := eval% guesses 10391 31914 4096 3 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness10391 : Success 10391 := by
  apply prove_row 10391 31914 4096 table10391 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table69301 : List ℕ := eval% guesses 69301 32437 4096 3 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness69301 : Success 69301 := by
  apply prove_row 69301 32437 4096 table69301 3
  · iterate 3 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraE : List ℕ := [97919, 387223, 79273, 171607, 300611, 63877, 90595, 343079, 447367, 484241, 114223, 359923, 384791, 149467, 450193, 315433, 190979, 184031, 194563, 227441, 462967, 328687, 34631, 350173, 148151, 14347, 177073, 320503, 25825, 403537, 397679, 347201, 228071, 486677, 95411, 85919, 372311, 207839, 368467, 281891, 218651, 323579, 131227, 69059, 350617, 410803, 10391, 69301]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneE : ∀ k ∈ extraE, Success k := by
  unfold extraE
  exact
    extend witness97919 <|
    extend witness387223 <|
    extend witness79273 <|
    extend witness171607 <|
    extend witness300611 <|
    extend witness63877 <|
    extend witness90595 <|
    extend witness343079 <|
    extend witness447367 <|
    extend witness484241 <|
    extend witness114223 <|
    extend witness359923 <|
    extend witness384791 <|
    extend witness149467 <|
    extend witness450193 <|
    extend witness315433 <|
    extend witness190979 <|
    extend witness184031 <|
    extend witness194563 <|
    extend witness227441 <|
    extend witness462967 <|
    extend witness328687 <|
    extend witness34631 <|
    extend witness350173 <|
    extend witness148151 <|
    extend witness14347 <|
    extend witness177073 <|
    extend witness320503 <|
    extend witness25825 <|
    extend witness403537 <|
    extend witness397679 <|
    extend witness347201 <|
    extend witness228071 <|
    extend witness486677 <|
    extend witness95411 <|
    extend witness85919 <|
    extend witness372311 <|
    extend witness207839 <|
    extend witness368467 <|
    extend witness281891 <|
    extend witness218651 <|
    extend witness323579 <|
    extend witness131227 <|
    extend witness69059 <|
    extend witness350617 <|
    extend witness410803 <|
    extend witness10391 <|
    extend witness69301 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table233833 : List ℕ := eval% guesses 233833 32983 4096 4 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness233833 : Success 233833 := by
  apply prove_row 233833 32983 4096 table233833 4
  · iterate 4 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table137951 : List ℕ := eval% guesses 137951 33094 4096 4 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness137951 : Success 137951 := by
  apply prove_row 137951 33094 4096 table137951 4
  · iterate 4 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table140921 : List ℕ := eval% guesses 140921 33234 4096 4 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness140921 : Success 140921 := by
  apply prove_row 140921 33234 4096 table140921 4
  · iterate 4 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table465089 : List ℕ := eval% guesses 465089 33868 4096 4 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness465089 : Success 465089 := by
  apply prove_row 465089 33868 4096 table465089 4
  · iterate 4 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table424499 : List ℕ := eval% guesses 424499 34168 4096 4 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness424499 : Success 424499 := by
  apply prove_row 424499 34168 4096 table424499 4
  · iterate 4 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table385627 : List ℕ := eval% guesses 385627 34229 4096 4 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness385627 : Success 385627 := by
  apply prove_row 385627 34229 4096 table385627 4
  · iterate 4 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table133211 : List ℕ := eval% guesses 133211 34342 4096 4 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness133211 : Success 133211 := by
  apply prove_row 133211 34342 4096 table133211 4
  · iterate 4 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table25079 : List ℕ := eval% guesses 25079 34660 4096 4 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness25079 : Success 25079 := by
  apply prove_row 25079 34660 4096 table25079 4
  · iterate 4 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table348059 : List ℕ := eval% guesses 348059 34660 4096 4 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness348059 : Success 348059 := by
  apply prove_row 348059 34660 4096 table348059 4
  · iterate 4 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table423403 : List ℕ := eval% guesses 423403 34691 4096 4 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness423403 : Success 423403 := by
  apply prove_row 423403 34691 4096 table423403 4
  · iterate 4 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table300389 : List ℕ := eval% guesses 300389 34768 4096 4 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness300389 : Success 300389 := by
  apply prove_row 300389 34768 4096 table300389 4
  · iterate 4 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table264403 : List ℕ := eval% guesses 264403 35147 4096 4 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness264403 : Success 264403 := by
  apply prove_row 264403 35147 4096 table264403 4
  · iterate 4 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table404527 : List ℕ := eval% guesses 404527 37265 4096 4 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness404527 : Success 404527 := by
  apply prove_row 404527 37265 4096 table404527 4
  · iterate 4 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table289409 : List ℕ := eval% guesses 289409 37444 4096 4 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness289409 : Success 289409 := by
  apply prove_row 289409 37444 4096 table289409 4
  · iterate 4 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table175379 : List ℕ := eval% guesses 175379 37676 4096 4 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness175379 : Success 175379 := by
  apply prove_row 175379 37676 4096 table175379 4
  · iterate 4 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table314203 : List ℕ := eval% guesses 314203 38267 4096 4 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness314203 : Success 314203 := by
  apply prove_row 314203 38267 4096 table314203 4
  · iterate 4 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table382229 : List ℕ := eval% guesses 382229 39004 4096 4 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness382229 : Success 382229 := by
  apply prove_row 382229 39004 4096 table382229 4
  · iterate 4 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table104549 : List ℕ := eval% guesses 104549 39744 4096 4 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness104549 : Success 104549 := by
  apply prove_row 104549 39744 4096 table104549 4
  · iterate 4 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table401879 : List ℕ := eval% guesses 401879 39864 4096 4 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness401879 : Success 401879 := by
  apply prove_row 401879 39864 4096 table401879 4
  · iterate 4 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table64387 : List ℕ := eval% guesses 64387 40249 4096 4 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness64387 : Success 64387 := by
  apply prove_row 64387 40249 4096 table64387 4
  · iterate 4 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table3817 : List ℕ := eval% guesses 3817 40381 4096 4 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness3817 : Success 3817 := by
  apply prove_row 3817 40381 4096 table3817 4
  · iterate 4 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table57311 : List ℕ := eval% guesses 57311 40498 4096 4 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness57311 : Success 57311 := by
  apply prove_row 57311 40498 4096 table57311 4
  · iterate 4 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table318431 : List ℕ := eval% guesses 318431 40618 4096 4 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness318431 : Success 318431 := by
  apply prove_row 318431 40618 4096 table318431 4
  · iterate 4 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table358243 : List ℕ := eval% guesses 358243 40707 4096 4 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness358243 : Success 358243 := by
  apply prove_row 358243 40707 4096 table358243 4
  · iterate 4 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table406253 : List ℕ := eval% guesses 406253 40948 4096 5 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness406253 : Success 406253 := by
  apply prove_row 406253 40948 4096 table406253 5
  · iterate 5 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table177479 : List ℕ := eval% guesses 177479 41032 4096 5 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness177479 : Success 177479 := by
  apply prove_row 177479 41032 4096 table177479 5
  · iterate 5 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table487811 : List ℕ := eval% guesses 487811 42478 4096 5 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness487811 : Success 487811 := by
  apply prove_row 487811 42478 4096 table487811 5
  · iterate 5 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table341443 : List ℕ := eval% guesses 341443 42575 4096 5 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness341443 : Success 341443 := by
  apply prove_row 341443 42575 4096 table341443 5
  · iterate 5 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table254587 : List ℕ := eval% guesses 254587 42953 4096 5 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness254587 : Success 254587 := by
  apply prove_row 254587 42953 4096 table254587 5
  · iterate 5 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table107069 : List ℕ := eval% guesses 107069 43280 4096 5 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness107069 : Success 107069 := by
  apply prove_row 107069 43280 4096 table107069 5
  · iterate 5 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table209227 : List ℕ := eval% guesses 209227 43481 4096 5 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness209227 : Success 209227 := by
  apply prove_row 209227 43481 4096 table209227 5
  · iterate 5 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table381193 : List ℕ := eval% guesses 381193 43627 4096 5 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness381193 : Success 381193 := by
  apply prove_row 381193 43627 4096 table381193 5
  · iterate 5 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table86833 : List ℕ := eval% guesses 86833 44747 4096 5 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness86833 : Success 86833 := by
  apply prove_row 86833 44747 4096 table86833 5
  · iterate 5 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table308351 : List ℕ := eval% guesses 308351 45326 4096 5 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness308351 : Success 308351 := by
  apply prove_row 308351 45326 4096 table308351 5
  · iterate 5 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraF : List ℕ := [233833, 137951, 140921, 465089, 424499, 385627, 133211, 25079, 348059, 423403, 300389, 264403, 404527, 289409, 175379, 314203, 382229, 104549, 401879, 64387, 3817, 57311, 318431, 358243, 406253, 177479, 487811, 341443, 254587, 107069, 209227, 381193, 86833, 308351]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneF : ∀ k ∈ extraF, Success k := by
  unfold extraF
  exact
    extend witness233833 <|
    extend witness137951 <|
    extend witness140921 <|
    extend witness465089 <|
    extend witness424499 <|
    extend witness385627 <|
    extend witness133211 <|
    extend witness25079 <|
    extend witness348059 <|
    extend witness423403 <|
    extend witness300389 <|
    extend witness264403 <|
    extend witness404527 <|
    extend witness289409 <|
    extend witness175379 <|
    extend witness314203 <|
    extend witness382229 <|
    extend witness104549 <|
    extend witness401879 <|
    extend witness64387 <|
    extend witness3817 <|
    extend witness57311 <|
    extend witness318431 <|
    extend witness358243 <|
    extend witness406253 <|
    extend witness177479 <|
    extend witness487811 <|
    extend witness341443 <|
    extend witness254587 <|
    extend witness107069 <|
    extend witness209227 <|
    extend witness381193 <|
    extend witness86833 <|
    extend witness308351 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table320531 : List ℕ := eval% guesses 320531 46318 4096 5 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness320531 : Success 320531 := by
  apply prove_row 320531 46318 4096 table320531 5
  · iterate 5 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table410489 : List ℕ := eval% guesses 410489 47596 4096 5 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness410489 : Success 410489 := by
  apply prove_row 410489 47596 4096 table410489 5
  · iterate 5 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table164789 : List ℕ := eval% guesses 164789 48268 4096 5 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness164789 : Success 164789 := by
  apply prove_row 164789 48268 4096 table164789 5
  · iterate 5 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table152729 : List ℕ := eval% guesses 152729 48348 4096 5 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness152729 : Success 152729 := by
  apply prove_row 152729 48348 4096 table152729 5
  · iterate 5 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table82987 : List ℕ := eval% guesses 82987 49489 4096 6 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness82987 : Success 82987 := by
  apply prove_row 82987 49489 4096 table82987 6
  · iterate 6 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table338321 : List ℕ := eval% guesses 338321 49538 4096 6 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness338321 : Success 338321 := by
  apply prove_row 338321 49538 4096 table338321 6
  · iterate 6 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table453433 : List ℕ := eval% guesses 453433 49775 4096 6 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness453433 : Success 453433 := by
  apply prove_row 453433 49775 4096 table453433 6
  · iterate 6 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table353557 : List ℕ := eval% guesses 353557 51833 4096 6 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness353557 : Success 353557 := by
  apply prove_row 353557 51833 4096 table353557 6
  · iterate 6 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table33569 : List ℕ := eval% guesses 33569 52512 4096 6 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness33569 : Success 33569 := by
  apply prove_row 33569 52512 4096 table33569 6
  · iterate 6 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table111883 : List ℕ := eval% guesses 111883 54415 4096 6 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness111883 : Success 111883 := by
  apply prove_row 111883 54415 4096 table111883 6
  · iterate 6 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table220511 : List ℕ := eval% guesses 220511 54890 4096 6 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness220511 : Success 220511 := by
  apply prove_row 220511 54890 4096 table220511 6
  · iterate 6 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table213719 : List ℕ := eval% guesses 213719 54996 4096 6 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness213719 : Success 213719 := by
  apply prove_row 213719 54996 4096 table213719 6
  · iterate 6 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table478837 : List ℕ := eval% guesses 478837 55081 4096 6 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness478837 : Success 478837 := by
  apply prove_row 478837 55081 4096 table478837 6
  · iterate 6 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table438071 : List ℕ := eval% guesses 438071 55986 4096 6 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness438071 : Success 438071 := by
  apply prove_row 438071 55986 4096 table438071 6
  · iterate 6 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table278077 : List ℕ := eval% guesses 278077 56913 4096 6 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness278077 : Success 278077 := by
  apply prove_row 278077 56913 4096 table278077 6
  · iterate 6 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table16829 : List ℕ := eval% guesses 16829 57728 4096 7 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness16829 : Success 16829 := by
  apply prove_row 16829 57728 4096 table16829 7
  · iterate 7 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table453581 : List ℕ := eval% guesses 453581 58266 4096 7 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness453581 : Success 453581 := by
  apply prove_row 453581 58266 4096 table453581 7
  · iterate 7 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table116531 : List ℕ := eval% guesses 116531 59782 4096 7 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness116531 : Success 116531 := by
  apply prove_row 116531 59782 4096 table116531 7
  · iterate 7 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table497647 : List ℕ := eval% guesses 497647 59825 4096 7 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness497647 : Success 497647 := by
  apply prove_row 497647 59825 4096 table497647 7
  · iterate 7 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table468311 : List ℕ := eval% guesses 468311 59978 4096 7 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness468311 : Success 468311 := by
  apply prove_row 468311 59978 4096 table468311 7
  · iterate 7 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table300637 : List ℕ := eval% guesses 300637 60109 4096 7 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness300637 : Success 300637 := by
  apply prove_row 300637 60109 4096 table300637 7
  · iterate 7 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table288907 : List ℕ := eval% guesses 288907 60485 4096 7 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness288907 : Success 288907 := by
  apply prove_row 288907 60485 4096 table288907 7
  · iterate 7 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table461861 : List ℕ := eval% guesses 461861 61762 4096 7 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness461861 : Success 461861 := by
  apply prove_row 461861 61762 4096 table461861 7
  · iterate 7 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table57359 : List ℕ := eval% guesses 57359 62500 4096 7 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness57359 : Success 57359 := by
  apply prove_row 57359 62500 4096 table57359 7
  · iterate 7 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table297581 : List ℕ := eval% guesses 297581 62982 4096 7 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness297581 : Success 297581 := by
  apply prove_row 297581 62982 4096 table297581 7
  · iterate 7 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table431173 : List ℕ := eval% guesses 431173 63643 4096 7 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness431173 : Success 431173 := by
  apply prove_row 431173 63643 4096 table431173 7
  · iterate 7 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table81313 : List ℕ := eval% guesses 81313 64619 4096 7 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness81313 : Success 81313 := by
  apply prove_row 81313 64619 4096 table81313 7
  · iterate 7 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table44107 : List ℕ := eval% guesses 44107 65173 4096 7 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness44107 : Success 44107 := by
  apply prove_row 44107 65173 4096 table44107 7
  · iterate 7 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraG : List ℕ := [320531, 410489, 164789, 152729, 82987, 338321, 453433, 353557, 33569, 111883, 220511, 213719, 478837, 438071, 278077, 16829, 453581, 116531, 497647, 468311, 300637, 288907, 461861, 57359, 297581, 431173, 81313, 44107]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneG : ∀ k ∈ extraG, Success k := by
  unfold extraG
  exact
    extend witness320531 <|
    extend witness410489 <|
    extend witness164789 <|
    extend witness152729 <|
    extend witness82987 <|
    extend witness338321 <|
    extend witness453433 <|
    extend witness353557 <|
    extend witness33569 <|
    extend witness111883 <|
    extend witness220511 <|
    extend witness213719 <|
    extend witness478837 <|
    extend witness438071 <|
    extend witness278077 <|
    extend witness16829 <|
    extend witness453581 <|
    extend witness116531 <|
    extend witness497647 <|
    extend witness468311 <|
    extend witness300637 <|
    extend witness288907 <|
    extend witness461861 <|
    extend witness57359 <|
    extend witness297581 <|
    extend witness431173 <|
    extend witness81313 <|
    extend witness44107 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table399281 : List ℕ := eval% guesses 399281 67798 4096 8 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness399281 : Success 399281 := by
  apply prove_row 399281 67798 4096 table399281 8
  · iterate 8 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table124663 : List ℕ := eval% guesses 124663 68939 4096 8 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness124663 : Success 124663 := by
  apply prove_row 124663 68939 4096 table124663 8
  · iterate 8 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table131623 : List ℕ := eval% guesses 131623 69099 4096 8 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness131623 : Success 131623 := by
  apply prove_row 131623 69099 4096 table131623 8
  · iterate 8 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table77099 : List ℕ := eval% guesses 77099 69356 4096 8 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness77099 : Success 77099 := by
  apply prove_row 77099 69356 4096 table77099 8
  · iterate 8 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table392923 : List ℕ := eval% guesses 392923 70827 4096 8 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness392923 : Success 392923 := by
  apply prove_row 392923 70827 4096 table392923 8
  · iterate 8 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table41983 : List ℕ := eval% guesses 41983 72347 4096 8 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness41983 : Success 41983 := by
  apply prove_row 41983 72347 4096 table41983 8
  · iterate 8 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table464909 : List ℕ := eval% guesses 464909 73740 4096 9 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness464909 : Success 464909 := by
  apply prove_row 464909 73740 4096 table464909 9
  · iterate 9 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table392317 : List ℕ := eval% guesses 392317 74281 4096 9 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness392317 : Success 392317 := by
  apply prove_row 392317 74281 4096 table392317 9
  · iterate 9 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table162943 : List ℕ := eval% guesses 162943 74319 4096 9 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness162943 : Success 162943 := by
  apply prove_row 162943 74319 4096 table162943 9
  · iterate 9 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table467639 : List ℕ := eval% guesses 467639 74496 4096 9 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness467639 : Success 467639 := by
  apply prove_row 467639 74496 4096 table467639 9
  · iterate 9 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table95561 : List ℕ := eval% guesses 95561 76754 4096 9 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness95561 : Success 95561 := by
  apply prove_row 95561 76754 4096 table95561 9
  · iterate 9 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table301151 : List ℕ := eval% guesses 301151 78326 4096 9 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness301151 : Success 301151 := by
  apply prove_row 301151 78326 4096 table301151 9
  · iterate 9 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table30689 : List ℕ := eval% guesses 30689 78560 4096 9 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness30689 : Success 30689 := by
  apply prove_row 30689 78560 4096 table30689 9
  · iterate 9 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table83323 : List ℕ := eval% guesses 83323 83079 4096 10 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness83323 : Success 83323 := by
  apply prove_row 83323 83079 4096 table83323 10
  · iterate 10 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table245533 : List ℕ := eval% guesses 245533 84667 4096 10 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness245533 : Success 245533 := by
  apply prove_row 245533 84667 4096 table245533 10
  · iterate 10 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table404429 : List ℕ := eval% guesses 404429 85344 4096 10 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness404429 : Success 404429 := by
  apply prove_row 404429 85344 4096 table404429 10
  · iterate 10 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table138097 : List ℕ := eval% guesses 138097 86401 4096 10 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness138097 : Success 138097 := by
  apply prove_row 138097 86401 4096 table138097 10
  · iterate 10 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table275377 : List ℕ := eval% guesses 275377 89937 4096 10 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness275377 : Success 275377 := by
  apply prove_row 275377 89937 4096 table275377 10
  · iterate 10 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraH : List ℕ := [399281, 124663, 131623, 77099, 392923, 41983, 464909, 392317, 162943, 467639, 95561, 301151, 30689, 83323, 245533, 404429, 138097, 275377]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneH : ∀ k ∈ extraH, Success k := by
  unfold extraH
  exact
    extend witness399281 <|
    extend witness124663 <|
    extend witness131623 <|
    extend witness77099 <|
    extend witness392923 <|
    extend witness41983 <|
    extend witness464909 <|
    extend witness392317 <|
    extend witness162943 <|
    extend witness467639 <|
    extend witness95561 <|
    extend witness301151 <|
    extend witness30689 <|
    extend witness83323 <|
    extend witness245533 <|
    extend witness404429 <|
    extend witness138097 <|
    extend witness275377 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table224891 : List ℕ := eval% guesses 224891 92214 4096 11 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness224891 : Success 224891 := by
  apply prove_row 224891 92214 4096 table224891 11
  · iterate 11 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table364331 : List ℕ := eval% guesses 364331 92626 4096 11 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness364331 : Success 364331 := by
  apply prove_row 364331 92626 4096 table364331 11
  · iterate 11 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table124439 : List ℕ := eval% guesses 124439 94176 4096 11 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness124439 : Success 124439 := by
  apply prove_row 124439 94176 4096 table124439 11
  · iterate 11 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table217963 : List ℕ := eval% guesses 217963 95111 4096 11 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness217963 : Success 217963 := by
  apply prove_row 217963 95111 4096 table217963 11
  · iterate 11 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table302111 : List ℕ := eval% guesses 302111 96282 4096 11 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness302111 : Success 302111 := by
  apply prove_row 302111 96282 4096 table302111 11
  · iterate 11 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table170069 : List ℕ := eval% guesses 170069 96828 4096 11 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness170069 : Success 170069 := by
  apply prove_row 170069 96828 4096 table170069 11
  · iterate 11 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table179743 : List ℕ := eval% guesses 179743 99731 4096 12 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness179743 : Success 179743 := by
  apply prove_row 179743 99731 4096 table179743 12
  · iterate 12 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table296321 : List ℕ := eval% guesses 296321 101594 4096 12 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness296321 : Success 296321 := by
  apply prove_row 296321 101594 4096 table296321 12
  · iterate 12 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table332201 : List ℕ := eval% guesses 332201 103498 4096 12 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness332201 : Success 332201 := by
  apply prove_row 332201 103498 4096 table332201 12
  · iterate 12 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table462079 : List ℕ := eval% guesses 462079 105187 4096 12 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness462079 : Success 462079 := by
  apply prove_row 462079 105187 4096 table462079 12
  · iterate 12 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table477311 : List ℕ := eval% guesses 477311 105214 4096 12 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness477311 : Success 477311 := by
  apply prove_row 477311 105214 4096 table477311 12
  · iterate 12 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table48703 : List ℕ := eval% guesses 48703 109415 4096 13 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness48703 : Success 48703 := by
  apply prove_row 48703 109415 4096 table48703 13
  · iterate 13 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table150103 : List ℕ := eval% guesses 150103 111391 4096 13 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness150103 : Success 150103 := by
  apply prove_row 150103 111391 4096 table150103 13
  · iterate 13 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraI : List ℕ := [224891, 364331, 124439, 217963, 302111, 170069, 179743, 296321, 332201, 462079, 477311, 48703, 150103]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneI : ∀ k ∈ extraI, Success k := by
  unfold extraI
  exact
    extend witness224891 <|
    extend witness364331 <|
    extend witness124439 <|
    extend witness217963 <|
    extend witness302111 <|
    extend witness170069 <|
    extend witness179743 <|
    extend witness296321 <|
    extend witness332201 <|
    extend witness462079 <|
    extend witness477311 <|
    extend witness48703 <|
    extend witness150103 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table444847 : List ℕ := eval% guesses 444847 112497 4096 13 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness444847 : Success 444847 := by
  apply prove_row 444847 112497 4096 table444847 13
  · iterate 13 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table483479 : List ℕ := eval% guesses 483479 115376 4096 14 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness483479 : Success 483479 := by
  apply prove_row 483479 115376 4096 table483479 14
  · iterate 14 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table362707 : List ℕ := eval% guesses 362707 119925 4096 14 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness362707 : Success 362707 := by
  apply prove_row 362707 119925 4096 table362707 14
  · iterate 14 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table358889 : List ℕ := eval% guesses 358889 122900 4096 15 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness358889 : Success 358889 := by
  apply prove_row 358889 122900 4096 table358889 15
  · iterate 15 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table420067 : List ℕ := eval% guesses 420067 125733 4096 15 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness420067 : Success 420067 := by
  apply prove_row 420067 125733 4096 table420067 15
  · iterate 15 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table182939 : List ℕ := eval% guesses 182939 127180 4096 15 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness182939 : Success 182939 := by
  apply prove_row 182939 127180 4096 table182939 15
  · iterate 15 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraJ : List ℕ := [444847, 483479, 362707, 358889, 420067, 182939]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneJ : ∀ k ∈ extraJ, Success k := by
  unfold extraJ
  exact
    extend witness444847 <|
    extend witness483479 <|
    extend witness362707 <|
    extend witness358889 <|
    extend witness420067 <|
    extend witness182939 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table438523 : List ℕ := eval% guesses 438523 135415 4096 16 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness438523 : Success 438523 := by
  apply prove_row 438523 135415 4096 table438523 16
  · iterate 16 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table130297 : List ℕ := eval% guesses 130297 136645 4096 16 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness130297 : Success 130297 := by
  apply prove_row 130297 136645 4096 table130297 16
  · iterate 16 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table499031 : List ℕ := eval% guesses 499031 139894 4096 17 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness499031 : Success 499031 := by
  apply prove_row 499031 139894 4096 table499031 17
  · iterate 17 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table190229 : List ℕ := eval% guesses 190229 141576 4096 17 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness190229 : Success 190229 := by
  apply prove_row 190229 141576 4096 table190229 17
  · iterate 17 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table178747 : List ℕ := eval% guesses 178747 144789 4096 17 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness178747 : Success 178747 := by
  apply prove_row 178747 144789 4096 table178747 17
  · iterate 17 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table256267 : List ℕ := eval% guesses 256267 148941 4096 18 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness256267 : Success 256267 := by
  apply prove_row 256267 148941 4096 table256267 18
  · iterate 18 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table185767 : List ℕ := eval% guesses 185767 149009 4096 18 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness185767 : Success 185767 := by
  apply prove_row 185767 149009 4096 table185767 18
  · iterate 18 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraK : List ℕ := [438523, 130297, 499031, 190229, 178747, 256267, 185767]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneK : ∀ k ∈ extraK, Success k := by
  unfold extraK
  exact
    extend witness438523 <|
    extend witness130297 <|
    extend witness499031 <|
    extend witness190229 <|
    extend witness178747 <|
    extend witness256267 <|
    extend witness185767 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table111763 : List ℕ := eval% guesses 111763 155551 4096 18 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness111763 : Success 111763 := by
  apply prove_row 111763 155551 4096 table111763 18
  · iterate 18 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table325859 : List ℕ := eval% guesses 325859 156148 4096 19 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness325859 : Success 325859 := by
  apply prove_row 325859 156148 4096 table325859 19
  · iterate 19 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table471127 : List ℕ := eval% guesses 471127 157629 4096 19 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness471127 : Success 471127 := by
  apply prove_row 471127 157629 4096 table471127 19
  · iterate 19 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table107167 : List ℕ := eval% guesses 107167 159161 4096 19 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness107167 : Success 107167 := by
  apply prove_row 107167 159161 4096 table107167 19
  · iterate 19 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table11519 : List ℕ := eval% guesses 11519 164444 4096 20 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness11519 : Success 11519 := by
  apply prove_row 11519 164444 4096 table11519 20
  · iterate 20 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table111253 : List ℕ := eval% guesses 111253 165379 4096 20 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness111253 : Success 111253 := by
  apply prove_row 111253 165379 4096 table111253 20
  · iterate 20 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraL : List ℕ := [111763, 325859, 471127, 107167, 11519, 111253]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneL : ∀ k ∈ extraL, Success k := by
  unfold extraL
  exact
    extend witness111763 <|
    extend witness325859 <|
    extend witness471127 <|
    extend witness107167 <|
    extend witness11519 <|
    extend witness111253 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table103811 : List ℕ := eval% points 103811 114034 4096 9 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness103811 : Success 103811 := by
  apply wide_end 103811 114034 4096 table103811 9
  · iterate 9 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraLast : List ℕ := [103811]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneLast : ∀ k ∈ extraLast, Success k := by
  unfold extraLast
  exact
    extend witness103811 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table159821 : List ℕ := eval% guesses 159821 168770 4096 20 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness159821 : Success 159821 := by
  apply prove_row 159821 168770 4096 table159821 20
  · iterate 20 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table14459 : List ℕ := eval% guesses 14459 171144 4096 20 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness14459 : Success 14459 := by
  apply prove_row 14459 171144 4096 table14459 20
  · iterate 20 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table37837 : List ℕ := eval% guesses 37837 180873 4096 22 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness37837 : Success 37837 := by
  apply prove_row 37837 180873 4096 table37837 22
  · iterate 22 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table281143 : List ℕ := eval% guesses 281143 187639 4096 22 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness281143 : Success 281143 := by
  apply prove_row 281143 187639 4096 table281143 22
  · iterate 22 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraM : List ℕ := [159821, 14459, 37837, 281143]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneM : ∀ k ∈ extraM, Success k := by
  unfold extraM
  exact
    extend witness159821 <|
    extend witness14459 <|
    extend witness37837 <|
    extend witness281143 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table285191 : List ℕ := eval% guesses 285191 201138 4096 24 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness285191 : Success 285191 := by
  apply prove_row 285191 201138 4096 table285191 24
  · iterate 24 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table331139 : List ℕ := eval% guesses 331139 201240 4096 24 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness331139 : Success 331139 := by
  apply prove_row 331139 201240 4096 table331139 24
  · iterate 24 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table370421 : List ℕ := eval% guesses 370421 201442 4096 24 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness370421 : Success 370421 := by
  apply prove_row 370421 201442 4096 table370421 24
  · iterate 24 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table132071 : List ℕ := eval% guesses 132071 202098 4096 24 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness132071 : Success 132071 := by
  apply prove_row 132071 202098 4096 table132071 24
  · iterate 24 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table408247 : List ℕ := eval% guesses 408247 205469 4096 25 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness408247 : Success 408247 := by
  apply prove_row 408247 205469 4096 table408247 25
  · iterate 25 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table132599 : List ℕ := eval% guesses 132599 206032 4096 25 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness132599 : Success 132599 := by
  apply prove_row 132599 206032 4096 table132599 25
  · iterate 25 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraN : List ℕ := [285191, 331139, 370421, 132071, 408247, 132599]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneN : ∀ k ∈ extraN, Success k := by
  unfold extraN
  exact
    extend witness285191 <|
    extend witness331139 <|
    extend witness370421 <|
    extend witness132071 <|
    extend witness408247 <|
    extend witness132599 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table485773 : List ℕ := eval% guesses 485773 216487 4096 26 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness485773 : Success 485773 := by
  apply prove_row 485773 216487 4096 table485773 26
  · iterate 26 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table393209 : List ℕ := eval% guesses 393209 221216 4096 27 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness393209 : Success 393209 := by
  apply prove_row 393209 221216 4096 table393209 27
  · iterate 27 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table105697 : List ℕ := eval% guesses 105697 223233 4096 27 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness105697 : Success 105697 := by
  apply prove_row 105697 223233 4096 table105697 27
  · iterate 27 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table105569 : List ℕ := eval% guesses 105569 235200 4096 28 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness105569 : Success 105569 := by
  apply prove_row 105569 235200 4096 table105569 28
  · iterate 28 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table321043 : List ℕ := eval% guesses 321043 238303 4096 29 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness321043 : Success 321043 := by
  apply prove_row 321043 238303 4096 table321043 29
  · iterate 29 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table25229 : List ℕ := eval% guesses 25229 238652 4096 29 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness25229 : Success 25229 := by
  apply prove_row 25229 238652 4096 table25229 29
  · iterate 29 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraO : List ℕ := [485773, 393209, 105697, 105569, 321043, 25229]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneO : ∀ k ∈ extraO, Success k := by
  unfold extraO
  exact
    extend witness485773 <|
    extend witness393209 <|
    extend witness105697 <|
    extend witness105569 <|
    extend witness321043 <|
    extend witness25229 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table307211 : List ℕ := eval% guesses 307211 241978 4096 29 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness307211 : Success 307211 := by
  apply prove_row 307211 241978 4096 table307211 29
  · iterate 29 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table217807 : List ℕ := eval% guesses 217807 243537 4096 29 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness217807 : Success 217807 := by
  apply prove_row 217807 243537 4096 table217807 29
  · iterate 29 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table466783 : List ℕ := eval% guesses 466783 245839 4096 30 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness466783 : Success 466783 := by
  apply prove_row 466783 245839 4096 table466783 30
  · iterate 30 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraP : List ℕ := [307211, 217807, 466783]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneP : ∀ k ∈ extraP, Success k := by
  unfold extraP
  exact
    extend witness307211 <|
    extend witness217807 <|
    extend witness466783 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table392737 : List ℕ := eval% guesses 392737 248517 4096 30 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness392737 : Success 392737 := by
  apply prove_row 392737 248517 4096 table392737 30
  · iterate 30 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table81517 : List ℕ := eval% guesses 81517 258321 4096 31 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness81517 : Success 81517 := by
  apply prove_row 81517 258321 4096 table81517 31
  · iterate 31 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table144817 : List ℕ := eval% guesses 144817 258857 4096 31 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness144817 : Success 144817 := by
  apply prove_row 144817 258857 4096 table144817 31
  · iterate 31 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraQ : List ℕ := [392737, 81517, 144817]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneQ : ∀ k ∈ extraQ, Success k := by
  unfold extraQ
  exact
    extend witness392737 <|
    extend witness81517 <|
    extend witness144817 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table27253 : List ℕ := eval% points 27253 272347 4096 22 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness27253 : Success 27253 := by
  apply prove_third 27253 272347 4096 table27253 22
  · iterate 22 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table130139 : List ℕ := eval% points 130139 280296 4096 22 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness130139 : Success 130139 := by
  apply prove_third 130139 280296 4096 table130139 22
  · iterate 22 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraR : List ℕ := [27253, 130139]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneR : ∀ k ∈ extraR, Success k := by
  unfold extraR
  exact
    extend witness27253 <|
    extend witness130139 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table159371 : List ℕ := eval% points 159371 284166 4096 23 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness159371 : Success 159371 := by
  apply prove_third 159371 284166 4096 table159371 23
  · iterate 23 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table245051 : List ℕ := eval% points 245051 285750 4096 23 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness245051 : Success 245051 := by
  apply prove_third 245051 285750 4096 table245051 23
  · iterate 23 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table39269 : List ℕ := eval% points 39269 287048 4096 23 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness39269 : Success 39269 := by
  apply prove_third 39269 287048 4096 table39269 23
  · iterate 23 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table376993 : List ℕ := eval% points 376993 293603 4096 23 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness376993 : Success 376993 := by
  apply prove_third 376993 293603 4096 table376993 23
  · iterate 23 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table235601 : List ℕ := eval% points 235601 295338 4096 24 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness235601 : Success 235601 := by
  apply prove_third 235601 295338 4096 table235601 24
  · iterate 24 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraS : List ℕ := [159371, 245051, 39269, 376993, 235601]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneS : ∀ k ∈ extraS, Success k := by
  unfold extraS
  exact
    extend witness159371 <|
    extend witness245051 <|
    extend witness39269 <|
    extend witness376993 <|
    extend witness235601 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table220063 : List ℕ := eval% points 220063 306335 4096 24 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness220063 : Success 220063 := by
  apply prove_third 220063 306335 4096 table220063 24
  · iterate 24 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table42779 : List ℕ := eval% points 42779 322908 4096 26 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness42779 : Success 42779 := by
  apply prove_third 42779 322908 4096 table42779 26
  · iterate 26 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table189463 : List ℕ := eval% points 189463 324103 4096 26 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness189463 : Success 189463 := by
  apply prove_third 189463 324103 4096 table189463 26
  · iterate 26 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraT : List ℕ := [220063, 42779, 189463]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneT : ∀ k ∈ extraT, Success k := by
  unfold extraT
  exact
    extend witness220063 <|
    extend witness42779 <|
    extend witness189463 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table104917 : List ℕ := eval% points 104917 340181 4096 27 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness104917 : Success 104917 := by
  apply prove_third 104917 340181 4096 table104917 27
  · iterate 27 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table148901 : List ℕ := eval% points 148901 360338 4096 29 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness148901 : Success 148901 := by
  apply prove_third 148901 360338 4096 table148901 29
  · iterate 29 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table443857 : List ℕ := eval% points 443857 369457 4096 30 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness443857 : Success 443857 := by
  apply prove_third 443857 369457 4096 table443857 30
  · iterate 30 apply next_point
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraU : List ℕ := [104917, 148901, 443857]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneU : ∀ k ∈ extraU, Success k := by
  unfold extraU
  exact
    extend witness104917 <|
    extend witness148901 <|
    extend witness443857 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table398533 : List ℕ := eval% points 398533 419107 3072 45 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness398533 : Success 398533 := by
  apply wide_end 398533 419107 3072 table398533 45
  · iterate 45 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW15 : List ℕ := [398533]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW15 : ∀ k ∈ extraW15, Success k := by
  unfold extraW15
  exact
    extend witness398533 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table416413 : List ℕ := eval% points 416413 424791 3072 46 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness416413 : Success 416413 := by
  apply wide_end 416413 424791 3072 table416413 46
  · iterate 46 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW16 : List ℕ := [416413]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW16 : ∀ k ∈ extraW16, Success k := by
  unfold extraW16
  exact
    extend witness416413 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table46271 : List ℕ := eval% points 46271 428210 3072 46 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness46271 : Success 46271 := by
  apply wide_end 46271 428210 3072 table46271 46
  · iterate 46 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW17 : List ℕ := [46271]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW17 : ∀ k ∈ extraW17, Success k := by
  unfold extraW17
  exact
    extend witness46271 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table299617 : List ℕ := eval% points 299617 428917 3072 46 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness299617 : Success 299617 := by
  apply wide_end 299617 428917 3072 table299617 46
  · iterate 46 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW18 : List ℕ := [299617]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW18 : ∀ k ∈ extraW18, Success k := by
  unfold extraW18
  exact
    extend witness299617 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table277153 : List ℕ := eval% points 277153 429819 3072 46 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness277153 : Success 277153 := by
  apply wide_end 277153 429819 3072 table277153 46
  · iterate 46 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW19 : List ℕ := [277153]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW19 : ∀ k ∈ extraW19, Success k := by
  unfold extraW19
  exact
    extend witness277153 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table382691 : List ℕ := eval% points 382691 431722 3072 46 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness382691 : Success 382691 := by
  apply wide_end 382691 431722 3072 table382691 46
  · iterate 46 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW20 : List ℕ := [382691]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW20 : ∀ k ∈ extraW20, Success k := by
  unfold extraW20
  exact
    extend witness382691 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table201193 : List ℕ := eval% points 201193 457615 3072 49 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness201193 : Success 201193 := by
  apply wide_end 201193 457615 3072 table201193 49
  · iterate 49 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW21 : List ℕ := [201193]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW21 : ∀ k ∈ extraW21, Success k := by
  unfold extraW21
  exact
    extend witness201193 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table401617 : List ℕ := eval% points 401617 470149 3072 51 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness401617 : Success 401617 := by
  apply wide_end 401617 470149 3072 table401617 51
  · iterate 51 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW22 : List ℕ := [401617]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW22 : ∀ k ∈ extraW22, Success k := by
  unfold extraW22
  exact
    extend witness401617 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table465869 : List ℕ := eval% points 465869 497596 3072 53 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness465869 : Success 465869 := by
  apply wide_end 465869 497596 3072 table465869 53
  · iterate 53 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW23 : List ℕ := [465869]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW23 : ∀ k ∈ extraW23, Success k := by
  unfold extraW23
  exact
    extend witness465869 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table144643 : List ℕ := eval% points 144643 498079 3072 54 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness144643 : Success 144643 := by
  apply wide_end 144643 498079 3072 table144643 54
  · iterate 54 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW24 : List ℕ := [144643]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW24 : ∀ k ∈ extraW24, Success k := by
  unfold extraW24
  exact
    extend witness144643 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table43541 : List ℕ := eval% points 43541 507098 3072 55 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness43541 : Success 43541 := by
  apply wide_end 43541 507098 3072 table43541 55
  · iterate 55 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW25 : List ℕ := [43541]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW25 : ∀ k ∈ extraW25, Success k := by
  unfold extraW25
  exact
    extend witness43541 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table401143 : List ℕ := eval% points 401143 532927 3072 57 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness401143 : Success 401143 := by
  apply wide_end 401143 532927 3072 table401143 57
  · iterate 57 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW26 : List ℕ := [401143]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW26 : ∀ k ∈ extraW26, Success k := by
  unfold extraW26
  exact
    extend witness401143 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table458743 : List ℕ := eval% points 458743 547791 3072 59 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness458743 : Success 458743 := by
  apply wide_end 458743 547791 3072 table458743 59
  · iterate 59 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW27 : List ℕ := [458743]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW27 : ∀ k ∈ extraW27, Success k := by
  unfold extraW27
  exact
    extend witness458743 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table98939 : List ℕ := eval% points 98939 575144 3072 62 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness98939 : Success 98939 := by
  apply wide_end 98939 575144 3072 table98939 62
  · iterate 62 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW28 : List ℕ := [98939]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW28 : ∀ k ∈ extraW28, Success k := by
  unfold extraW28
  exact
    extend witness98939 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table89707 : List ℕ := eval% points 89707 578313 3072 62 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness89707 : Success 89707 := by
  apply wide_end 89707 578313 3072 table89707 62
  · iterate 62 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW29 : List ℕ := [89707]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW29 : ∀ k ∈ extraW29, Success k := by
  unfold extraW29
  exact
    extend witness89707 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table357491 : List ℕ := eval% points 357491 609338 3072 66 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness357491 : Success 357491 := by
  apply wide_end 357491 609338 3072 table357491 66
  · iterate 66 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW30 : List ℕ := [357491]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW30 : ∀ k ∈ extraW30, Success k := by
  unfold extraW30
  exact
    extend witness357491 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table222997 : List ℕ := eval% points 222997 613153 2048 99 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness222997 : Success 222997 := by
  apply wide_end 222997 613153 2048 table222997 99
  · iterate 99 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW31 : List ℕ := [222997]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW31 : ∀ k ∈ extraW31, Success k := by
  unfold extraW31
  exact
    extend witness222997 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table103259 : List ℕ := eval% points 103259 615076 2048 100 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness103259 : Success 103259 := by
  apply wide_end 103259 615076 2048 table103259 100
  · iterate 100 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW32 : List ℕ := [103259]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW32 : ∀ k ∈ extraW32, Success k := by
  unfold extraW32
  exact
    extend witness103259 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table279703 : List ℕ := eval% points 279703 616235 2048 100 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness279703 : Success 279703 := by
  apply wide_end 279703 616235 2048 table279703 100
  · iterate 100 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW33 : List ℕ := [279703]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW33 : ∀ k ∈ extraW33, Success k := by
  unfold extraW33
  exact
    extend witness279703 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table126667 : List ℕ := eval% points 126667 626497 2048 101 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness126667 : Success 126667 := by
  apply wide_end 126667 626497 2048 table126667 101
  · iterate 101 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW34 : List ℕ := [126667]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW34 : ∀ k ∈ extraW34, Success k := by
  unfold extraW34
  exact
    extend witness126667 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table109897 : List ℕ := eval% points 109897 630221 2048 102 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness109897 : Success 109897 := by
  apply wide_end 109897 630221 2048 table109897 102
  · iterate 102 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW35 : List ℕ := [109897]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW35 : ∀ k ∈ extraW35, Success k := by
  unfold extraW35
  exact
    extend witness109897 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table215503 : List ℕ := eval% points 215503 649891 2048 105 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness215503 : Success 215503 := by
  apply wide_end 215503 649891 2048 table215503 105
  · iterate 105 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW36 : List ℕ := [215503]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW36 : ∀ k ∈ extraW36, Success k := by
  unfold extraW36
  exact
    extend witness215503 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table261221 : List ℕ := eval% points 261221 689422 2048 112 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness261221 : Success 261221 := by
  apply wide_end 261221 689422 2048 table261221 112
  · iterate 112 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW37 : List ℕ := [261221]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW37 : ∀ k ∈ extraW37, Success k := by
  unfold extraW37
  exact
    extend witness261221 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table204223 : List ℕ := eval% points 204223 696891 2048 113 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness204223 : Success 204223 := by
  apply wide_end 204223 696891 2048 table204223 113
  · iterate 113 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW38 : List ℕ := [204223]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW38 : ∀ k ∈ extraW38, Success k := by
  unfold extraW38
  exact
    extend witness204223 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table220033 : List ℕ := eval% points 220033 719731 2048 117 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness220033 : Success 220033 := by
  apply wide_end 220033 719731 2048 table220033 117
  · iterate 117 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW39 : List ℕ := [220033]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW39 : ∀ k ∈ extraW39, Success k := by
  unfold extraW39
  exact
    extend witness220033 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table212893 : List ℕ := eval% points 212893 730387 2048 118 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness212893 : Success 212893 := by
  apply wide_end 212893 730387 2048 table212893 118
  · iterate 118 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW40 : List ℕ := [212893]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW40 : ∀ k ∈ extraW40, Success k := by
  unfold extraW40
  exact
    extend witness212893 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table246299 : List ℕ := eval% points 246299 752600 2048 122 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness246299 : Success 246299 := by
  apply wide_end 246299 752600 2048 table246299 122
  · iterate 122 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW41 : List ℕ := [246299]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW41 : ∀ k ∈ extraW41, Success k := by
  unfold extraW41
  exact
    extend witness246299 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table460139 : List ℕ := eval% points 460139 779536 2048 126 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness460139 : Success 460139 := by
  apply wide_end 460139 779536 2048 table460139 126
  · iterate 126 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW42 : List ℕ := [460139]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW42 : ∀ k ∈ extraW42, Success k := by
  unfold extraW42
  exact
    extend witness460139 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table659 : List ℕ := eval% points 659 800516 2048 130 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness659 : Success 659 := by
  apply wide_end 659 800516 2048 table659 130
  · iterate 130 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW43 : List ℕ := [659]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW43 : ∀ k ∈ extraW43, Success k := by
  unfold extraW43
  exact
    extend witness659 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table93997 : List ℕ := eval% points 93997 864401 2048 140 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness93997 : Success 93997 := by
  apply wide_end 93997 864401 2048 table93997 140
  · iterate 140 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW44 : List ℕ := [93997]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW44 : ∀ k ∈ extraW44, Success k := by
  unfold extraW44
  exact
    extend witness93997 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table170591 : List ℕ := eval% points 170591 866870 2048 141 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness170591 : Success 170591 := by
  apply wide_end 170591 866870 2048 table170591 141
  · iterate 141 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW45 : List ℕ := [170591]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW45 : ∀ k ∈ extraW45, Success k := by
  unfold extraW45
  exact
    extend witness170591 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table309817 : List ℕ := eval% points 309817 901173 2048 146 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness309817 : Success 309817 := by
  apply wide_end 309817 901173 2048 table309817 146
  · iterate 146 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW46 : List ℕ := [309817]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW46 : ∀ k ∈ extraW46, Success k := by
  unfold extraW46
  exact
    extend witness309817 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table162941 : List ℕ := eval% points 162941 993718 2048 161 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness162941 : Success 162941 := by
  apply wide_end 162941 993718 2048 table162941 161
  · iterate 161 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW47 : List ℕ := [162941]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW47 : ∀ k ∈ extraW47, Success k := by
  unfold extraW47
  exact
    extend witness162941 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table150847 : List ℕ := eval% points 150847 1076441 2048 175 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness150847 : Success 150847 := by
  apply wide_end 150847 1076441 2048 table150847 175
  · iterate 175 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW48 : List ℕ := [150847]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW48 : ∀ k ∈ extraW48, Success k := by
  unfold extraW48
  exact
    extend witness150847 <|
    (by simp)

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table412717 : List ℕ := eval% points 412717 1084409 2048 176 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness412717 : Success 412717 := by
  apply wide_end 412717 1084409 2048 table412717 176
  · iterate 176 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW49 : List ℕ := [412717]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW49 : ∀ k ∈ extraW49, Success k := by
  unfold extraW49
  exact
    extend witness412717 <|
    (by simp)

end RieselBatch

namespace RieselBatch
open OMA.R_wp_is_509_203_the_lowest_riesel_number_R1

theorem append_ok {a b : List ℕ} (ha : ∀ k ∈ a, Success k) (hb : ∀ k ∈ b, Success k) :
    ∀ k ∈ a ++ b, Success k := by
  intro k hk
  exact (List.mem_append.mp hk).elim (ha k) (hb k)

def verified : List ℕ := (((((extraD ++ (extraE ++ extraF)) ++ (extraG ++ (extraH ++ extraI))) ++ ((extraJ ++ (extraK ++ extraL)) ++ ((extraLast ++ extraM) ++ (extraN ++ extraO)))) ++ (((extraP ++ (extraQ ++ extraR)) ++ ((extraS ++ extraT) ++ (extraU ++ extraW15))) ++ ((extraW16 ++ (extraW17 ++ extraW18)) ++ ((extraW19 ++ extraW20) ++ (extraW21 ++ extraW22))))) ++ ((((extraW23 ++ (extraW24 ++ extraW25)) ++ ((extraW26 ++ extraW27) ++ (extraW28 ++ extraW29))) ++ ((extraW30 ++ (extraW31 ++ extraW32)) ++ ((extraW33 ++ extraW34) ++ (extraW35 ++ extraW36)))) ++ (((extraW37 ++ (extraW38 ++ extraW39)) ++ ((extraW40 ++ extraW41) ++ (extraW42 ++ extraW43))) ++ ((extraW44 ++ (extraW45 ++ extraW46)) ++ ((extraW47 ++ extraW48) ++ (extraW49 ++ ([267763] : List ℕ)))))))

theorem verified_ok : ∀ k ∈ verified, Success k :=
  (append_ok (append_ok (append_ok (append_ok (append_ok doneD (append_ok doneE doneF)) (append_ok doneG (append_ok doneH doneI))) (append_ok (append_ok doneJ (append_ok doneK doneL)) (append_ok (append_ok doneLast doneM) (append_ok doneN doneO)))) (append_ok (append_ok (append_ok doneP (append_ok doneQ doneR)) (append_ok (append_ok doneS doneT) (append_ok doneU doneW15))) (append_ok (append_ok doneW16 (append_ok doneW17 doneW18)) (append_ok (append_ok doneW19 doneW20) (append_ok doneW21 doneW22))))) (append_ok (append_ok (append_ok (append_ok doneW23 (append_ok doneW24 doneW25)) (append_ok (append_ok doneW26 doneW27) (append_ok doneW28 doneW29))) (append_ok (append_ok doneW30 (append_ok doneW31 doneW32)) (append_ok (append_ok doneW33 doneW34) (append_ok doneW35 doneW36)))) (append_ok (append_ok (append_ok doneW37 (append_ok doneW38 doneW39)) (append_ok (append_ok doneW40 doneW41) (append_ok doneW42 doneW43))) (append_ok (append_ok doneW44 (append_ok doneW45 doneW46)) (append_ok (append_ok doneW47 doneW48) (append_ok doneW49 (extend witness267763 (by simp))))))))

def todo : List ℕ := [2293, 9221, 26773, 40597, 65531, 71009, 93839, 97139, 107347, 110413, 113983, 114487, 123547, 141941, 146561, 149797, 152713, 191249, 192089, 192971, 196597, 206039, 234847, 252191, 273809, 275293, 304207, 325627, 342673, 345067, 350107, 353159, 357659, 398023, 402539, 415267, 417643, 428639, 450457, 467917, 469949, 485767, 500621, 502541, 502573, 504613]

theorem todo_count : todo.length = 46 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem classified :
    residual.all (fun k => decide (k ∈ verified) || decide (k ∈ todo)) = true ∧
    todo.all (fun k => decide (k ∈ residual)) = true := by
  decide +kernel

theorem todo_iff : H1 ↔ ∀ k ∈ todo, Success k := by
  rw [residual_iff]
  have hp := classified
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
  exact ⟨fun h k hk => h _ (hp.2 _ hk),
    fun h k hk => (hp.1 _ hk).elim (verified_ok _) (h _)⟩

end RieselBatch

namespace RieselBatch
open OMA.R_wp_is_509_203_the_lowest_riesel_number_R1

/- Proposed exponents for the remaining zero tests.
   See https://www.prothsearch.com/rieselprob.html and https://t5k.org/primes/search.php -/
def rows : List (ℕ × ℕ) :=
  [(2293, 12918431), (9221, 11392194), (26773, 2465343), (40597, 6808509), (65531, 3629342), (71009, 1185112), (93839, 15337656), (97139, 18397548), (107347, 23427517), (110413, 1591999), (113983, 3201175), (114487, 2198389), (123547, 3804809), (141941, 4299438), (146561, 11280802), (149797, 1414137), (152713, 1154707), (191249, 3417696), (192089, 1395688), (192971, 14773498), (196597, 2178109), (206039, 13104952), (234847, 1535589), (252191, 5497878), (273809, 8932416), (275293, 2335007), (304207, 6643565), (325627, 1472117), (342673, 2639439), (345067, 1876573), (350107, 1144101), (353159, 4331116), (357659, 1779748), (398023, 6418059), (402539, 7173024), (415267, 3771929), (417643, 1800787), (428639, 3506452), (450457, 2307905), (467917, 1993429), (469949, 1649228), (485767, 3609357), (500621, 1138518), (502541, 1199930), (502573, 7181987), (504613, 1136459)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem rows_ok : rows.all eligible = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem todo_rows : rows.map Prod.fst = todo := by decide +kernel

theorem finish (h : zeroes rows = 0) : H1 := by
  apply todo_iff.mpr
  rw [← todo_rows]
  exact zeroes_ok rows_ok h

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem todo_nodup : todo.Nodup := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem todo_eligible :
    todo.all (fun k => decide (k%2 = 1 ∧ k < 509203 ∧ k ∉ exceptions)) = true := by
  decide +kernel

theorem outside (k : ℕ) (ho : Odd k) (hb : k < 509203)
    (he : k ∉ exceptions) (ht : k ∉ todo) : Success k := by
  obtain ⟨i, rfl⟩ := ho
  by_cases hg : gaps.testBit i = true
  · have ha : ∀ x ∈ exceptions ++ remaining, x % 2 = 1 := by
      simpa only [List.all_eq_true, beq_iff_eq] using odd_all
    rw [← marks_eq] at hg
    have hm := (List.mem_append.mp (marks_mem _ _ ha hg)).resolve_left he
    have hp := List.all_eq_true.mp partition_ok.1 _ hm
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hp
    rcases hp with hp|hp
    · exact further_ok _ hp
    · have hc := List.all_eq_true.mp classified.1 _ hp
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
      exact verified_ok _ (hc.resolve_right ht)
  · exact combined i (by omega) (by omega) (by simpa using hg)

set_option maxHeartbeats 0 in
theorem initial_range (k : ℕ) (ho : Odd k) (hk : k < 2293) : Success k := by
  have h : (exceptions ++ todo).all (fun a => decide (2293 ≤ a)) = true := by
    decide +kernel
  have hnot : k ∉ exceptions ++ todo := fun he =>
    (Nat.not_le.mpr hk) (of_decide_eq_true (List.all_eq_true.mp h k he))
  exact outside k ho (by omega) (fun he => hnot (List.mem_append.mpr (.inl he)))
    (fun ht => hnot (List.mem_append.mpr (.inr ht)))

end RieselBatch

theorem OMA.solution : OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H1 := by
  apply RieselBatch.finish
