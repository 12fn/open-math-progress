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

def js : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | j+1, a, b =>
    if a == 0 then if b == 1 then 1 else 0
    else if a%2 == 0 then
      let z := js j (a/2) b
      if b%8 == 3 || b%8 == 5 then (3-z)%3 else z
    else
      let z := js j (b%a) a
      if a%4 == 3 && b%4 == 3 then (3-z)%3 else z

def parameterFor (m : ℕ) : ℕ :=
  ([3,4,5,9,11,15,17,21,27,29,35,39,51].find?
    (fun t => js 30 (t-2) m == 1 && js 30 (t+2) m == 2)).getD 3

def sift (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 =>
    let n := 64-j
    let m := (k <<< n)-1
    if Nat.gcd m (limited 8) == 1 && test k n (parameterFor m) then n else sift k j

def smallSearch (k : ℕ) :=
  let n := smallChoice k 10
  if n == 0 then sift k 54 else n

def found : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | j+1, k, r =>
    let a := smallSearch k
    let n := if a == 0 then r%8192 else a
    let rest := found j (k+2) (if a == 0 then r >>> 13 else r)
    if n < 11 then n + (rest <<< 14) else
    let m := (k <<< n)-1
    let s := (ladder m (parameterFor m) k 19).1
    let t := if n < 21 then s else loop m s (n-2-(n/2+9))
    n + ((t + (rest <<< (n+19))) <<< 14)

end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block0 : Covers gaps 0 16384 :=
  (join (join (join (join (join
    (certifiedScan gaps 0 512 (eval% found 512 1 0x35811408a000038011c10a0e2) (by decide +kernel))
    (certifiedScan gaps 512 1024 (eval% found 512 1025 0x9f40c204c0428120001136) (by decide +kernel))) (join
    (certifiedScan gaps 1024 1536 (eval% found 512 2049 0x4103206101d808621a02202100001c20b8c1cc049) (by decide +kernel))
    (certifiedScan gaps 1536 2048 (eval% found 512 3073 0x51044830808c0000300ca80f804202e078c1ac4dc0840778088048) (by decide +kernel)))) (join (join
    (certifiedScan gaps 2048 2560 (eval% found 512 4097 0x8a0b803a821014e0ea069821c4060941ed81180e7111) (by decide +kernel))
    (certifiedScan gaps 2560 3072 (eval% found 512 5121 0x8e02e5c35807502a8f880dc06f03601a40920ab0be01380d2051) (by decide +kernel))) (join
    (certifiedScan gaps 3072 3584 (eval% found 512 6145 0x9c04c02c822c0ae04311781b809e04b0ca01ac0e8046) (by decide +kernel))
    (certifiedScan gaps 3584 4096 (eval% found 512 7169 0x3ac2180980b8014411e0db06b817410805203982c816809e) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 4096 4608 (eval% found 512 8193 0x1f90180bc82100a204d02e019c00008e026071810005303f82100b2052) (by decide +kernel))
    (certifiedScan gaps 4608 5120 (eval% found 512 9217 0x85047816894609d05981680be0652e383484ec000) (by decide +kernel))) (join
    (certifiedScan gaps 5120 5632 (eval% found 512 10241 0x2401f01780450b7975016410f04301280a604200001500000e1) (by decide +kernel))
    (certifiedScan gaps 5632 6144 (eval% found 512 11265 0x78a0a902e012c7e409c03b011c0acfd8034813822007e05580000de10d) (by decide +kernel)))) (join (join
    (certifiedScan gaps 6144 6656 (eval% found 512 12289 0xa509803904ec31404c01f008c1035810a2013004905b02c80d00d3) (by decide +kernel))
    (certifiedScan gaps 6656 7168 (eval% found 512 13313 0x23cbf3016c0e20690598d5c0da09c028811c1602851c4274028e087a7b016c000121) (by decide +kernel))) (join
    (certifiedScan gaps 7168 7680 (eval% found 512 14337 0x8001981d407b02897e5ae006b0690a704580550258108000087021012c1d6000) (by decide +kernel))
    (certifiedScan gaps 7680 8192 (eval% found 512 15361 0x25e8b800900800380110086000022813845e05b02983dc0c804c0370f5c0e017f) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 8192 8704 (eval% found 512 16385 0x5403a01980a605f1528170126064033800014a0a70570a3808e0b1) (by decide +kernel))
    (certifiedScan gaps 8704 9216 (eval% found 512 17409 0x62024185c14c0d508502a02f754802d0a1420206f) (by decide +kernel))) (join
    (certifiedScan gaps 9216 9728 (eval% found 512 18433 0x4f04601401f204210a816c15810f04f01fc0840530290174113bb502d87c008a103) (by decide +kernel))
    (certifiedScan gaps 9728 10240 (eval% found 512 19457 0x6803480c607f06e01f06f023808581880c20845c982dc08a06c09b0dd408e000) (by decide +kernel)))) (join (join
    (certifiedScan gaps 10240 10752 (eval% found 512 20481 0xd880d2591028149c0ae11906e88b0f9e0452c481d80d00e402804980b008e02c814809a3b42f501a01861ca) (by decide +kernel))
    (certifiedScan gaps 10752 11264 (eval% found 512 21505 0x29e1a003807a0ae82d7049011c0e60781bea4083561b42a90390096054) (by decide +kernel))) (join
    (certifiedScan gaps 11264 11776 (eval% found 512 22529 0x19f814c2a211926d83b80ee073021819029404b0240f2800006f0218164086689) (by decide +kernel))
    (certifiedScan gaps 11776 12288 (eval% found 512 23553 0x1d85260ae0370176fa80910238508db213f02802d409a2fe0daaf90000078) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 12288 12800 (eval% found 512 24577 0x9308d89fc12c04a0aa859800000013101840c0000080815800009e04f813811650a) (by decide +kernel))
    (certifiedScan gaps 12800 13312 (eval% found 512 25601 0xa805004901101660cc050812008e05102a037822600013481601b2068) (by decide +kernel))) (join
    (certifiedScan gaps 13312 13824 (eval% found 512 26625 0xa0a059028858012c04802d011408200002801100b005612c01400a200003682f008408a) (by decide +kernel))
    (certifiedScan gaps 13824 14336 (eval% found 512 27649 0x4381600a0073026012c08e05d021035426c3c891701202f41b0) (by decide +kernel)))) (join (join
    (certifiedScan gaps 14336 14848 (eval% found 512 28673 0xaa06201e01061e516a012010a05a) (by decide +kernel))
    (certifiedScan gaps 14848 15360 (eval% found 512 29697 0xea00003802ac6817d52b78bbc25c26807f013015c10f02302a4134147069859009a0001958150236041) (by decide +kernel))) (join
    (certifiedScan gaps 15360 15872 (eval% found 512 30721 0x10c09204a08b02140e40d6022978820e23c03501140fc06f02a83300c0461) (by decide +kernel))
    (certifiedScan gaps 15872 16384 (eval% found 512 31745 0x78023015020c075434017409608005e017c0000b9) (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block65536 : Covers gaps 65536 81920 :=
  (join (join (join (join (join
    (certifiedScan gaps 65536 66048 (eval% found 512 131073 0x67600002181f00860d60ac814058e158000083808e07700001d41ac04200002100f2087) (by decide +kernel))
    (certifiedScan gaps 66048 66560 (eval% found 512 132097 0x901d136305542a804504b81600e400002d812c0b208e030800009e056) (by decide +kernel))) (join
    (certifiedScan gaps 66560 67072 (eval% found 512 133121 0xb4032c629f1b24e01802660e002a01e40a6048027014ca3404802200000ba053) (by decide +kernel))
    (certifiedScan gaps 67072 67584 (eval% found 512 134145 0x17c05802a04081af1a503903dc0fa04403981042a00b108d81cc0da05007f81746780f9024817c13605965f02300b60641f701040f8066) (by decide +kernel)))) (join (join
    (certifiedScan gaps 67584 68096 (eval% found 512 135169 0x9006b04b8394096042036014c5e207d02b814ac76091) (by decide +kernel))
    (certifiedScan gaps 68096 68608 (eval% found 512 136193 0x4304f01280da05102602103400f205e011c0000fb026814010e04e) (by decide +kernel))) (join
    (certifiedScan gaps 68608 69120 (eval% found 512 137217 0xce051230045800004802901d800042303e916415e07204d85b80d20c002181785400640b9dae00aa05f) (by decide +kernel))
    (certifiedScan gaps 69120 69632 (eval% found 512 138241 0x8a2ac02e83340ae05002e82940fe171a7ba0f80ca044068851c0963fa04802c8408193) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 69632 70144 (eval% found 512 139265 0x9014b025014409008504c84140a45da02e036c10a06a05a01d819405606192800b40d5) (by decide +kernel))
    (certifiedScan gaps 70144 70656 (eval% found 512 140289 0x1800e204802e0c4008e1a200002a41d013b0250278180105027052408c2b4) (by decide +kernel))) (join
    (certifiedScan gaps 70656 71168 (eval% found 512 141313 0x2b81c80ba7b7028849008a00005d83900c208f232a93c0ac12a0d0822013e077) (by decide +kernel))
    (certifiedScan gaps 71168 71680 (eval% found 512 142337 0xd805985504f40880ec00001d00d006302f82080c404402102802700a8023816400042f4fd01040ee0b3) (by decide +kernel)))) (join (join
    (certifiedScan gaps 71680 72192 (eval% found 512 143361 0x40816009e075032068c10015506783d408c06a24481a00be06602d02200c60aa02481343d2408048856009e05f7fd810816806f) (by decide +kernel))
    (certifiedScan gaps 72192 72704 (eval% found 512 144385 0x14809a080039012c9ae04b02e2c080840ac033031817a264029820465e00002181a4130000073851021266a) (by decide +kernel))) (join
    (certifiedScan gaps 72704 73216 (eval% found 512 145409 0x5103307200b20aa02881981841d358704d44c40a805281ac0cc300) (by decide +kernel))
    (certifiedScan gaps 73216 73728 (eval% found 512 146433 0x92062022859c08404a10a82b411805410a81500a23338a401285780d7021800008a053) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 73728 74240 (eval% found 512 147457 0x10808e1b109202ac14e0d100001201464121ec81a011608703201181820be) (by decide +kernel))
    (certifiedScan gaps 74240 74752 (eval% found 512 148481 0xae03800001e008502e838d4cc04a04781340a818b09f288809214c3fe858000006706404fc1a017d05a0160154129) (by decide +kernel))) (join
    (certifiedScan gaps 74752 75264 (eval% found 512 149505 0x5f02301f00bc79210a01a800008b096813813e04b03d00004fe0fe04e022c086047) (by decide +kernel))
    (certifiedScan gaps 75264 75776 (eval% found 512 150529 0x14c0550cf02340c6de403f82b408e05806f01f410a04308401380880800f100015ba2f70278338216045) (by decide +kernel)))) (join (join
    (certifiedScan gaps 75776 76288 (eval% found 512 151553 0xe607804187000d81a30a802c00aa04506e81340880bb02c86a008609003801480ac07f04db17809005d02981882620b7) (by decide +kernel))
    (certifiedScan gaps 76288 76800 (eval% found 512 152577 0x8805c02387203d01ab0a1815c2b818f05504d01180652ec01d426e0560300c981aa00000001141900a9) (by decide +kernel))) (join
    (certifiedScan gaps 76800 77312 (eval% found 512 153601 0x9606312c892408c048020bc6832405703983840e6042038022021c06738a822c082099) (by decide +kernel))
    (certifiedScan gaps 77312 77824 (eval% found 512 154625 0x33834c17406e05e037009a0d7099812010a0460b0823008a04302205fcc5a046) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 77824 78336 (eval% found 512 155649 0x12a06602103f00ce2556bf52352a6044049820c1360640000824170081034021017e0a3) (by decide +kernel))
    (certifiedScan gaps 78336 78848 (eval% found 512 156673 0x9129401e81460991d40db409435d0670c5306209a03001ec0a2066033013814a38406983fc1d49a9) (by decide +kernel))) (join
    (certifiedScan gaps 78848 79360 (eval% found 512 157697 0x4109601e811015e1ba83800d604f02502c00ac62b03d030409600003782fc2b80530258168106161) (by decide +kernel))
    (certifiedScan gaps 79360 79872 (eval% found 512 158721 0xba06e07901c009a070072860c0a00e700003740860630f8848436018a02282901ba05103201bc0c6816177a2000ba041) (by decide +kernel)))) (join (join
    (certifiedScan gaps 79872 80384 (eval% found 512 159745 0x68a05102601c06ec07602d83340ec0fa03d87cc0a0cb504780000f6089) (by decide +kernel))
    (certifiedScan gaps 80384 80896 (eval% found 512 160769 0x69c00004f02f92600aa06f037111413a0e2a9d81280880660e581a416809b034816809607c0e401f111c06d) (by decide +kernel))) (join
    (certifiedScan gaps 80896 81408 (eval% found 512 161793 0x58055011c0fcb360498818098047022838c0c40410890e840a81d806c89bd20c04606b0390218041) (by decide +kernel))
    (certifiedScan gaps 81408 81920 (eval% found 512 162817 0x11c0e76d908d81a00fc04c037a1546a81130e8867c0ae07e03b01700000006720224394057) (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block131072 : Covers gaps 131072 147456 :=
  (join (join (join (join (join
    (certifiedScan gaps 131072 131584 (eval% found 512 262145 0x1e20680a1842819a07103981a40820a632081600ee047037baa01b024e060014000004f0590a281bc059) (by decide +kernel))
    (certifiedScan gaps 131584 132096 (eval% found 512 263169 0x11802101f40f004404903a40c605902b012c2d604a069810c00005a02386040aa10f02286a80de04a) (by decide +kernel))) (join
    (certifiedScan gaps 132096 132608 (eval% found 512 264193 0x4b06c018c18804927d82641640a102581100d604302182440f4f8f02713140f807b000012817807a) (by decide +kernel))
    (certifiedScan gaps 132608 133120 (eval% found 512 265217 0x3c112906c009e0cf141010c0941432df84c411839503b01e808c14e) (by decide +kernel)))) (join (join
    (certifiedScan gaps 133120 133632 (eval% found 512 266241 0x3c883781aa0461c681781b20ca02a011439e08e03001a4098067117014c09007d03280000c2155023120813a099) (by decide +kernel))
    (certifiedScan gaps 133632 134144 (eval% found 512 267265 0xf408f050039c1400790278cb409a05602402de252078035800008804403186b810604202e03302265a1) (by decide +kernel))) (join
    (certifiedScan gaps 134144 134656 (eval% found 512 268289 0x119043810809206f037010808c07102d01e0132154051021c2da05e05e818009806f) (by decide +kernel))
    (certifiedScan gaps 134656 135168 (eval% found 512 269313 0x168530091c0fc13f02b83ac08e08d04f19ac18c07702b010421e054042819019c1bd03881400fa05f) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 135168 135680 (eval% found 512 270337 0x12c27c0c01980ebc11204b02381f81ac051052021c0a004a04e067ccac1ac0358b881b209e) (by decide +kernel))
    (certifiedScan gaps 135680 136192 (eval% found 512 271361 0x11817044202b01680c6234e6f81e00a406d03201240b005204601980be0b11cf035418c0ba0f98778462133) (by decide +kernel))) (join
    (certifiedScan gaps 136192 136704 (eval% found 512 272385 0xd7036829010c0d7057029009210607d02500e00bd072820c234191) (by decide +kernel))
    (certifiedScan gaps 136704 137216 (eval% found 512 273409 0x420ae085409a06703d0ca808e06b03384e829c043000036c0b005203a816811c07403584480bc054) (by decide +kernel)))) (join (join
    (certifiedScan gaps 137216 137728 (eval% found 512 274433 0x482f2817800005202b827c4ec1c1023810826a12d03402cdf0006a03102b4118172) (by decide +kernel))
    (certifiedScan gaps 137728 138240 (eval% found 512 275457 0x2ec0b808202b814c55c04202182380a00ab040013c3640b802481380e633e03e53a85de044) (by decide +kernel))) (join
    (certifiedScan gaps 138240 138752 (eval% found 512 276481 0x11062090b0ae015c2de109025015414e054000010416807802382540a60802a30140118148) (by decide +kernel))
    (certifiedScan gaps 138752 139264 (eval% found 512 277505 0xb00a5028059028c1be03803780da0b2065862408600002681785f005e04003d823e04502c04100a604d023301c1082ea) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 139264 139776 (eval% found 512 278529 0xe60e508601101d004705781bc090ff005b011c14c0e8030812809400008201ec096049) (by decide +kernel))
    (certifiedScan gaps 139776 140288 (eval% found 512 279553 0x1b425a0aa03c817408e09503203e812805110c1bd8000052) (by decide +kernel))) (join
    (certifiedScan gaps 140288 140800 (eval% found 512 280577 0x1f21b7828823012971d037011e064035834409a0440000f2808c04407001c809210c03c828c1920552aba090138088) (by decide +kernel))
    (certifiedScan gaps 140800 141312 (eval% found 512 281601 0x1c40900540298128000071040093873a04c02381440b8067080015038014f066043026004100077401ac06f) (by decide +kernel)))) (join (join
    (certifiedScan gaps 141312 141824 (eval% found 512 282625 0x5681600ee04308380001240d202b82b80a208102c81a0088042038811c1220df05605e80840ca) (by decide +kernel))
    (certifiedScan gaps 141824 142336 (eval% found 512 283649 0x1801fe0bb05a01201640ff04482ac4241490252d540a91a703782640e608f) (by decide +kernel))) (join
    (certifiedScan gaps 142336 142848 (eval% found 512 284673 0x1fe051839408613a029b9582ee13e02a015800008502183c810c08b025818c1e2055) (by decide +kernel))
    (certifiedScan gaps 142848 143360 (eval% found 512 285697 0x1ba07001380fe0a802481ac6ee05826a01f01860c115a81540be04ede5820830c054) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 143360 143872 (eval% found 512 286721 0x4406c06401380b8021018416a13e02481a009009a1bc09101ae08402a01341200721b4019c0d204e) (by decide +kernel))
    (certifiedScan gaps 143872 144384 (eval% found 512 287745 0x1101e41370b10148088073256814408a0de04f88903f6060) (by decide +kernel))) (join
    (certifiedScan gaps 144384 144896 (eval% found 512 288769 0x1280ac05602f83480be115000018c224188078812c0e2103021024c77008509302200bc0790ec02c40000ee00001043b6043) (by decide +kernel))
    (certifiedScan gaps 144896 145408 (eval% found 512 289793 0x63132000015005403c831074a11a055285c09023a042e9002c207209881480b804b06701381f404f) (by decide +kernel)))) (join (join
    (certifiedScan gaps 145408 145920 (eval% found 512 290817 0x8c1dd0270b3439805b1bd81181c204503683a00000a303d01e008e0bd02a812408c49603301280bc060) (by decide +kernel))
    (certifiedScan gaps 145920 146432 (eval% found 512 291841 0x15d00521d301740a00e9071810c08404a02e812c11c05c153813808a0804630be80a8042) (by decide +kernel))) (join
    (certifiedScan gaps 146432 146944 (eval% found 512 292865 0x4a04ea0840d60e018f80000d426603a04102e408e0210144082055021818412c26b038011448e64e0510182fc4056) (by decide +kernel))
    (certifiedScan gaps 146944 147456 (eval% found 512 293889 0x44205d06e816c10205903d81111ca06404b81040f00aa05702300a0046) (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block196608 : Covers gaps 196608 212992 :=
  (join (join (join (join (join
    (certifiedScan gaps 196608 197120 (eval% found 512 393217 0x49604e03e020013804602d84b00d805d021840433604e064013c0d40521040a780e22003d381b00c005c) (by decide +kernel))
    (certifiedScan gaps 197120 197632 (eval% found 512 394241 0x1b40b03d603a82fc088053065020c36040604e82e41280e603c1d28c5e24205a82000883c30a403f810608602d83e8090137) (by decide +kernel))) (join
    (certifiedScan gaps 197632 198144 (eval% found 512 395265 0x1a803e01100900e30ab82980a609902a0a7c0f80dc02981100ce07607111d81aa047) (by decide +kernel))
    (certifiedScan gaps 198144 198656 (eval% found 512 396289 0x54407282080aa000176027c09a05f23608e8128042032091808c06002b02b40ab09402501340fe2f8) (by decide +kernel)))) (join (join
    (certifiedScan gaps 198656 199168 (eval% found 512 397313 0x430288234130047048841009c0000c5850819805e0a0825808a0db021811409a000023013808e071) (by decide +kernel))
    (certifiedScan gaps 199168 199680 (eval% found 512 398337 0x17c000637057011c71c35d03601d0af215802706a179e04502100000fe26c) (by decide +kernel))) (join
    (certifiedScan gaps 199680 200192 (eval% found 512 399361 0x3ea837400040c037854814a0540260164168fae097058808a04776086644c822f) (by decide +kernel))
    (certifiedScan gaps 200192 200704 (eval% found 512 400385 0x2602b008a090049010845a00003d016818004d04a83544900590cf021414a05702f01ec15006f) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 200704 201216 (eval% found 512 401409 0xb3013809805b05b1b3c17c09d282064415608102402bc6b2081000144819028d000012416404c05483c010c00006d026c09e06a) (by decide +kernel))
    (certifiedScan gaps 201216 201728 (eval% found 512 402433 0x13c0f608e074012416204705b828810c045055815d0a00a104401e80a804802082b409e0860218d0808c0c9000016c0a4070) (by decide +kernel))) (join
    (certifiedScan gaps 201728 202240 (eval% found 512 403457 0xda07803980000e405d02381982b404d05402502f607c03982e00fc073040021c1281dd033053413404a00003b4be40c8) (by decide +kernel))
    (certifiedScan gaps 202240 202752 (eval% found 512 404481 0xd02918b8c0c826803a02602e605c02482340900910ab85780d857105101dc14213705b072c000051) (by decide +kernel)))) (join (join
    (certifiedScan gaps 202752 203264 (eval% found 512 405505 0x14c16a00004d059027006903d80000aa04303081d81fc0530210ec40c407503201480b6054) (by decide +kernel))
    (certifiedScan gaps 203264 203776 (eval% found 512 406529 0x1300b408f03882e00a806f02b01c439e19504b835c08807002c81a810206302c11ac1a204e) (by decide +kernel))) (join
    (certifiedScan gaps 203776 204288 (eval% found 512 407553 0x10442450d02d29440b200018a0a2c4d41cc042164408209b0400de00ee0e60230d700ac0c508b81080a2048) (by decide +kernel))
    (certifiedScan gaps 204288 204800 (eval% found 512 408577 0x9e06606b01e00880b5052036c0e40d6160814817a087051045826005607203542b21d7) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 204800 205312 (eval% found 512 409601 0xd32300279e301e205a085017008404507c013c09a07903c047808a000039020011c067) (by decide +kernel))
    (certifiedScan gaps 205312 205824 (eval% found 512 410625 0xaa42604c010809e04c22783880c008702b04500ee09c091828012204c08802700e007400001a8084cfa02e83a412c088) (by decide +kernel))) (join
    (certifiedScan gaps 205824 206336 (eval% found 512 411649 0x4083e00b426f04601a8092085061011c934097076033c1cc10904801600b6449) (by decide +kernel))
    (certifiedScan gaps 206336 206848 (eval% found 512 412673 0x1680d00ab04b012809e04b0398bac59e0569ca83346f471a02181540ac0410900b2c0941bf05e01a81f6000) (by decide +kernel)))) (join (join
    (certifiedScan gaps 206848 207360 (eval% found 512 413697 0x10b0262180b5204754a9a0c08223902100000b808704c02441d00ba054922c09017805e83f03ac0ce) (by decide +kernel))
    (certifiedScan gaps 207360 207872 (eval% found 512 414721 0x1681045ac07a008c19b000013c0b0280062813036c09002800001f007403307c81820a802781182a61c45f501440b4041) (by decide +kernel))) (join
    (certifiedScan gaps 207872 208384 (eval% found 512 415745 0xd00680b901283d400003f576c1ae060032817c0b02a502981b00c60fe02b83f00b404d) (by decide +kernel))
    (certifiedScan gaps 208384 208896 (eval% found 512 416769 0x11032007200002900e804802d1164d6205503301e01e405602b9f240ec08b06081cc0d406c) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 208896 209408 (eval% found 512 417793 0x8406402f010c0d40d503d813408a25a0219f1c000150) (by decide +kernel))
    (certifiedScan gaps 209408 209920 (eval% found 512 418817 0x5d81641ce00004b02340e00410c781f811c056038832c08a06007786801b405c0460738088044) (by decide +kernel))) (join
    (certifiedScan gaps 209920 210432 (eval% found 512 419841 0x91e02401ac0dc046051034822a17302981e418e72502981f00a00490243dcc292176030078c09e00006901b400005d02b961c14c14403c01400d2098) (by decide +kernel))
    (certifiedScan gaps 210432 210944 (eval% found 512 420865 0xa204fa70c0bc2ee176885c08e04902b017423c2a403d814015212408083c41e028d09c021c24c88406603a808a7d2) (by decide +kernel)))) (join (join
    (certifiedScan gaps 210944 211456 (eval% found 512 421889 0x12408404f05e819c0ac04139e814008c08028d03202b418b04c023c08458b) (by decide +kernel))
    (certifiedScan gaps 211456 211968 (eval% found 512 422913 0x11005b02201104f005b02685f00a408b02c800047005841d016016e12602181c008804f2b981e00da09d) (by decide +kernel))) (join
    (certifiedScan gaps 211968 212480 (eval% found 512 423937 0x59113017c17e40903a8b2000011004980012c80ba02d820c2d006406e81385ca05f04f02400e2051) (by decide +kernel))
    (certifiedScan gaps 212480 212992 (eval% found 512 424961 0x15215c037408806a02e85ec0d404b09b06000c210f8c2010817e288) (by decide +kernel)))))))
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block16384 : Covers gaps 16384 32768 :=
  (join (join (join (join (join
    (certifiedScan gaps 16384 16896 (eval% found 512 32769 0x22c008400002a010c0fa13403e81680a20b503d01400c63fc) (by decide +kernel))
    (certifiedScan gaps 16896 17408 (eval% found 512 33793 0x1040980590700000092072022157c0840d1076821c23008e707837011e19d04b020c1e40df) (by decide +kernel))) (join
    (certifiedScan gaps 17408 17920 (eval% found 512 34817 0x2a40bbc7c5e404cc09848503601dc1f804612d811449e08e02e832c124054) (by decide +kernel))
    (certifiedScan gaps 17920 18432 (eval% found 512 35841 0x13009605400005740fc0ff02881e422e22c02f01501da0c002081100f80520ea818009c0ac0e585e81b0057) (by decide +kernel)))) (join (join
    (certifiedScan gaps 18432 18944 (eval% found 512 36865 0xf81050000021406805d81400a404602d020c18e0510600ba00a638a2d405280e008605a81401b604a) (by decide +kernel))
    (certifiedScan gaps 18944 19456 (eval% found 512 37889 0x3ea04705e87d5d9809600001c808860a0298bdc08807a0cf17700a6075) (by decide +kernel))) (join
    (certifiedScan gaps 19456 19968 (eval% found 512 38913 0x41845008a17802301400be0b7027816c09008b08382e40be0000b00ba80d205a0af81380c6c65) (by decide +kernel))
    (certifiedScan gaps 19968 20480 (eval% found 512 39937 0x9281700b406f000016808805308f84e03182af042011c6d0047) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 20480 20992 (eval% found 512 40961 0x17402b824460804e794011c11e08c04f8ad02b40900610a3408a09a05c011809e04a) (by decide +kernel))
    (certifiedScan gaps 20992 21504 (eval% found 512 41985 0x22010c3840cf000049c10007a0e901401f8057025101c2361b2) (by decide +kernel))) (join
    (certifiedScan gaps 21504 22016 (eval% found 512 43009 0x13c10e0f60230c202fe0b500000000e608e022015017608e) (by decide +kernel))
    (certifiedScan gaps 22016 22528 (eval% found 512 44033 0x3180ac09e03c014c0b400002981680b832b02f16400b00470ac02d8000282) (by decide +kernel)))) (join (join
    (certifiedScan gaps 22528 23040 (eval% found 512 45057 0x2947320a805982a01b004a02b82c86a587e026010c0c004602a053009606502e82c03800810e7825822e7ec) (by decide +kernel))
    (certifiedScan gaps 23040 23552 (eval% found 512 46081 0x2685b70220260dfc04800002340c60001a708a80f2c45000029456600005402002ae042) (by decide +kernel))) (join
    (certifiedScan gaps 23552 24064 (eval% found 512 47105 0x5503e011c1aa09603502ce49c084686832408607605f825815e077) (by decide +kernel))
    (certifiedScan gaps 24064 24576 (eval% found 512 48129 0x1180b205207282284aa06508103ac0b838d040000070811904603d410c052) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 24576 25088 (eval% found 512 49153 0x114056090097811e04f02b016809c0cf02581fc0e0041045015c2780a7) (by decide +kernel))
    (certifiedScan gaps 25088 25600 (eval% found 512 50177 0x8e063074812009633005a01140a400002602100000ab0dd01380c20f3048038c0a0741029017400004c) (by decide +kernel))) (join
    (certifiedScan gaps 25600 26112 (eval% found 512 51201 0x89037102027c07604f822011c0983e2810408c051) (by decide +kernel))
    (certifiedScan gaps 26112 26624 (eval% found 512 52225 0x431b5014404c02d0b3c00008a074838027647c02101300ba0eb03e04f40e82bf) (by decide +kernel)))) (join (join
    (certifiedScan gaps 26624 27136 (eval% found 512 53249 0x79c82bc0ba51c07401200952827648200112379070011412406e) (by decide +kernel))
    (certifiedScan gaps 27136 27648 (eval% found 512 54273 0x61e044027013409008102902385180cb02181180cc04405403040d00f602801900aa053) (by decide +kernel))) (join
    (certifiedScan gaps 27648 28160 (eval% found 512 55297 0x1ef01ac09602605240dc07602281b828e04e1108dc417008b02401dc0ac067) (by decide +kernel))
    (certifiedScan gaps 28160 28672 (eval% found 512 56321 0x4302d00000a8057025014c1ba10202906400ce04b02401180d004902081382a005705702f05ac06404383a42ee1f3) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 28672 29184 (eval% found 512 57345 0x19961db0d402000aca20029017445612c05f0e9009e11218582280960890c285100c0041042019038e000) (by decide +kernel))
    (certifiedScan gaps 29184 29696 (eval% found 512 58369 0x9406903382942546303af811042e33c03c000008ed0a023016808407802e81285ec049) (by decide +kernel))) (join
    (certifiedScan gaps 29696 30208 (eval% found 512 59393 0x14c11804717f81b80b00414ad810509c4c3050812c23e04a15f81440be07604100000ae2ac) (by decide +kernel))
    (certifiedScan gaps 30208 30720 (eval% found 512 60417 0xc805c05481700b012d5d6814010607909b82e00aa08005982fc0a404305001d8162066) (by decide +kernel)))) (join (join
    (certifiedScan gaps 30720 31232 (eval% found 512 61441 0xac08f117021c50c041050016809892203c012c0a477807f83ec2d005906387580da05d06705dca70076) (by decide +kernel))
    (certifiedScan gaps 31232 31744 (eval% found 512 62465 0x7a8000094059070014881006b047e27013405104b81057d80a503b4b1c50011a) (by decide +kernel))) (join
    (certifiedScan gaps 31744 32256 (eval% found 512 63489 0x3280000b2000027009805e06781982a00001b7026809008904402240ca076) (by decide +kernel))
    (certifiedScan gaps 32256 32768 (eval% found 512 64513 0x17f000017400169b02202e2de618008999a012e04202884a8258050a4381e01d68e006501e0186107) (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block81920 : Covers gaps 81920 98304 :=
  (join (join (join (join (join
    (certifiedScan gaps 81920 82432 (eval% found 512 163841 0xf78000060040012815005904b039442607202804fc20205a13d0234110128056812c28c0d60c20dc80a6050) (by decide +kernel))
    (certifiedScan gaps 82432 82944 (eval% found 512 164865 0x940248c002d607616305a40b57b400003341c806a03489746f40777ec0964000000) (by decide +kernel))) (join
    (certifiedScan gaps 82944 83456 (eval% found 512 165889 0x521018384520067033810419a00010706300c6d6404501245e8058034353c11a061) (by decide +kernel))
    (certifiedScan gaps 83456 83968 (eval% found 512 166913 0x28018c0be07305085e01000c631a012c1060990218b6502c420040828408a04a33781340ac23e03e8220304080) (by decide +kernel)))) (join (join
    (certifiedScan gaps 83968 84480 (eval% found 512 167937 0x11c000051105058419a07b138110c0fc37a044838429d07407403fc09e06a) (by decide +kernel))
    (certifiedScan gaps 84480 84992 (eval% found 512 168961 0x2088801260b602f8000288485021033890a08b08f835c15c04f0318a800f63de) (by decide +kernel))) (join
    (certifiedScan gaps 84992 85504 (eval% found 512 169985 0x2d147429e05c11b800032644a05f01600a4044022059c08c000) (by decide +kernel))
    (certifiedScan gaps 85504 86016 (eval% found 512 171009 0x162160c08a0000b901c436639c07b83440c806c05f04ec0e8047) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 86016 86528 (eval% found 512 172033 0x16dc0be06f03a048409204c03e01080ee75a19d0b6010005013182040b404d03585d021a04b) (by decide +kernel))
    (certifiedScan gaps 86528 87040 (eval% found 512 173057 0x39c09c05d03001581b207b028bc900cd0a0023047c66c0b407981b00b02d20ee03880a00860b88ad01be0fd0228240286044) (by decide +kernel))) (join
    (certifiedScan gaps 87040 87552 (eval% found 512 174081 0x31a05d08c81c80ee05402713b042404606501509260f602086000d20510ef820c27a0a3) (by decide +kernel))
    (certifiedScan gaps 87552 88064 (eval% found 512 175105 0x8b883b809805317701400c2399027836429469c0a403180ce1db00001140e40660b9035008a000) (by decide +kernel)))) (join (join
    (certifiedScan gaps 88064 88576 (eval% found 512 176129 0xa31cc800008a04502f863813a05603c03640b20630dd028012804a0578a2c0f6d52) (by decide +kernel))
    (certifiedScan gaps 88576 89088 (eval% found 512 177153 0xca05c3e38f7c0840d303b01ac0d21ee023000008e13f048010412808003002e053a0ac) (by decide +kernel))) (join
    (certifiedScan gaps 89088 89600 (eval% found 512 178177 0x24060d5d903b018822c0460bd052400021403f05880b206f15c81a00cc05203f01400c0050060013c438061) (by decide +kernel))
    (certifiedScan gaps 89600 90112 (eval% found 512 179201 0x92445a92c80010c807e04004fc084051000014c2b0b5903601980a604a04101f40980aa) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 90112 90624 (eval% found 512 180225 0xd00ae05797b00be4dd03b01740920410af8b1c19a0a4026015417644102c013809007e08e01780a8043) (by decide +kernel))
    (certifiedScan gaps 90624 91136 (eval% found 512 181249 0x5b44fc029819c08806806601640a80beaba810c32a08219e4e6c10a0ac03104b809446f) (by decide +kernel))) (join
    (certifiedScan gaps 91136 91648 (eval% found 512 182273 0x7b032017808e0b103901701e400004485f981a08204dc86820607d02b815430c0590590c7831605604f060881e35d) (by decide +kernel))
    (certifiedScan gaps 91648 92160 (eval% found 512 183297 0xa006b054062c7200e900003c40bc04e0ed98e81ac04d026815c23800002201a81bf9b4) (by decide +kernel)))) (join (join
    (certifiedScan gaps 92160 92672 (eval% found 512 184321 0x1dc0e41c802b034812633e0cbbfc424005103502600c8074) (by decide +kernel))
    (certifiedScan gaps 92672 93184 (eval% found 512 185345 0x158076817c0e244002b03e80ac000b79847c0b81b31cd813000006802281580b0060067010c08e04105301e00cc103) (by decide +kernel))) (join
    (certifiedScan gaps 93184 93696 (eval% found 512 186369 0x60023014410e05a03083cc23c054056011810405102282c811807102402a106c08c0630324168155) (by decide +kernel))
    (certifiedScan gaps 93696 94208 (eval% found 512 187393 0xb1012019e0540b781e40a404303af2bc0a80b006b81500be04a02701540de66005702cc0f272004192b40f8063) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 94208 94720 (eval% found 512 188417 0x1cc0de071052813c108064041881c0fa12a02901040bc04c08e82641060ef04381e81a81a302b01c834c83d) (by decide +kernel))
    (certifiedScan gaps 94720 95232 (eval% found 512 189441 0xa302c815c36e0638ab000062809c034034c08406412501343fc04702d827000105d) (by decide +kernel))) (join
    (certifiedScan gaps 95232 95744 (eval% found 512 190465 0x490470f9418050c5ae0002fb4044039011c00012702d01082120d408e81200ba04c03b8bb008e0ac) (by decide +kernel))
    (certifiedScan gaps 95744 96256 (eval% found 512 191489 0xaa47c087000008c59a02f927808e07131001191f423e0a9049808a0fc) (by decide +kernel)))) (join (join
    (certifiedScan gaps 96256 96768 (eval% found 512 192513 0x150085010411213802601140b07d002886e812604c04a022c10400002182301a207b03d858009a0703c32da4192000) (by decide +kernel))
    (certifiedScan gaps 96768 97280 (eval% found 512 193537 0x6500005900de04204101080840460dd810809c04202992f808609a06603ec0863ee) (by decide +kernel))) (join
    (certifiedScan gaps 97280 97792 (eval% found 512 194561 0x8204902a81bc15408b03d03ec0b60bf0c181b409404d023000009607902a812011e000) (by decide +kernel))
    (certifiedScan gaps 97792 98304 (eval% found 512 195585 0xee000013017651a02a01262d204820f81540a29de02882040a205f0510000218161059a0fc4a010c) (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block147456 : Covers gaps 147456 163840 :=
  (join (join (join (join (join
    (certifiedScan gaps 147456 147968 (eval% found 512 294913 0x21c0d804d04302500b8054564851417476403d823800006807781d80ca09b031015dda806705384980b404e) (by decide +kernel))
    (certifiedScan gaps 147968 148480 (eval% found 512 295937 0x49044ca200a60e802388740c80e402c876032c083000088c08a04204f81d808c08d) (by decide +kernel))) (join
    (certifiedScan gaps 148480 148992 (eval% found 512 296961 0x68c5f221830c071c09804503401880fc137027800023604a02a01200ba0cd060810c0bc05b) (by decide +kernel))
    (certifiedScan gaps 148992 149504 (eval% found 512 297985 0x178e069811016a05805507540980964df855834807c04605401fc0710458e4054a07d64b078c09e11b) (by decide +kernel)))) (join (join
    (certifiedScan gaps 149504 150016 (eval% found 512 299009 0x1b6410215a06480002ee278123815009e10e00004e819a05705f0b400c808202d01ec3cc07b0438114092054) (by decide +kernel))
    (certifiedScan gaps 150016 150528 (eval% found 512 300033 0x53f13e87bc6a00e50340cac0c205c00000000a612302681300004c3031822c000102) (by decide +kernel))) (join
    (certifiedScan gaps 150528 151040 (eval% found 512 301057 0x19207c81800a204202b82d40b409c03b019819e0527b8812c3dc00004501440820000220270096084) (by decide +kernel))
    (certifiedScan gaps 151040 151552 (eval% found 512 302081 0x31c03c014871811b0228c300de0750a1931821a05d0a0014c10a4be08e8169a3f1e641e01cc24a000) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 151552 152064 (eval% found 512 303105 0x5d0348a0825009802132c817e04306a01f800004a03b1b940880aa09f01bc0c006105d812408c08a3b20438e78052) (by decide +kernel))
    (certifiedScan gaps 152064 152576 (eval% found 512 304129 0xda5df030020412804505c01a40c804d03c011c17a0a4037018044808f070814c560049037811009807315f80001a809b) (by decide +kernel))) (join
    (certifiedScan gaps 152576 153088 (eval% found 512 305153 0x2901a413608604f81d83c805b02e834c10605305782883d80ea000016009c0470e381580b6080) (by decide +kernel))
    (certifiedScan gaps 153088 153600 (eval% found 512 306177 0x36c120167051814409c96e00001180ee00002b50d029e0480fd82d421804502901900e60fd) (by decide +kernel)))) (join (join
    (certifiedScan gaps 153600 154112 (eval% found 512 307201 0x6e081d48f605119104400c81f502402781dc06c047851800007e02182000d604a0340bb9fca0bd03581186ce000) (by decide +kernel))
    (certifiedScan gaps 154112 154624 (eval% found 512 308225 0xa72ab80458340094097020818c15c0d6034399808805345b81b829e13403e020809e05d033817c000168) (by decide +kernel))) (join
    (certifiedScan gaps 154624 155136 (eval% found 512 309249 0xe002081340fe06a09c0ed80ca0a80eb800020604e02605dc0b4120056017414e0470255a7831e0a006d011c3aa103) (by decide +kernel))
    (certifiedScan gaps 155136 155648 (eval% found 512 310273 0x10101a414008c0278bec0a808a031000017c04503981480f604802e03f009e08a041011040c9ab) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 155648 156160 (eval% found 512 311297 0xde04d858823607f0469b000ba047086011015604404d04c008404905e84e0bae06202e01080bc0cd) (by decide +kernel))
    (certifiedScan gaps 156160 156672 (eval% found 512 312321 0xe080a61b7051811c2423861140118be20ac023812400004302d46240a80790223dc008414f033019c0d20a3) (by decide +kernel))) (join
    (certifiedScan gaps 156672 157184 (eval% found 512 313345 0xad04cc08206c0260000108e0b02f816031404e0a8021c0d099605a00001d0276035813c08c0ae04b02340d60f8) (by decide +kernel))
    (certifiedScan gaps 157184 157696 (eval% found 512 314369 0x3681200cc0c613016640a404703301280d81004d5020c0da05903382100ae35c02a81043be09e) (by decide +kernel)))) (join (join
    (certifiedScan gaps 157696 158208 (eval% found 512 315393 0x1a00920bf06381781a204a0270c680cc7ff00003846eceb102f84f019a0ac02a05040004ba) (by decide +kernel))
    (certifiedScan gaps 158208 158720 (eval% found 512 316417 0x9f81042860e7032011010e146112020c0b818202d01840ba0a3) (by decide +kernel))) (join
    (certifiedScan gaps 158720 159232 (eval% found 512 317441 0x2b40ec06902b031433404802c36fc08c04f256800011404f03581a42c009e022024c622c94) (by decide +kernel))
    (certifiedScan gaps 159232 159744 (eval% found 512 318465 0x6e02284a014604f0880afc24015702a060011a0470dd83280f4176025819048a0469e483983462b802b8168088205) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 159744 160256 (eval% found 512 319489 0x1080e20ac03a81f40a62b804081c00b044a0ef01940f805502c814c3f204302c02e0154046022000021a1f4) (by decide +kernel))
    (certifiedScan gaps 160256 160768 (eval% found 512 320513 0x81009a04a6f182440ae057000017408a04103a012c3dc05b022819009e82d0240bfc00011d) (by decide +kernel))) (join
    (certifiedScan gaps 160768 161280 (eval% found 512 321537 0x9f008418504301542ce04803501083ea07502986f80a205003f02c81f204404f82f070605a057017c17a1dc) (by decide +kernel))
    (certifiedScan gaps 161280 161792 (eval% found 512 322561 0x3cc0e80dd0ec811c15a04103f814817c0e806881640ce0b202c03840000f8049810c08408c04384540bc048) (by decide +kernel)))) (join (join
    (certifiedScan gaps 161792 162304 (eval% found 512 323585 0x1b204b026689408c14402301040a0056051020809206200001800960450248a980a0093000021026dd9e) (by decide +kernel))
    (certifiedScan gaps 162304 162816 (eval% found 512 324609 0x63b000000004c0248105a2e08f03a02540a608402b8e70000c25032022cd4231c194057017e0f5) (by decide +kernel))) (join
    (certifiedScan gaps 162816 163328 (eval% found 512 325633 0xa7c0ace9a812609308402240e027602401a80000a610e00002b40a702582400e82ef) (by decide +kernel))
    (certifiedScan gaps 163328 163840 (eval% found 512 326657 0x48b427805802d03a416006e05d010c2b014207981c918806b085029c2da04e027813812004a2a3844c0a2047) (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block212992 : Covers gaps 212992 229376 :=
  (join (join (join (join (join
    (certifiedScan gaps 212992 213504 (eval% found 512 425985 0xff383b4380066029826412e09604783800ca062022015829c042039820811204f18f03102c4053) (by decide +kernel))
    (certifiedScan gaps 213504 214016 (eval% found 512 427009 0x13620b2020896026a2db021827827a06009881b4104051074020c0a008702401200d60d204001bc0b804c) (by decide +kernel))) (join
    (certifiedScan gaps 214016 214528 (eval% found 512 428033 0x4a8106080027810477e05037680008b80d10e2820ebbe0a6) (by decide +kernel))
    (certifiedScan gaps 214528 215040 (eval% found 512 429057 0xec0ec9be010e05702385c814c10d07682181d81ca02781300ce09902101843f00970220c145d8322) (by decide +kernel)))) (join (join
    (certifiedScan gaps 215040 215552 (eval% found 512 430081 0x23017419610602801880da044083877c0a80e8038864c580b6504d00000a605d09c04c42ca310071835c21c344) (by decide +kernel))
    (certifiedScan gaps 215552 216064 (eval% found 512 431105 0x3d82b40fa0450dc0110bda8b702b190009205e05686ec22a083030812415010606c800011a0b8) (by decide +kernel))) (join
    (certifiedScan gaps 216064 216576 (eval% found 512 432129 0x1a412210a065829809208002481fc44cbea0220278d2c0d503602741000ad080011412205a153810ee48072) (by decide +kernel))
    (certifiedScan gaps 216576 217088 (eval% found 512 433153 0x2d11f00f00aa02702f00f604605882b02ea051071811017004602801dc0ba0b308e02742ce04e06a82f83480c3) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 217088 217600 (eval% found 512 434177 0x150094cf102fa2ec0000820240e500961d403189094280b2021011c29c09503186506560d8026050823e25b0c501a823407ba8f01d408804b) (by decide +kernel))
    (certifiedScan gaps 217600 218112 (eval% found 512 435201 0x12c82000e0ad806b811415809a468013411e2e5023810ca620620208420130576026115c0006a1) (by decide +kernel))) (join
    (certifiedScan gaps 218112 218624 (eval% found 512 436225 0x4580ae020815c1f8055029813400006003d81040860c602281083b80530c985c06c808b03b812018804702b82f0196072) (by decide +kernel))
    (certifiedScan gaps 218624 219136 (eval% found 512 437249 0x9e093048821800005d02d81040ee04f59801142460630bc81a80e004704c0168a0617c02f0150638052) (by decide +kernel)))) (join (join
    (certifiedScan gaps 219136 219648 (eval% found 512 438273 0x10c0e0137049015c6a8127054812008804709985e4000f4907c01a409afaa) (by decide +kernel))
    (certifiedScan gaps 219648 220160 (eval% found 512 439297 0x951cb011c0f40661e501ac1b4060024000009e06c06d024012e04a039dcbc27806d) (by decide +kernel))) (join
    (certifiedScan gaps 220160 220672 (eval% found 512 440321 0x4d03202b816a05404d811819404316d013c09404d026015c0ca0eb03e01040cc09564501100b4045031828c1100d0) (by decide +kernel))
    (certifiedScan gaps 220672 221184 (eval% found 512 441345 0x4302c874c16c09a02181500901c302387fc68a06905601cc2021d907f01500d80ff4b28aac096174) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 221184 221696 (eval% found 512 442369 0x12416e0bc16f060c132417028010462e0a502e04b00a6078035010c164157) (by decide +kernel))
    (certifiedScan gaps 221696 222208 (eval% found 512 443393 0x7e02918208dc05b000500813240a025812c2c0051) (by decide +kernel))) (join
    (certifiedScan gaps 222208 222720 (eval% found 512 444417 0x14008ce370d101200920a002403600c20d702e81a808204300002580c000013a03180a204702381ec16405906002b817607c) (by decide +kernel))
    (certifiedScan gaps 222720 223232 (eval% found 512 445441 0x12c0a4044028972816e06803b017c3de0f563201500fa06c0bb81340f41dc) (by decide +kernel)))) (join (join
    (certifiedScan gaps 223232 223744 (eval% found 512 446465 0x2a048025607f03c000047005506a01140a04b606e81840de28823583800a607c04d01180e804a) (by decide +kernel))
    (certifiedScan gaps 223744 224256 (eval% found 512 447489 0x14404704202840b804703183e846e220027824c0d221a077819f9e409502d012c0e005c055812c086357025044448404304001d43c6052) (by decide +kernel))) (join
    (certifiedScan gaps 224256 224768 (eval% found 512 448513 0x680278ad808c0430000f580da1420308ee58aa12903b90d897a08a) (by decide +kernel))
    (certifiedScan gaps 224768 225280 (eval% found 512 449537 0x4c4c00004c02402740ac05902581f00820000a806e40ba045040015c4380e703901a40b0120) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 225280 225792 (eval% found 512 450561 0x8182d00820b82108bcd2740500b28420109e440e7815813a05006901a020e05e) (by decide +kernel))
    (certifiedScan gaps 225792 226304 (eval% found 512 451585 0x32076736887280e60bb054012c10817f03901040be04b25401a00b405c) (by decide +kernel))) (join
    (certifiedScan gaps 226304 226816 (eval% found 512 452609 0x8600004a02940000b1035013ce1c044031015cfdc0f3028042816e3260a4876058c0d5) (by decide +kernel))
    (certifiedScan gaps 226816 227328 (eval% found 512 453633 0x1e010c06104c811c81c2af0b4039017207002f010cfb230403781780a004602401400820eb02583d40e806b9d982c81dc1bd) (by decide +kernel)))) (join (join
    (certifiedScan gaps 227328 227840 (eval% found 512 454657 0x2e016421702a021012808ed3002502e41942bb024013811a06c0225ab80c606606808fc0b418e) (by decide +kernel))
    (certifiedScan gaps 227840 228352 (eval% found 512 455681 0x1fa08002819603da05d029812444a04104701380f43ed038036808606f) (by decide +kernel))) (join
    (certifiedScan gaps 228352 228864 (eval% found 512 456705 0x2da05d57a0c582a209002202cc0840e802a011008c8680de81400f60aa0000ff9d0a04c0870114e400521d0853c0ce1e102a917800005e02987001320550285018122088) (by decide +kernel))
    (certifiedScan gaps 228864 229376 (eval% found 512 457729 0x5f1a346381eb02f845c21c05504583600c805702c839c0a207b03901e40a806002a012c08208812901488e2262) (by decide +kernel)))))))
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block32768 : Covers gaps 32768 49152 :=
  (join (join (join (join (join
    (certifiedScan gaps 32768 33280 (eval% found 512 65537 0x5363e40ec06b138868008606fa1a88cc1040810d782d00c005003f0fbc0aa0670450188766070) (by decide +kernel))
    (certifiedScan gaps 33280 33792 (eval% found 512 66561 0x1049d800003802fcc4605d03181700d604503301640a805d) (by decide +kernel))) (join
    (certifiedScan gaps 33792 34304 (eval% found 512 67585 0xbf0220d2415a1a13a907fc1b607b02e812ca0605085a02a80ac090) (by decide +kernel))
    (certifiedScan gaps 34304 34816 (eval% found 512 68609 0x9c0ac039a6704eb1d309582440c80000e102182160ff0360000090073030816408805002883280d40c9) (by decide +kernel)))) (join (join
    (certifiedScan gaps 34816 35328 (eval% found 512 69633 0x19c05181dc810043048810810607806b01ecb28048048821019c118027010c0c633f) (by decide +kernel))
    (certifiedScan gaps 35328 35840 (eval% found 512 70657 0x48a0ec02d82d09740b481c146c26e0ba07b81786c854700027a8146056) (by decide +kernel))) (join
    (certifiedScan gaps 35840 36352 (eval% found 512 71681 0x8e09004c81640b205805615601664e603f012c09a06908d02d0098052) (by decide +kernel))
    (certifiedScan gaps 36352 36864 (eval% found 512 72705 0x4e02bfd2c53405d02e03981460531ac81400a3bd6034010c2340d5) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 36864 37376 (eval% found 512 73729 0x5a00018ef8b805e03e820411804b0d101243af20509501b458404d036931c10a0c4) (by decide +kernel))
    (certifiedScan gaps 37376 37888 (eval% found 512 74753 0x2b8120086053024016422204f03210200860a7031017c09006d02d01a010a3d0) (by decide +kernel))) (join
    (certifiedScan gaps 37888 38400 (eval% found 512 75777 0x19414d59b08d25e408604706381f809008609980000d60590fe02640860bf07d817c0ea06c) (by decide +kernel))
    (certifiedScan gaps 38400 38912 (eval% found 512 76801 0x5a017498409905381300e61b104c02e82760fc72b81680a440110580000c604b03391c80a42a5) (by decide +kernel)))) (join (join
    (certifiedScan gaps 38912 39424 (eval% found 512 77825 0x6ea06747284f00b608205c81ac0c0168027013c08407603681100dc0b5025012891209403803a01124b0) (by decide +kernel))
    (certifiedScan gaps 39424 39936 (eval% found 512 78849 0x11c0cc06002089bc0ac047021800008e24e051088014204e) (by decide +kernel))) (join
    (certifiedScan gaps 39936 40448 (eval% found 512 79873 0xb42410ca8218ba606e02a812408a08178901ec0b205202d01240ae056) (by decide +kernel))
    (certifiedScan gaps 40448 40960 (eval% found 512 80897 0x990bb031000005f02181500d004b0820001ae02121e5028400004b) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 40960 41472 (eval% found 512 81921 0x20c044011812540002981c00b204b196813829a08013c81240ba06b294828019006b) (by decide +kernel))
    (certifiedScan gaps 41472 41984 (eval% found 512 82945 0xd603683f025e081030024824204902301040ac00016601e4126000) (by decide +kernel))) (join
    (certifiedScan gaps 41984 42496 (eval% found 512 83969 0x1be80d211b822409e0a0525817c0d21831a701f00880bf) (by decide +kernel))
    (certifiedScan gaps 42496 43008 (eval% found 512 84993 0x15800000005992309a00a61b0e2580a60cb2b7013c23a0591748138104099) (by decide +kernel)))) (join (join
    (certifiedScan gaps 43008 43520 (eval% found 512 86017 0x1b80001b504b01683d405408380003b606f03503640f005e) (by decide +kernel))
    (certifiedScan gaps 43520 44032 (eval% found 512 87041 0x1c47003cf048816c16408c05401400a00d702d91800ae73e02684980e0043) (by decide +kernel))) (join
    (certifiedScan gaps 44032 44544 (eval% found 512 88065 0xac05e03182640dc04c035853cebef660221b7410e09728596dcce40c802c01a40e805f) (by decide +kernel))
    (certifiedScan gaps 44544 45056 (eval% found 512 89089 0x31c09004a03801301760620bd80000fa0430238e9825807c04d12d03d808f) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 45056 45568 (eval% found 512 90113 0x100027035009ce3a02a03110ae0be05e01581c016c025018c09e000131024415c2c502481700b006105a03005200e6) (by decide +kernel))
    (certifiedScan gaps 45568 46080 (eval% found 512 91137 0x8302401240b004d0598324114076028018085a0a402755d819e0db77c02680a0053) (by decide +kernel))) (join
    (certifiedScan gaps 46080 46592 (eval% found 512 92161 0x5802f821c09411a02801400bc06002f011c23005b02681800fa04703181c8162068) (by decide +kernel))
    (certifiedScan gaps 46592 47104 (eval% found 512 93185 0xa4815409007f0d581900000af04881d000009305e82800c206813502c80d620f) (by decide +kernel)))) (join (join
    (certifiedScan gaps 47104 47616 (eval% found 512 94209 0x4d02c81302c225704217240d404f05803b80b011f02402306fa00004d82c00e807f0000990148070041827818e0ef) (by decide +kernel))
    (certifiedScan gaps 47616 48128 (eval% found 512 95233 0x1de14e04601640aa21804384900c005d02f81d014600002f000093c059) (by decide +kernel))) (join
    (certifiedScan gaps 48128 48640 (eval% found 512 96257 0x24502f01540005390cb83cc1fc11704181c835a0af41a8492e140f202181b80d4000) (by decide +kernel))
    (certifiedScan gaps 48640 49152 (eval% found 512 97281 0x840a702785900d2e68000010c094f5f022800011e081028891c0b83a202083201be05d) (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block98304 : Covers gaps 98304 114688 :=
  (join (join (join (join (join
    (certifiedScan gaps 98304 98816 (eval% found 512 196609 0x1080b005c04d91d80f004502a02840d404802e894529005c04d825c0a8060) (by decide +kernel))
    (certifiedScan gaps 98816 99328 (eval% found 512 197633 0xb9c0bc05102296a008c0db09581201902d2036013c0fc5cd17301860280440818144240042) (by decide +kernel))) (join
    (certifiedScan gaps 99328 99840 (eval% found 512 198657 0x11d705d81e40b604402324f413a04602302e8d7f22b1c201442c604a365819c202255) (by decide +kernel))
    (certifiedScan gaps 99840 100352 (eval% found 512 199681 0xb503d8114108153021032c0cc0a306281607de60612684440c005d02102a80f20a2) (by decide +kernel)))) (join (join
    (certifiedScan gaps 100352 100864 (eval% found 512 200705 0x22c11c0530e30c240aa07c059038110a000123054c0cc13402781600fe80d02c22e81660580de091009007a) (by decide +kernel))
    (certifiedScan gaps 100864 101376 (eval% found 512 201729 0x2e03bc0c605006281de63c1d0036017c0b00cb039023809407b19b82d414004507301740ac053) (by decide +kernel))) (join
    (certifiedScan gaps 101376 101888 (eval% found 512 202753 0x39669808a070817410008c031014009610f152873859007a03981080ae174) (by decide +kernel))
    (certifiedScan gaps 101888 102400 (eval% found 512 203777 0x338eb012e08202482cc00006b03402b809a00003c08fc0e21b81f195a00840b404f812c08c116) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 102400 102912 (eval% found 512 204801 0xcc022033412006f06502300a005903a01380ec05402181e00b407405a81b0094047053819419404a) (by decide +kernel))
    (certifiedScan gaps 102912 103424 (eval% found 512 205825 0x68815408a052022011c0c00f4041823c00006d03803cc0aa0000bb84300bc0420220dac0821a5) (by decide +kernel))) (join
    (certifiedScan gaps 103424 103936 (eval% found 512 206849 0x601d3816014210728282780900460003cf409808502303641040f7076826c0b6074035070c1a8084) (by decide +kernel))
    (certifiedScan gaps 103936 104448 (eval% found 512 207873 0x1140d87e6050838027e08c10f81b40ee06202e02240a405502303740a005102681540a007102c02c00b604d) (by decide +kernel)))) (join (join
    (certifiedScan gaps 104448 104960 (eval% found 512 208897 0x7284500a268d02d88041de08000005cc0c00d50cea1b84a80fc045024400005103d81d00c4100a8701b4098046) (by decide +kernel))
    (certifiedScan gaps 104960 105472 (eval% found 512 209921 0x4702c83d8f7a04207f024411004702782009f607503502680ac051055014809604a) (by decide +kernel))) (join
    (certifiedScan gaps 105472 105984 (eval% found 512 210945 0x2303180a604a020810409e0620a8015c08406a042024412a0a304001e40c606705283940900d5) (by decide +kernel))
    (certifiedScan gaps 105984 106496 (eval% found 512 211969 0x8a2af05f00000e20460f0013c0ba0790210b5426e00002601d808818506005980b007c) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 106496 107008 (eval% found 512 212993 0x50026018800004602082093ba00006781f03a604514e82280e418908282640fc095) (by decide +kernel))
    (certifiedScan gaps 107008 107520 (eval% found 512 214017 0x28027008d6151ce0d001b418f0330a501221f4271810825e059110019032004703281604ba0dc) (by decide +kernel))) (join
    (certifiedScan gaps 107520 108032 (eval% found 512 215041 0xda06b823c0b40814a581900da0af03101400be2c808c020400048d06700000e605205d012c1d0097) (by decide +kernel))
    (certifiedScan gaps 108032 108544 (eval% found 512 216065 0x3500423fb82600a80920bf011408464102481d0096581) (by decide +kernel)))) (join (join
    (certifiedScan gaps 108544 109056 (eval% found 512 217089 0x602fe816008e06300004240d008b07903742fe000023815419e10d102027c08c00002582880c2088032817019212611a15c4090045) (by decide +kernel))
    (certifiedScan gaps 109056 109568 (eval% found 512 218113 0x2e41f102981080a007702198cc15eb7865380000fe07d020810c19404a0208688c0e04902102f42ea0cc) (by decide +kernel))) (join
    (certifiedScan gaps 109568 110080 (eval% found 512 219137 0xb108e600003106640c60a70bb82c865a0b106983cc0b00b3) (by decide +kernel))
    (certifiedScan gaps 110080 110592 (eval% found 512 220161 0x1b505307e80a0000000016c2b604b027249800019902441980901ca) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 110592 111104 (eval% found 512 221185 0xf0427c0cd02984c011c05805281040961dc04b023814e7c502381780a205e02401300a4175) (by decide +kernel))
    (certifiedScan gaps 111104 111616 (eval% found 512 222209 0xa402895a800007e810c1ee11810f82740a40440e5e00813007a) (by decide +kernel))) (join
    (certifiedScan gaps 111616 112128 (eval% found 512 223233 0x11c11d0bb02c064c0a208e02e86805c0057100812420006604a83b84aa080) (by decide +kernel))
    (certifiedScan gaps 112128 112640 (eval% found 512 224257 0x5802eb3bc13aa3402a000008804a02702280a604402b01843de0f2026956408468713b02a420e05f) (by decide +kernel)))) (join (join
    (certifiedScan gaps 112640 113152 (eval% found 512 225281 0x1103510220000084115026017017206c00001541940ad064810808a07402684280aa0b6) (by decide +kernel))
    (certifiedScan gaps 113152 113664 (eval% found 512 226305 0xe60a315f036010e712044816c1b00be2f981243716fb02b833008405002f05201ae04b) (by decide +kernel))) (join
    (certifiedScan gaps 113664 114176 (eval% found 512 227329 0x21a09a02481188a841504507a400005703f099d36205c04003a408611f941820809209d02e8394000165) (by decide +kernel))
    (certifiedScan gaps 114176 114688 (eval% found 512 228353 0x11c0f605a02901080a204104f814810c381034021c0aa09402d01d009000003003581960b0) (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block163840 : Covers gaps 163840 180224 :=
  (join (join (join (join (join
    (certifiedScan gaps 163840 164352 (eval% found 512 327681 0x2d017c1d418102d813816405b0f7811015a05319603f80a406802301f01d20490da01401c008d) (by decide +kernel))
    (certifiedScan gaps 164352 164864 (eval% found 512 328705 0x1be04b023820413000004a82200be04a085021c20c0b50270436f162a52eb817411807d) (by decide +kernel))) (join
    (certifiedScan gaps 164864 165376 (eval% found 512 329729 0x731c0bc14d0e18eb4262155024021039804d02b01c00a8072039815c1041dd2a902cc26e08b0fc060c095769) (by decide +kernel))
    (certifiedScan gaps 165376 165888 (eval% found 512 330753 0x5702601042422db039014810004a0288174108042024026c0cc049361060c00007f04b01400b8058) (by decide +kernel)))) (join (join
    (certifiedScan gaps 165888 166400 (eval% found 512 331777 0x9e1c52ec84dc2240fe02801080ac0a5000021628004b0243aa80e60da) (by decide +kernel))
    (certifiedScan gaps 166400 166912 (eval% found 512 332801 0xaa0e002693a00ac41d05a87080be0af3c581700d40410888540176042) (by decide +kernel))) (join
    (certifiedScan gaps 166912 167424 (eval% found 512 333825 0x12fc08c18804e860008608dd7001a418a04802c817c09c2ff0470111a0207704403485d4768) (by decide +kernel))
    (certifiedScan gaps 167424 167936 (eval% found 512 334849 0x92068031808a070183812409251b0911f9c2560d60fa810809d9ad000010cd640aa021829c2ee444) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 167936 168448 (eval% found 512 335873 0x23866808a000115819011e062abc02840ce05912501440a00d504901781361850418120090042) (by decide +kernel))
    (certifiedScan gaps 168448 168960 (eval% found 512 336897 0x3783300c6ac806a0130181e53027019409a33102281182d624804601d40ba089) (by decide +kernel))) (join
    (certifiedScan gaps 168960 169472 (eval% found 512 337921 0x3b093c1a808705f87cc0900cb03c01141180430d7823011600004002e409047603482600b0340) (by decide +kernel))
    (certifiedScan gaps 169472 169984 (eval% found 512 338945 0x6c08320481a607b747011842a07509804500fc10d025823809c05b) (by decide +kernel)))) (join (join
    (certifiedScan gaps 169984 170496 (eval% found 512 339969 0x11802301e814a05e03003dc0c010702b82ac4aa56213b03742b80ad042018c7fa0e003681141ae05e) (by decide +kernel))
    (certifiedScan gaps 170496 171008 (eval% found 512 340993 0xce08c04502f00c206811a89d009607602401a81241b802701b800113e1d2844c08e06703c01e0088133) (by decide +kernel))) (join
    (certifiedScan gaps 171008 171520 (eval% found 512 342017 0xa981fc19204102a000009c0fe03d00000d80475a4810839212f2b69b109746790335d521b004c05a04180ea294) (by decide +kernel))
    (certifiedScan gaps 171520 172032 (eval% found 512 343041 0x5404f019008220802165980c006c028014c08605c02482c91482c80638180096000) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 172032 172544 (eval% found 512 344065 0x23816c0d807a02c82800ea06700001640fe04445281500d205c03121781321c811f01cc3041c402d04b47ba713) (by decide +kernel))
    (certifiedScan gaps 172544 173056 (eval% found 512 345089 0x1985e43cc02407b83d60e402501f00dc0ed023019c87e0761d109640c0081) (by decide +kernel))) (join
    (certifiedScan gaps 173056 173568 (eval% found 512 346113 0x3c07b40ce02b8a3c12004303c01980b00900221c0c08a7a902f04a40ee0520e6021c0842b5) (by decide +kernel))
    (certifiedScan gaps 173568 174080 (eval% found 512 347137 0x2701b800008b00002900da07d11b0c3008cb2e022011535009002101b809804802502800a021c06a8118ae2000) (by decide +kernel)))) (join (join
    (certifiedScan gaps 174080 174592 (eval% found 512 348161 0x8982808ee6460218108116053021010c09808e04301480a81a002403338d606e02c02141a4057) (by decide +kernel))
    (certifiedScan gaps 174592 175104 (eval% found 512 349185 0x2e80e404600008903c204d03e09880823d806281340f41dd0e9870010c0c2046029c4c21a0035014027e09d) (by decide +kernel))) (join
    (certifiedScan gaps 175104 175616 (eval% found 512 350209 0x15c0a604202081041dc06f02701441e005502b00002440912a904b00be175) (by decide +kernel))
    (certifiedScan gaps 175616 176128 (eval% found 512 351233 0xf008d0000f304a20d302281302fc04303282940820e506d81400b42e904e013412e05003fb8140aa0a8) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 176128 176640 (eval% found 512 352257 0xa215d05183c409e0480398f3c2b80421f602e80820800358148108043) (by decide +kernel))
    (certifiedScan gaps 176640 177152 (eval% found 512 353281 0x1101d408504e057c0ca2d4025030809200002882b020c09b02902d80ac00002782180f20a703f6d6c000071) (by decide +kernel))) (join
    (certifiedScan gaps 177152 177664 (eval% found 512 354305 0x21812337808c0e0020031c2be021087c0ac08402a01607fc0a702281c014829005a814012e132) (by decide +kernel))
    (certifiedScan gaps 177664 178176 (eval% found 512 355329 0x900420318108d7406602a013408c34302902b8a8007402281b400013806601641bc04e) (by decide +kernel)))) (join (join
    (certifiedScan gaps 178176 178688 (eval% found 512 356353 0x4381281ae0801188e9c0e6072021828814209004b82b00dc07f0a4b7dc0a0045028878c0dea7c04002d009e0bd) (by decide +kernel))
    (certifiedScan gaps 178688 179200 (eval% found 512 357377 0xd2126000197023604b077011814a124549810c09a08802a09300b2742000010494017002900000c8147) (by decide +kernel))) (join
    (certifiedScan gaps 179200 179712 (eval% found 512 358401 0x1e416e0aa03607c415005103483e80b200002a8178086046020829019c04509901043ec056028017c11c126) (by decide +kernel))
    (certifiedScan gaps 179712 180224 (eval% found 512 359425 0x46c09609808798de1940c402301b008c11605e8002fee04302601ac0ea0540350374260106) (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block229376 : Covers gaps 229376 245760 :=
  (join (join (join (join (join
    (certifiedScan gaps 229376 229888 (eval% found 512 458753 0x5bf06e86f408600004c0168084060033bb5419e22423d83700ea07602c81ec0b007d02501c00960540370200090047) (by decide +kernel))
    (certifiedScan gaps 229888 230400 (eval% found 512 459777 0x4b03202b405102c014c2de1980238404126079077800008c0d807b01300a0077) (by decide +kernel))) (join
    (certifiedScan gaps 230400 230912 (eval% found 512 460801 0x53c09d5cc0b4844c0ae4b0025031009a3e60be831c08412902285fc220081) (by decide +kernel))
    (certifiedScan gaps 230912 231424 (eval% found 512 461825 0x2e013c0d809902782800e208f0280330dba0af02a81340903c906082f80002180a982cc0000a0) (by decide +kernel)))) (join (join
    (certifiedScan gaps 231424 231936 (eval% found 512 462849 0xfdd3d0b5853c09809a05581441ae0a20a781a00001d1) (by decide +kernel))
    (certifiedScan gaps 231936 232448 (eval% found 512 463873 0x4502e012422e050101042850806606303081320bf82c05600b05fe024834c0c4000) (by decide +kernel))) (join
    (certifiedScan gaps 232448 232960 (eval% found 512 464897 0x14336f000010c17204806c0488170067023848c0841510370134432f6d000018c088000) (by decide +kernel))
    (certifiedScan gaps 232960 233472 (eval% found 512 465921 0x10c18c0b3049020408434400001c013c057058018810205503c822c23a07789a03a010c08303101800de287030844c0a0048) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 233472 233984 (eval% found 512 466945 0xac0000b216cc1b407503008880b804703881c417805a00002202ee2fb03a01c80a009b02881bc0a006a03b08201162b702103480d0064) (by decide +kernel))
    (certifiedScan gaps 233984 234496 (eval% found 512 467969 0x1ec12404e0560178ae004706e01b811e05d4fe800042205c02983680e00a00318af81fc050) (by decide +kernel))) (join
    (certifiedScan gaps 234496 235008 (eval% found 512 468993 0x1f00b40c284780000a40df02334a7148068043827c11005202482ec2ac10403381081da05028381500b20a802f81e00f853f) (by decide +kernel))
    (certifiedScan gaps 235008 235520 (eval% found 512 470017 0x80043815c08209af7dbd4413004203383fc0cc06008784701040c102901a00ae1c904381500b5d9402681242500db08c80000c20a6) (by decide +kernel)))) (join (join
    (certifiedScan gaps 235520 236032 (eval% found 512 471041 0x8430b01140c609c04c0ab80000fa030018021a0b002f024025e00008081b00aa076) (by decide +kernel))
    (certifiedScan gaps 236032 236544 (eval% found 512 472065 0x42011c19c05503582601380c302404480840581b2011818a1ba44f810816804202e819c11204c078013815007a) (by decide +kernel))) (join
    (certifiedScan gaps 236544 237056 (eval% found 512 473089 0x9c07f03b02941b408803387fc0ac043095818008e10302111d408646b64901040c40eb043016808a0cf045010414004a) (by decide +kernel))
    (certifiedScan gaps 237056 237568 (eval% found 512 474113 0xcf8c70156060027828409807f18c011821868006a82900ae05500001ec098113) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 237568 238080 (eval% found 512 475137 0x31607a20581c80ce05004f01242981d2052819011a1cb02c81480868a2) (by decide +kernel))
    (certifiedScan gaps 238080 238592 (eval% found 512 476161 0x2da821c1080e204203440e808a02b82680ca078085816c0da0ff05d815817609202e012c19404507d01800855dd) (by decide +kernel))) (join
    (certifiedScan gaps 238592 239104 (eval% found 512 477185 0x2741da05202a02e00ba08e043c7d800008a02087440a6000071027c3c0046) (by decide +kernel))
    (certifiedScan gaps 239104 239616 (eval% found 512 478209 0x2d84e609f02b82081620de02182ec0009dc05c02f426e05f02202081aa0d9370052c0cc04c02281540b80660500158128041) (by decide +kernel)))) (join (join
    (certifiedScan gaps 239616 240128 (eval% found 512 479233 0x9a02307140b42bf02c81c418c08c2b401102000be0dd01b016406803881381ac113) (by decide +kernel))
    (certifiedScan gaps 240128 240640 (eval% found 512 480257 0x9c058027021817e7ca028052c29a10b04301e00bc04405d02e813404504b811c20c06a) (by decide +kernel))) (join
    (certifiedScan gaps 240640 241152 (eval% found 512 481281 0x6709e011c0be07d02b01a08f005c02301b40b606e02f81a810a0d902206401ac144) (by decide +kernel))
    (certifiedScan gaps 241152 241664 (eval% found 512 482305 0xb4091026024c2020443b8810815e04802a1ac41000bf02982d800004d06202600a604a) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 241664 242176 (eval% found 512 483329 0xbc04700004d418804c02b8df40d204200002618c626203789a00fe05200001d00b807d) (by decide +kernel))
    (certifiedScan gaps 242176 242688 (eval% found 512 484353 0x4a03440f418603103682787de02401240a205102601140bccbd0598142cd40650271158157bc155c01440fa270) (by decide +kernel))) (join
    (certifiedScan gaps 242688 243200 (eval% found 512 485377 0x5f814c33406c029082399404500000000ee77e144812c1d205402f000016607e8c2024816819e) (by decide +kernel))
    (certifiedScan gaps 243200 243712 (eval% found 512 486401 0xc4c067024099048a09c02c81c01962b8028858810c0af0290188000b30062818808c08504a01848a61ba) (by decide +kernel)))) (join (join
    (certifiedScan gaps 243712 244224 (eval% found 512 487425 0x2cf04283d440a09e08283ec12204102f02d00e426404485c419c00009c014c22207702c0d840c004f) (by decide +kernel))
    (certifiedScan gaps 244224 244736 (eval% found 512 488449 0x29000011e7a50220fe80f008e06c01f40860b002081bc08c0770578b500fe78731401604b405a) (by decide +kernel))) (join
    (certifiedScan gaps 244736 245248 (eval% found 512 489473 0xed853409219102482109900f3024ef74158053) (by decide +kernel))
    (certifiedScan gaps 245248 245760 (eval% found 512 490497 0x5711f02744680432d981081e50d90398d701e604c00003780e405d03784580a609705c01980c004602d01a40bc078) (by decide +kernel)))))))
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block49152 : Covers gaps 49152 65536 :=
  (join (join (join (join (join
    (certifiedScan gaps 49152 49664 (eval% found 512 98305 0xc606202502d02c60b204282ac00006a02f81440a216903f03bc1400dc) (by decide +kernel))
    (certifiedScan gaps 49664 50176 (eval% found 512 99329 0x1c4084038811e20204604f81940cc053) (by decide +kernel))) (join
    (certifiedScan gaps 50176 50688 (eval% found 512 100353 0x646d2402081500b618609401bc11a08404802381881fa02a01c82823e70d58138120453) (by decide +kernel))
    (certifiedScan gaps 50688 51200 (eval% found 512 101377 0x5103385dc0b805203c050436806102201980e605f026018819805902383d818805bebf86900bc240) (by decide +kernel)))) (join (join
    (certifiedScan gaps 51200 51712 (eval% found 512 102401 0xa903a835d01a8f30cb00001ba102029878428609803b83380f0048026068a5f6041157012815210904e02280be3fe) (by decide +kernel))
    (certifiedScan gaps 51712 52224 (eval% found 512 103425 0x2e030410406802382140000cd386012c0840431db2e6c148068) (by decide +kernel))) (join
    (certifiedScan gaps 52224 52736 (eval% found 512 104449 0x32d8d501f606807b017408c080000012812ff3405381401fa000) (by decide +kernel))
    (certifiedScan gaps 52736 53248 (eval% found 512 105473 0x1284aa79306c88c5f020ae094824809e2ac000023008c000) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 53248 53760 (eval% found 512 106497 0x2680a7100017829a0ac24b00000f808302101a5222149000065c2b012000001a00860f10c697d05760571a9823c096047) (by decide +kernel))
    (certifiedScan gaps 53760 54272 (eval% found 512 107521 0x7b86b405f025018024e04b03c0cb40f2099032012553c0b803001440c8127) (by decide +kernel))) (join
    (certifiedScan gaps 54272 54784 (eval% found 512 108545 0x76102817827226802881040d208102c01c01b604305e868c0f008602e98300000ab03003040e6099) (by decide +kernel))
    (certifiedScan gaps 54784 55296 (eval% found 512 109569 0xc404a022000008205402e04100b0cc004f028c0a404400003c013a04a054014814804302489d426c0d6) (by decide +kernel)))) (join (join
    (certifiedScan gaps 55296 55808 (eval% found 512 110593 0xb20ac02fc0ae1df044110c43000003487b854011726381f8098050) (by decide +kernel))
    (certifiedScan gaps 55808 56320 (eval% found 512 111617 0x9431d077817865829512481b80ac1c109c01480f014410785941660000216cc800004a) (by decide +kernel))) (join
    (certifiedScan gaps 56320 56832 (eval% found 512 112641 0x47c00b40ce09582700a8049021826c0b80d9020816c22a080041919c81c14b601035c264092) (by decide +kernel))
    (certifiedScan gaps 56832 57344 (eval% found 512 113665 0xd307f00000fe11107e044000000002102c80a2180) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 57344 57856 (eval% found 512 114689 0x48472253009c07502c012c16208942f82e425e00003801ac0f0fbf052014c0b8062061816009a1aa) (by decide +kernel))
    (certifiedScan gaps 57856 58368 (eval% found 512 115713 0xbe36f000010c0e413a02086400c606d02581742b204615e02240c20001b501340a63ac) (by decide +kernel))) (join
    (certifiedScan gaps 58368 58880 (eval% found 512 116737 0xe541202f40cc05913581240c6062025817809406720281080c2067) (by decide +kernel))
    (certifiedScan gaps 58880 59392 (eval% found 512 117761 0x2081640de03581400aa13d0a58d8411a0bf039020c0e808a71e2634a740ed) (by decide +kernel)))) (join (join
    (certifiedScan gaps 59392 59904 (eval% found 512 118785 0x1e00920760769bbc09a0b808901300f404904784880aa16903b05ec0d407104203bc08c0690df11900d40a4029368409015f) (by decide +kernel))
    (certifiedScan gaps 59904 60416 (eval% found 512 119809 0x2305a124004e028026c2b85ce02e02780aa04a029012808204603601cc11606d040026009e045) (by decide +kernel))) (join
    (certifiedScan gaps 60416 60928 (eval% found 512 120833 0x4fc02981400bc132028019817c152026026c2240a70232314092073) (by decide +kernel))
    (certifiedScan gaps 60928 61440 (eval% found 512 121857 0x1ae10f02704217ec09b0390e581ba0f402285000be041026010c58614e04e025cd16061033024897a0a64380188112000) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 61440 61952 (eval% found 512 122881 0x6d07b011413c07b1a8813400101002503943300a403501101263c104181c40c004e02401e00b2068) (by decide +kernel))
    (certifiedScan gaps 61952 62464 (eval% found 512 123905 0x61805302ec09e1ba073815800004f07601fc0a200002f020096429e08984340a4043) (by decide +kernel))) (join
    (certifiedScan gaps 62464 62976 (eval% found 512 124929 0x2e4b3804a031819c000250045816c47c05f33c043c08c1b102e92d008e9820bc01540a6286) (by decide +kernel))
    (certifiedScan gaps 62976 63488 (eval% found 512 125953 0x921380fd02f81000a202f811917404500001a80a21b104201d40b006a0000184180056028026c13a0dd35581107141ae) (by decide +kernel)))) (join (join
    (certifiedScan gaps 63488 64000 (eval% found 512 126977 0x2282bc092041038018c0dea25032010c1d4092029822c0b0042023818c10410903902dc0a80df040049c37818c03305d408204a05a816866a058) (by decide +kernel))
    (certifiedScan gaps 64000 64512 (eval% found 512 128001 0xd607e05e012c0c7e46f2f83d00b6047024cff017007605a020414205203404504e60490518198102057) (by decide +kernel))) (join
    (certifiedScan gaps 64512 65024 (eval% found 512 129025 0xef02883cc0c446815282ac0f22760240358000068) (by decide +kernel))
    (certifiedScan gaps 65024 65536 (eval% found 512 130049 0x28c82bc1b608c02081a420a09b060016808a0ea00001680f205e00001bd9b006e) (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block114688 : Covers gaps 114688 131072 :=
  (join (join (join (join (join
    (certifiedScan gaps 114688 115200 (eval% found 512 229377 0x8c02607bc13606809603dc00011302503140ae10f0c90a500880624271fdc090049) (by decide +kernel))
    (certifiedScan gaps 115200 115712 (eval% found 512 230401 0x9004181184e006f06c8b4009c06a02381280a230d020811809606606781601ae051) (by decide +kernel))) (join
    (certifiedScan gaps 115712 116224 (eval% found 512 231425 0x11025e06708c81140941a403184d018e3e2040c1fc1001520f781b80e2043) (by decide +kernel))
    (certifiedScan gaps 116224 116736 (eval% found 512 232449 0x22905003e012e12604e012019200005c826057605a17401200d804d1f293701e611d03681204ae052286040c0b0068) (by decide +kernel)))) (join (join
    (certifiedScan gaps 116736 117248 (eval% found 512 233473 0x124088021018000117c06588d82380430339a980b806004f800012604f0558118118042) (by decide +kernel))
    (certifiedScan gaps 117248 117760 (eval% found 512 234497 0x18c043f13813017604309801b810814e02481a0eb804102d01280b000008d812416608b0337e1c08e06407d81200f6120) (by decide +kernel))) (join
    (certifiedScan gaps 117760 118272 (eval% found 512 235521 0xca05f02d0f3c00040903ae56009682c02f01282dc096021017c1a2091032037ba4c18402400008e8103) (by decide +kernel))
    (certifiedScan gaps 118272 118784 (eval% found 512 236545 0xbf81600aa06a04a16180a81e20ac814809814b03081b84a666909c01a8090088047813c0a407400001700d4045) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 118784 119296 (eval% found 512 237569 0x5e01d84141a60a3011408e06f02301641181050281f2c10407c0452d880a605305b0354000885) (by decide +kernel))
    (certifiedScan gaps 119296 119808 (eval% found 512 238593 0x2760738514d120480b501d047e066022016c21024203481700d80e6036010c17e2f136e83880be4e1) (by decide +kernel))) (join
    (certifiedScan gaps 119808 120320 (eval% found 512 239617 0x9404e02845aa05003781140ec08b03e81500ae0ee03200004280af082011c35e048) (by decide +kernel))
    (certifiedScan gaps 120320 120832 (eval% found 512 240641 0x2a608607f830811a04702201480e0185046886433417a03a010843a0771fb023409805c047028410039a) (by decide +kernel)))) (join (join
    (certifiedScan gaps 120832 121344 (eval% found 512 241665 0x44813c40210e03a01380bc04d0320333ba80b403301181420cd02106ac0fc0420001acc2fa23361e8324100050) (by decide +kernel))
    (certifiedScan gaps 121344 121856 (eval% found 512 242689 0x8c4490b58aa00ee21d0d289480d8050021b59c09804102d103c10844906485fc18a049) (by decide +kernel))) (join
    (certifiedScan gaps 121856 122368 (eval% found 512 243713 0xa605103189d8be80d003087a81000b205183dc0a80d00c8815030a04d) (by decide +kernel))
    (certifiedScan gaps 122368 122880 (eval% found 512 244737 0x8d06c01700000000000f681561ec22581d4d700821ab80000da46446105740ac000025811fc00042) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 122880 123392 (eval% found 512 245761 0x5f8160000144030023087609a5b801dc11407c1688274082048030819c00006e02903f013e08409981a812c07c) (by decide +kernel))
    (certifiedScan gaps 123392 123904 (eval% found 512 246785 0x1780ce04c03a820800004804201e40c00cc60e31e80d60690300144670081) (by decide +kernel))) (join
    (certifiedScan gaps 123904 124416 (eval% found 512 247809 0x3d40c005404d011c0ba04b04e01bc0e2274026885c0a60f208881d4208423035038400031c189428c30a04c02a947c0ea0a2) (by decide +kernel))
    (certifiedScan gaps 124416 124928 (eval% found 512 248833 0xa385488c605b02f81780be0a215d017010a0fc05283c288a05c036022c0b4458) (by decide +kernel)))) (join (join
    (certifiedScan gaps 124928 125440 (eval% found 512 249857 0x580250708da846504581b80962f82c784d008c07305b814816005400001140d800002e82247a09d7) (by decide +kernel))
    (certifiedScan gaps 125440 125952 (eval% found 512 250881 0x44025010411007067b010812009709f034c084f7c0af04ec0902cf097031c78c0a8) (by decide +kernel))) (join
    (certifiedScan gaps 125952 126464 (eval% found 512 251905 0xb804a02981280d404502c833009c0a95a082e00900ec05481d010409c30780000b8042) (by decide +kernel))
    (certifiedScan gaps 126464 126976 (eval% found 512 252929 0xa1812008e05104b81d46980c305601080b0067026811c0000470ba04046ac09a105027c0c60460a081c4256b54) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 126976 127488 (eval% found 512 253953 0x10134d81081640a000003540c618805584841f459e06bda5c1cc05f0658b1c1bc1270ce830008a050) (by decide +kernel))
    (certifiedScan gaps 127488 128000 (eval% found 512 254977 0x26a2bdfac1830b103f48500f902481400a609f03f01740944ce057814c0d4049) (by decide +kernel))) (join
    (certifiedScan gaps 128000 128512 (eval% found 512 256001 0xee07602782280ff38f021010c10c074032897d8980860a401a42282a002101780000e403b8198af2058) (by decide +kernel))
    (certifiedScan gaps 128512 129024 (eval% found 512 257025 0xa102281cc0be0521029be00f80a703482201562a4086811038808e) (by decide +kernel)))) (join (join
    (certifiedScan gaps 129024 129536 (eval% found 512 258049 0x1d205c02a03e40a005a04790bc18cd9303c825c17407805303740880e806c8abc15008616f83a017e06f03f1ea00f80a8) (by decide +kernel))
    (certifiedScan gaps 129536 130048 (eval% found 512 259073 0x67025826011ce55073827408e29f03202a837a50b09d01a81c005d02e02300b41ad) (by decide +kernel))) (join
    (certifiedScan gaps 130048 130560 (eval% found 512 260097 0x13008805504e047c18c20dc6a035027205102681a814458e2dd014825c3230db016008600005f01a4120048) (by decide +kernel))
    (certifiedScan gaps 130560 131072 (eval% found 512 261121 0xa003540ec187e6781a408a04b02d02a00b20c204083d82260560de8bcc79406f0ce011c0ba0fb03580000b207b) (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block180224 : Covers gaps 180224 196608 :=
  (join (join (join (join (join
    (certifiedScan gaps 180224 180736 (eval% found 512 360449 0x9694880ea29027882084f213507d81dc10605003f81d00a604203101088b411e000010420c047) (by decide +kernel))
    (certifiedScan gaps 180736 181248 (eval% found 512 361473 0xa5035016603d86f07d0100025011c10d64605581e01c2087028826c100041) (by decide +kernel))) (join
    (certifiedScan gaps 181248 181760 (eval% found 512 362497 0x103418606e00000001f238a14582640f407500001d40c0042026813413200002c8ae400010e) (by decide +kernel))
    (certifiedScan gaps 181760 182272 (eval% found 512 363521 0x8404203184001ba95f746014c0d600006a82180e205415425180ae0d900002c40b818b47416d40d9d8a03d01deffc127) (by decide +kernel)))) (join (join
    (certifiedScan gaps 182272 182784 (eval% found 512 364545 0x8602711f420404f02511bc24c0500eb07180a2042000010c09005704101140862f205a0000104343044810817a04a) (by decide +kernel))
    (certifiedScan gaps 182784 183296 (eval% found 512 365569 0x10012f30a01500e204802784703961f27a681500f0078129013c1780bd) (by decide +kernel))) (join
    (certifiedScan gaps 183296 183808 (eval% found 512 366593 0x15300001a812604f04f021c0c60420ec0180bc40de033853c0b606823d01040a80ed) (by decide +kernel))
    (certifiedScan gaps 183808 184320 (eval% found 512 367617 0x15006581080a422e000050c0f60000da811008a07406881d40ce06707083f00ca08f02d014c9f0130026811811a044066811c0fe06ba1f09cc0a80c3) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 184320 184832 (eval% found 512 368641 0x1f604e05c05142940801550240dae0d50a781100be00003401057e8041069827c0f604603b81dc268638) (by decide +kernel))
    (certifiedScan gaps 184832 185344 (eval% found 512 369665 0x9c04200003d40f008b02383a40e6069035023010c054061869809004b0a001e02da12c) (by decide +kernel))) (join
    (certifiedScan gaps 185344 185856 (eval% found 512 370689 0x3482a00a206618b9e7810a0dc0218108f0204b028049c1c00af00002304748b50cb8314266098) (by decide +kernel))
    (certifiedScan gaps 185856 186368 (eval% found 512 371713 0x1168c702190f417605f02d812c0001502720a94227e000da81d00d600005a0134102085) (by decide +kernel)))) (join (join
    (certifiedScan gaps 186368 186880 (eval% found 512 372737 0xc703f5bd4000065040824039404703107da4f004103082b80ce05203f8a90088068) (by decide +kernel))
    (certifiedScan gaps 186880 187392 (eval% found 512 373761 0x11f81101a620a070066c16c0b10ad810c0ec04b024833c1160420d581140a209f) (by decide +kernel))) (join
    (certifiedScan gaps 187392 187904 (eval% found 512 374785 0x4402082700f804202701549680b302683500b4057312810c0e83e602b975466e00003c817c2700bc) (by decide +kernel))
    (certifiedScan gaps 187904 188416 (eval% found 512 375809 0xac07f022011816007102b01d00a40d205e81041620f0028800024a1c811b816808804c08a0ffd8fc054) (by decide +kernel)))))) (join (join (join (join
    (certifiedScan gaps 188416 188928 (eval% found 512 376833 0x6c81f80a00db03a011024e05c02ca13409405302f01240f404d06a010811008402101dc11e0460998281a9200008b82c808c07e) (by decide +kernel))
    (certifiedScan gaps 188928 189440 (eval% found 512 377857 0x13c023021415f4f30891ae40d00f005601300b404503882300c40b70aa096c0d40610320138502090) (by decide +kernel))) (join
    (certifiedScan gaps 189440 189952 (eval% found 512 378881 0x13866005b0392fa000004b0270d5c12c2d103704200981b204001140a033dc96014c0ba04502f011423005c) (by decide +kernel))
    (certifiedScan gaps 189952 190464 (eval% found 512 379905 0x2000f83bb0818ad80a404d02d01700aa05c034a5b009006017f854a878048) (by decide +kernel)))) (join (join
    (certifiedScan gaps 190464 190976 (eval% found 512 380929 0x866fc0550ba865211102a015c086077031830009c0b3041018070813102b81781aa00002281580bc092) (by decide +kernel))
    (certifiedScan gaps 190976 191488 (eval% found 512 381953 0x85b14b434805703a03d0000568063019c0ee120023011c14406229b000012c04615902b00ce04f027012c0c01bc) (by decide +kernel))) (join
    (certifiedScan gaps 191488 192000 (eval% found 512 382977 0x28029c11810c078882430a1c40c5019009c0ea13101681a006614a05885f80b9025815413e24c) (by decide +kernel))
    (certifiedScan gaps 192000 192512 (eval% found 512 384001 0x19c0b210300009740b8068939015431c00003b814016406202d02204ce06607288900f927012a820c354193) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 192512 193024 (eval% found 512 385025 0x23503a01580d41511670710370054073810409006a000010810020e038838019a0ca02382a80c80a2) (by decide +kernel))
    (certifiedScan gaps 193024 193536 (eval% found 512 386049 0x1ac18ed0700001701c804602c812409a0f7030013d69a0c903268ec11e062056bb1c19604502c23ac0820ae) (by decide +kernel))) (join
    (certifiedScan gaps 193536 194048 (eval% found 512 387073 0x2502fc1cc2d602a01ac0a407608881bc0980461b802285701d406981401d604d03183e40840001078254086046) (by decide +kernel))
    (certifiedScan gaps 194048 194560 (eval% found 512 388097 0x2415fc18010f0e681a818611a043847409a05703ba1c432409302602801aa32e05684fc0cc17005d0bac0b23a0) (by decide +kernel)))) (join (join
    (certifiedScan gaps 194560 195072 (eval% found 512 389121 0x8e05606781d01241c505481205ae08004501a008606c23b81e808e04a) (by decide +kernel))
    (certifiedScan gaps 195072 195584 (eval% found 512 390145 0x1e604602a069814c0590d58204134059a4e81100e40520210178088139) (by decide +kernel))) (join
    (certifiedScan gaps 195584 196096 (eval% found 512 391169 0x13b004b09a01581c605002702c426010302101d009d76e063800008a08f05683d815638103b0131860238) (by decide +kernel))
    (certifiedScan gaps 196096 196608 (eval% found 512 392193 0x2dc1de064022019c0ac00002d0dd00de04103003540000ae05901d00860840ce05840ac3d102a83bc00007c03b01200d5980) (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block245760 : Covers gaps 245760 254601 :=
  (join (join (join (join (join
    (certifiedScan gaps 245760 246272 (eval% found 512 491521 0x2bc0f437e0de0154112044a2c84202c204e022811c08d6c6042816c34608b02181a07ba04203c016010a041) (by decide +kernel))
    (certifiedScan gaps 246272 246784 (eval% found 512 492545 0xe804702301900b6042025838409417802081ac10c20c11487081500a4) (by decide +kernel))) (join
    (certifiedScan gaps 246784 247296 (eval% found 512 493569 0x19f05883d40aa054035811c202063049b1bcaae0420cf82280ee05606aa6ec2d408326881440e804902e05a408807a) (by decide +kernel))
    (certifiedScan gaps 247296 247808 (eval% found 512 494593 0x2b008605a02d81540a0073065835414609d0498738caa1bc0f189a452000002c011c1dc0c4) (by decide +kernel)))) (join (join
    (certifiedScan gaps 247808 248320 (eval% found 512 495617 0x6ba12708e81300b607702d010c09a05a29c81c008e12a032011408209a04385ac0e75d71a4018c09c0a8) (by decide +kernel))
    (certifiedScan gaps 248320 248832 (eval% found 512 496641 0x12c001a1855b018c0bc042025816808c11002f84803ac0b205a01240dc058) (by decide +kernel))) (join
    (certifiedScan gaps 248832 249344 (eval% found 512 497665 0x19b044814c0ee0b4098017c23207d1a0010c0f661302d019c0d404e05c016408604b) (by decide +kernel))
    (certifiedScan gaps 249344 249856 (eval% found 512 498689 0xd61d8297e1781a208212703500d205704e0b8408c0a703c83f400008805781e81582d8038027808a082) (by decide +kernel))))) (join (join (join
    (certifiedScan gaps 249856 250368 (eval% found 512 499713 0x3df81a40a007e0ae013c1ae044065010808e06b11313905b617208b020012c06f) (by decide +kernel))
    (certifiedScan gaps 250368 250880 (eval% found 512 500737 0x5402101d80a437603901c00b204602203c008a05b00001641821d6031a9ac27810a4fb02f8420089) (by decide +kernel))) (join
    (certifiedScan gaps 250880 251392 (eval% found 512 501761 0x1900f40cf000000009205a029b5e00fe04e028015285e2b8025021408875e039a5bc1e006a0510464094043) (by decide +kernel))
    (certifiedScan gaps 251392 251904 (eval% found 512 502785 0x28a05a02a08e80a007918005b00e40b802f8170ede059028800010e08202601042cc059) (by decide +kernel)))) (join (join
    (certifiedScan gaps 251904 252416 (eval% found 512 503809 0x22c0b111280001a607a042812409c04502401d80b604b03c021816827805d07dc13a07003001441e20bc) (by decide +kernel))
    (certifiedScan gaps 252416 252928 (eval% found 512 504833 0x10c0b9023a4fc0001fb028015c23804228d822008804103c83140869401518c3830e063) (by decide +kernel))) (join
    (certifiedScan gaps 252928 253440 (eval% found 512 505857 0x1e03be07981cc2de04f0211bcc0c007602d010c12408408081180c69a708d8118114066034823c23a0a5) (by decide +kernel))
    (certifiedScan gaps 253440 253952 (eval% found 512 506881 0x20c248091028100c17005e03d8c2000005c03b01cc0a207804581c81f6085043825408c1190cb01c422e21a026961038271802484a40dc048) (by decide +kernel)))))) (join
    (certifiedScan gaps 253952 254464 (eval% found 512 507905 0x4502b015471404b23c01105381050650a8408a0a90278104274160054815c098c2e052811c0ac04607481f008606e0208118924073) (by decide +kernel))
    (certifiedScan gaps 254464 254601 (eval% found 137 508929 0x92075017c5fa000) (by decide +kernel))))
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

theorem between_cubes (k n u : ℕ)
    (h : u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3)
    (z : ℕ) : k*2^n ≠ z^3 := by
  intro he
  let t := 2^(n/3)
  have ht : 0 < t := by unfold t; positivity
  have he' : t^3*(k*2^(n%3)) = z^3 := by
    rw [← he]
    unfold t
    rw [← pow_mul, mul_left_comm, ← pow_add, Nat.div_add_mod' n 3]
  obtain ⟨w, hw⟩ := (Nat.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp
    (show t^3 ∣ z^3 from ⟨_, he'.symm⟩)
  rw [hw, mul_pow] at he'
  rw [Nat.mul_left_cancel (by positivity) he', Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0),
      Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)] at h
  omega

theorem root_one (j t u : ℕ) (ht : 0 < t)
    (he : u^2 = 2^(j+2)*t+1) (h : 4*u < 2^(j+2)) : False := by
  rw [pow_add] at he h
  have hu : u % 2 = 1 := by
    have e := congrArg (· % 2) he
    rw [Nat.pow_mod] at e
    have : 2^j*2^2*t = 4*(2^j*t) := by ring
    rw [this] at e
    by_contra hn
    rw [show u%2 = 0 by omega] at e
    norm_num at e
    omega
  obtain ⟨w, hw⟩ := Nat.odd_iff.mpr hu
  have hw' : w*(w+1) = 2^j*t := by
    rw [hw] at he
    nlinarith only [he]
  have hw0 : 0 < w := by
    by_contra! hn
    rw [show w=0 by omega, zero_mul] at hw'
    exact (by positivity : 0 < 2^j*t).ne hw'
  have hd : 2^j ∣ w*(w+1) := ⟨_, hw'⟩
  by_cases hodd : w%2 = 1
  · have hc := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)).pow_left j
    have := Nat.le_of_dvd (Nat.succ_pos _) (hc.dvd_of_dvd_mul_left hd)
    omega
  · have hc := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr
      (show (w+1)%2=1 by omega))).pow_left j
    have := Nat.le_of_dvd hw0 (hc.dvd_of_dvd_mul_right hd)
    omega

end RieselBatch

namespace RieselBatch

theorem cube_square (a b d j : ℕ) (ha : 0 < a) (hb : 0 < b)
    (he : a^2 = 2^(j+2)*d+b) (he' : d^2 = b^3)
    (hs : 4*a < 2^(j+2)) : False := by
  have hd : b^2 ∣ d^2 := he' ▸ pow_dvd_pow b (by decide : 2 ≤ 3)
  obtain ⟨t, rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd
  rw [mul_pow, pow_succ b 2] at he'
  have ht := Nat.mul_left_cancel (by positivity) he'
  have htp : 0 < t := Nat.pos_of_ne_zero (by intro hz; rw [hz] at ht; simp at ht; omega)
  rw [← ht] at he
  have hau : a^2 = t^2*(2^(j+2)*t+1) := by rw [he]; ring
  obtain ⟨u, rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show t^2 ∣ a^2 from ⟨_, hau⟩)
  rw [mul_pow] at hau
  have := Nat.mul_le_mul_right u htp
  exact root_one j t u htp (Nat.mul_left_cancel (by positivity) hau) (by omega)

theorem small_mod (F U k a b d : ℕ) (hU : U ∣ F)
    (hC : k*U = a*b+d) (hb : 0 < b)
    (he : F*d = a^2+b ∨ a^2 = F*d+b)
    (hd2 : 2*d^2 < U) (hb3 : 2*b^3 < U) :
    a^2 = F*d+b ∧ d^2 = b^3 := by
  have e : (a*b)^2 ≡ d^2 [MOD U] := by
    have hz : k*U ≡ 0 [MOD U] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
    have hh := (hz.pow 2).add (Nat.ModEq.refl (n := U) (d^2))
    rw [show (k*U)^2+d^2 = (a*b)^2+k*U*(2*d) by rw [hC]; ring,
        show (0:ℕ)^2+d^2 = d^2+0*(2*d) by ring] at hh
    exact Nat.ModEq.add_right_cancel (hz.mul_right _) hh
  rw [mul_pow] at e
  have hz : F*d*b^2 ≡ 0 [MOD U] := Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hU _) _)
  rcases he with hp|hn
  · rw [hp, add_mul, ← pow_succ' b 2] at hz
    have hdv := Nat.modEq_zero_iff_dvd.mp ((e.symm.add_right _).trans hz)
    have hp3 : 0 < b^3 := by positivity
    have := Nat.le_of_dvd (by omega : 0 < d^2+b^3) hdv
    omega
  · refine ⟨hn, ?_⟩
    rw [hn, add_mul, ← pow_succ' b 2] at e
    have hh := (hz.symm.add_right (b^3)).trans e
    rw [zero_add] at hh
    exact hh.symm.eq_of_lt_of_lt (by omega) (by omega)

end RieselBatch

namespace RieselBatch

theorem digit_bounds (F U C k a b d : ℕ)
    (hU : 0 < U) (hC : C = k*U) (hα : 4*k*C < F) (hβ : 64*k*C^3 < F^2)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hab : C = a*b+d)
    (he : F*d = a^2+b ∨ a^2 = F*d+b) :
    2*d^2 < U ∧ 2*b^3 < U := by
  have hak := Nat.mul_le_mul_right b ha
  have hbk := Nat.mul_le_mul_left a hb
  have hc : 0 < C := by omega
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro hz; rw [hz,zero_mul] at hC; omega)
  have h4 := Nat.mul_le_mul_right C hk
  have h : 4*C < F := by nlinarith only [h4,hα]
  have hb' : b ≤ C^2 := by nlinarith only [show b ≤ C by omega,hc]
  have ha' : a^2 ≤ C^2 := Nat.pow_le_pow_left (by omega) _
  have hd' : F*d ≤ 2*C^2 := by omega
  have hf : 0 < F := by omega
  have hh : F ≤ 2*a^2 := by
    have := Nat.mul_le_mul_left F hd
    omega
  have hb2 : F*b^2 ≤ 2*C^2 := calc
    _ ≤ (2*a^2)*b^2 := Nat.mul_le_mul_right _ hh
    _ = 2*(a*b)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := F^2)
    calc
      _ = 2*(F*d)^2 := by ring
      _ ≤ 2*(2*C^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd' _)
      _ = 8*k*C^3*U := by rw [hC]; ring
      _ < _ := Nat.mul_lt_mul_of_pos_right (by nlinarith only [hβ]) hU
  · apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    apply Nat.lt_of_mul_lt_mul_left (a := F^3)
    calc
      _ = 4*(F*b^2)^3 := by ring
      _ ≤ 4*(2*C^2)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb2 _)
      _ = (8*k*C^3)*(4*k*C)*U^2 := by rw [hC]; ring
      _ < _ := by
        apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
        rw [pow_succ F 2]
        exact Nat.mul_lt_mul_of_lt_of_le (by nlinarith only [hβ]) hα.le (by positivity)

end RieselBatch

namespace RieselBatch

theorem second_digit (m F p q C a x : ℕ) (hf : 2 < F^2)
    (hpq : p ≤ q) (he : m = p*q) (hmod : (m+1)%3 = 2)
    (hm : m+1 = F^3*C) (hx : x ≤ p+2) (har : p*x+1 = (F*a)^2) :
    ∃ b, 0 < b ∧ F*C = a^2+b*p := by
  have hd : F^2 ∣ m+1 := by rw [hm]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _
  have hcp : Nat.Coprime (F^2) p :=
    Nat.Coprime.of_dvd_left hd (Nat.Coprime.of_dvd_right
      (show p ∣ m by rw [he]; exact dvd_mul_right _ _)
      (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left m)))
  have eq : p*q+1 ≡ p*x+1 [MOD F^2] := by
    rw [← he, har]
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans
      (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd (dvd_mul_right _ _) 2)).symm
  have hw := Nat.ModEq.cancel_left_of_coprime hcp
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) eq)
  have hlt : x < q := by
    by_contra! h
    have hxq : q = x := by
      by_contra hn
      have := Nat.le_of_dvd (show 0 < x-q by omega) hw.dvd'
      omega
    rw [he, hxq, har] at hmod
    exact nonsq3 _ hmod
  obtain ⟨b, hb⟩ := hw.symm.dvd'
  have hb0 : 0 < b := by
    by_contra! hz
    rw [show b=0 by omega, mul_zero] at hb
    omega
  refine ⟨b, hb0, Nat.mul_left_cancel (show 0 < F^2 by omega) ?_⟩
  calc
    _ = F^3*C := by ring
    _ = p*(x+F^2*b)+1 := by rw [← hm,he,show x+F^2*b = q by omega]
    _ = (p*x+1)+F^2*(b*p) := by ring
    _ = _ := by rw [har]; ring

theorem split_digits (F C p a b : ℕ) (hp : 1 < p)
    (hf : 4*C < F) (h : F*a = p+1 ∨ F*a = p-1)
    (hb : 0 < b) (he : F*C = a^2+b*p) :
    0 < a ∧ ∃ d, C = a*b+d ∧ (F*d = a^2+b ∨ a^2 = F*d+b) := by
  have ha : 0 < a := by
    by_contra! hz
    rw [show a=0 by omega,mul_zero] at h
    omega
  have hh : F ≤ p+1 := by
    have := Nat.mul_le_mul_left F ha
    omega
  have hb' : b ≤ 2*C := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < F by omega)
    calc
      _ ≤ (2*p)*b := Nat.mul_le_mul_right _ (by omega)
      _ = 2*(b*p) := by ring
      _ ≤ 2*(F*C) := by omega
      _ = _ := by ring
  have hab : a*b < C+1 := by
    apply Nat.lt_of_mul_lt_mul_left (a := F)
    calc
      _ = b*(F*a) := by ring
      _ ≤ b*(p+1) := Nat.mul_le_mul_left _ (by omega)
      _ < _ := by rw [mul_add, mul_add F C, mul_one, mul_one]; omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show a*b ≤ C by omega)
  refine ⟨ha,d,hd,?_⟩
  rw [hd, mul_add, ← mul_assoc, mul_comm (F*a)] at he
  rcases h with h|h
  · rw [h, mul_add, mul_one] at he
    exact .inr (by omega)
  · have hp' : p = F*a+1 := by omega
    rw [hp', mul_add, mul_one] at he
    exact .inl (by omega)

end RieselBatch

namespace RieselBatch

theorem fourth_prohibit (m j F C U k p q a : ℕ)
    (hF : F = 2^(j+2)) (hu : 0 < U) (huF : U ∣ F)
    (hk : 0 < k) (hC : C = k*U)
    (hα : 4*k*C < F) (hβ : 64*k*C^3 < F^2)
    (hp : 1 < p) (hpq : p ≤ q) (he : m = p*q) (hmod : (m+1)%3 = 2)
    (hnc : ∀ z : ℕ, m+1 ≠ z^3) (hm : m+1 = F^3*C)
    (h : F*a = p+1 ∨ F*a = p-1) : False := by
  have hc : 0 < C := by rw [hC]; positivity
  have hf : 4*C < F := by
    have := Nat.mul_le_mul_right C (Nat.mul_le_mul_left 4 hk)
    omega
  have hf' : 2 < F^2 := by nlinarith only [hc,hf]
  have digit : ∃ b, 0 < b ∧ F*C = a^2+b*p := by
    rcases h with h|h
    · apply second_digit m F p q C a (p+2) hf' hpq he hmod hm (le_refl _)
      rw [h]; ring
    · apply second_digit m F p q C a (p-2) hf' hpq he hmod hm (by omega)
      obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 2 ≤ p from hp)
      rw [h,hx, Nat.add_sub_cancel_left, show 2+x-1=x+1 by omega]
      ring
  obtain ⟨b,hb,he'⟩ := digit
  obtain ⟨ha,d,hab,hs⟩ := split_digits F C p a b hp hf h hb he'
  have hd : 0 < d := by
    by_contra! hn
    rw [show d=0 by omega, mul_zero] at hs
    have hb' : b = a^2 := by omega
    apply hnc (F*a)
    rw [hm,hab,show d=0 by omega,hb']
    ring
  have ⟨hd2,hb3⟩ := digit_bounds F U C k a b d hu hC hα hβ ha hb hd hab hs
  have ⟨heq,heq'⟩ := small_mod F U k a b d huF (hC.symm.trans hab) hb hs hd2 hb3
  have hle := Nat.mul_le_mul_left a hb
  rw [hF] at heq hf
  exact cube_square a b d j ha hb heq heq' (by omega)

end RieselBatch

namespace RieselBatch

theorem fourth_prime (m s j U k : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1)
    (hmod : (m+1)%3 = 2) (hnc : ∀ z : ℕ, m+1 ≠ z^3)
    (hu : 0 < U) (huF : U ∣ 2^(j+2)) (hk : 0 < k)
    (hα : 4*k*(k*U) < 2^(j+2)) (hβ : 64*k*(k*U)^3 < (2^(j+2))^2)
    (hM : m+1 = (2^(j+2))^3*(k*U)) (ht : loop m s j = 0) : m.Prime := by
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
  obtain ⟨a, ha⟩ := he
  exact fourth_prohibit m j _ _ U k p q a rfl hu huF hk rfl hα hβ hpp hpq
    hmq.symm hmod hnc hM ha

def shortDepth (n : ℕ) := 3*n/11+7

theorem size_bounds (k u r : ℕ) (hk : k < 509203)
    (hu : 40+u < r) (hr : 82+3*u < 2*r) :
    4*k*(k*2^u) < 2^r ∧ 64*k*(k*2^u)^3 < (2^r)^2 := by
  have hk' : k ≤ 2^19 := by omega
  constructor
  · calc
      _ ≤ 4*2^19*(2^19*2^u) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hk') (Nat.mul_le_mul_right _ hk')
      _ = 2^(40+u) := by rw [pow_add]; ring
      _ < _ := Nat.pow_lt_pow_right (by decide) hu
  · calc
      _ ≤ 64*2^19*(2^19*2^u)^3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hk')
          (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hk') _)
      _ = 2^(82+3*u) := by rw [pow_add, pow_mul' _ 3 u]; ring
      _ < 2^(2*r) := Nat.pow_lt_pow_right (by decide) hr
      _ = _ := by rw [pow_mul']

end RieselBatch

namespace RieselBatch

theorem fourth_ok (k n s u : ℕ) (hk : 1 ≤ k ∧ k < 509203) (hn : 200 ≤ n)
    (hr : (k*2^(n%2))%3 = 2)
    (hnc : u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3)
    (h : fast k n s (shortDepth n) = 0) : Success k := by
  let r := shortDepth n + 2
  let v := n-3*r
  have hv : v+3*r = n := by unfold v r shortDepth; omega
  have hα : 40+v < r := by unfold v r shortDepth; omega
  have hβ : 82+3*v < 2*r := by unfold v r shortDepth; omega
  have ⟨h₁,h₂⟩ := size_bounds k v r hk.2 hα hβ
  have h2 : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by omega)
  have hm := Nat.mul_le_mul_right (2^n) hk.1
  have h3 : 3 ≤ k*2^n := by omega
  rw [fast_eq _ _ _ _ h3] at h
  refine ⟨n, by omega, fourth_prime _ _ _ (2^v) k (by omega) ?_ ?_ ?_
    (by positivity) (pow_dvd_pow _ (show v ≤ r by omega)) hk.1 h₁ h₂ ?_ h⟩
  · have he : 2 ∣ k*2^n :=
      dvd_mul_of_dvd_right (dvd_pow_self _ (show n ≠ 0 by omega)) _
    omega
  · rw [Nat.sub_add_cancel (by omega), mod_three, hr]
  · rw [Nat.sub_add_cancel (by omega)]
    exact between_cubes k n u hnc
  · rw [Nat.sub_add_cancel (by omega), mul_comm _ (k*2^v), mul_assoc, ← pow_mul,
      ← pow_add, show v+(shortDepth n+2)*3 = n by change v+r*3=n; omega]

end RieselBatch

namespace RieselBatch

def Reach (k n j y : ℕ) : Prop := ∃ s, fast k n s j = y

theorem reach_start {k n y} : Reach k n 0 y := ⟨y, rfl⟩

theorem reach_append {k n j y B l i}
    (h : Reach k n j y) (hc : Chain k n B l i) (hy : atIndex l 0 = y) :
    Reach k n (j+i*B) (atIndex l i) := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s,by rw [fast_add,hs,← hy]; exact hc⟩

theorem reach_end (k n u j y : ℕ) (h : Reach k n j y)
    (e : (1 ≤ k ∧ k < 509203) ∧ 200 ≤ n ∧ (k*2^(n%2))%3 = 2 ∧
         (u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3) ∧ j ≤ shortDepth n ∧
         wide k n y (shortDepth n-j) = 0) : Success k := by
  obtain ⟨s,hs⟩ := h
  have hpow : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by have := e.2.1; omega)
  have hm := Nat.mul_le_mul_right (2^n) e.1.1
  apply fourth_ok k n s u e.1 e.2.1 e.2.2.1 e.2.2.2.1
  rw [← Nat.add_sub_of_le e.2.2.2.2.1, fast_add, hs, ← wide_eq _ _ _ _ (by omega)]
  exact e.2.2.2.2.2

def later (k n y : ℕ) :=
  advance k n ((1 <<< n)-1) ((k <<< n)-1) (depth n-shortDepth n) y

end RieselBatch

namespace RieselBatch

theorem spare (X c i j : ℕ) (hc : c < X) (hij : i < j) : c*X^i < X^j := by
  have h : 0 < X := by omega
  calc
    _ < X*X^i := Nat.mul_lt_mul_of_pos_right hc (by positivity)
    _ = X^(i+1) := (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right h hij

theorem fifth_bounds (X K a b d : ℕ) (hx : 1024 ≤ X) (hk : K ≤ X^2)
    (ha : 0 < a) (hd : 0 < d)
    (hc : K*X^237 = a*b+d)
    (hs : X^321*d = a^2+b ∨ a^2 = X^321*d+b) :
    d*b^2 ≤ 2*X^157 ∧ 2*b^3 < X^237 := by
  have hx0 : 0 < X := by omega
  have h : a*b+d ≤ X^239 := by
    rw [← hc, show X^239=X^2*X^237 by ring]
    exact Nat.mul_le_mul_right _ hk
  have : b ≤ X^239 := by have := Nat.mul_le_mul_right b ha; omega
  have hh : X^321*d ≤ 2*a^2 := by
    have := spare X 2 239 321 (by omega) (by decide)
    have := Nat.mul_le_mul_left (X^321) hd
    omega
  have hdb : d*b^2 ≤ 2*X^157 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < X^321)
    calc
      _ = X^321*d*b^2 := by ring
      _ ≤ 2*a^2*b^2 := Nat.mul_le_mul_right _ hh
      _ = 2*(a*b)^2 := by ring
      _ ≤ 2*(X^239)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring
  refine ⟨hdb, (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp ?_⟩
  have hb : b^2 ≤ 2*X^157 := by
    have := Nat.mul_le_mul_right (b^2) hd
    omega
  calc
    _ = 4*(b^2)^3 := by ring
    _ ≤ 4*(2*X^157)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
    _ = 32*X^471 := by ring
    _ < X^474 := spare _ _ _ _ (by omega) (by decide)
    _ = _ := by ring

theorem fifth_product (X b d E : ℕ) (hx : 1024 ≤ X) (hd : X^237 ≤ 2*d^2)
    (h : d*b^2 ≤ 2*X^157) (he : X^237*E ≤ 2*d^2) :
    b ≤ X^20 ∧ E*b^4 ≤ 8*X^77 := by
  have hxp : 0 < X := by omega
  have aux (z : ℕ) (hz : X^237*z ≤ 2*d^2) : z*b^4 ≤ 8*X^77 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < X^237)
    calc
      _ = X^237*z*b^4 := by ring
      _ ≤ 2*d^2*b^4 := Nat.mul_le_mul_right _ hz
      _ = 2*(d*b^2)^2 := by ring
      _ ≤ 2*(2*X^157)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
      _ = _ := by ring
  refine ⟨(Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp ?_, aux E he⟩
  rw [← pow_mul]
  simpa only [one_mul] using (aux 1 (by simpa)).trans
    (spare X 8 77 (20*4) (by omega) (by decide)).le

end RieselBatch

namespace RieselBatch

def SignedCong (U a b : ℕ) : Prop := a+b ≡ 0 [MOD U] ∨ a ≡ b [MOD U]

theorem tiny_cong {U a b : ℕ} (h : SignedCong U a b) (ha : 0 < a)
    (hs : a+b < U) : a = b := by
  rcases h with h|h
  · have := Nat.le_of_dvd (show 0<a+b by omega) (Nat.modEq_zero_iff_dvd.mp h)
    omega
  · exact h.eq_of_lt_of_lt (by omega) (by omega)

theorem fifth_cong (T U K a b d : ℕ)
    (hc : K*U = a*b+d) (h : T*U*d = a^2+b ∨ a^2 = T*U*d+b)
    (hd : b^3 < d^2) :
    ∃ E, 0 < E ∧ U*E ≤ 2*d^2 ∧ SignedCong U (E^2) ((2*K+T*b^2)^2*b^3) := by
  let G := 2*K+T*b^2
  have he : U*(G*d) = U*(K^2*U)+d^2+b^3 ∨ U*(G*d)+b^3 = U*(K^2*U)+d^2 := by
    have h1 : U*(G*d) = 2*(K*U)*d+(T*U*d)*b^2 := by unfold G; ring
    rw [h1,show U*(K^2*U)=(K*U)^2 by ring,hc]
    rcases h with h|h
    · left; rw [h]; ring
    · right
      rw [add_assoc, show T*U*d*b^2+b^3=(T*U*d+b)*b^2 by ring, ← h]
      ring
  have hlt : K^2*U < G*d := Nat.lt_of_mul_lt_mul_left (a:=U) (by omega)
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_le hlt.le
  rw [hE, mul_add U (K^2*U)] at he
  refine ⟨E, by omega, by omega, ?_⟩
  have hz : K^2*U ≡ 0 [MOD U] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have hG : E^2 ≡ G^2*d^2 [MOD U] := by
    rw [← mul_pow, hE]
    simpa using (hz.symm.add_right E).pow 2
  have h0 : U*E ≡ 0 [MOD U] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  rcases he with he|he
  · rw [show U*E = d^2+b^3 by omega] at h0
    left
    have hp := h0.mul_left (G^2)
    rw [mul_add, mul_zero] at hp
    exact (hG.add_right _).trans hp
  · right
    have eq : d^2 ≡ b^3 [MOD U] := by
      rw [show d^2=U*E+b^3 by omega]
      simpa using h0.add_right (b^3)
    exact hG.trans (eq.mul_left _)

end RieselBatch

namespace RieselBatch

theorem fifth_small (X K b E : ℕ) (hx : 1024 ≤ X) (hk : K ≤ X^2)
    (hb : 0 < b) (he : 0 < E)
    (hp : E*b^4 ≤ 8*X^77)
    (hc : SignedCong (X^237) (E^2) ((2*K+X^84*b^2)^2*b^3))
    (hs : b ≤ X^9) : False := by
  have hx0 : 0 < X := by omega
  have h2 := Nat.pow_le_pow_right hx0 (by decide : 2 ≤ 84)
  have hb2 : 0 < b^2 := by positivity
  have ht := Nat.mul_le_mul_left (X^84) hb2
  have hG : 2*K+X^84*b^2 ≤ 3*X^84*b^2 := by rw [mul_assoc]; omega
  have hE : E < X^84 := by
    have := Nat.mul_le_mul_left E (show 0 < b^4 by positivity)
    have := spare X 8 77 84 (by omega) (by decide)
    omega
  have hlt : E^2 < (2*K+X^84*b^2)^2*b^3 := by
    apply Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left (show E<2*K+X^84*b^2 by omega)
      (by decide : 2 ≠ 0))
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hsum : 2*((2*K+X^84*b^2)^2*b^3) < X^237 := calc
    _ ≤ 2*((3*X^84*b^2)^2*b^3) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hG _))
    _ = 18*X^168*b^7 := by ring
    _ ≤ 18*X^168*(X^9)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
    _ = 18*X^231 := by ring
    _ < _ := spare _ _ _ _ (by omega) (by decide)
  exact hlt.ne (tiny_cong hc (by positivity) (by omega))

theorem reduce_cong (T U K b E : ℕ) (ht : T ∣ U)
    (hc : SignedCong U (E^2) ((2*K+T*b^2)^2*b^3))
    (he : 0 < E) (h : E^2+(2*K)^2*b^3 < T)
    (hd : U ∣ T^3) : U ∣ 16*K^2*T*b^5 := by
  have hz : T*b^2 ≡ 0 [MOD T] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have hm : (2*K+T*b^2)^2*b^3 ≡ (2*K)^2*b^3 [MOD T] := by
    simpa using ((hz.add_left (2*K)).pow 2).mul_right (b^3)
  have h0 : 0 < E^2 := by positivity
  have h1 : E^2 ≡ (2*K+T*b^2)^2*b^3 [MOD U] := by
    rcases hc with hc|hc
    · have aux := (hm.symm.add_left (E^2)).trans (hc.of_dvd ht)
      have := Nat.le_of_dvd (show 0 < E^2+(2*K)^2*b^3 by omega)
        (Nat.modEq_zero_iff_dvd.mp aux)
      omega
    · exact hc
  have heq := ((h1.of_dvd ht).trans hm).eq_of_lt_of_lt (by omega) (by omega)
  rw [heq,show (2*K+T*b^2)^2*b^3 =
      (2*K)^2*b^3+T*(4*K+T*b^2)*b^5 by ring] at h1
  have ha : U ∣ T*(4*K+T*b^2)*b^5 := by
    simpa only [Nat.add_sub_cancel_left] using h1.dvd'
  have hb := dvd_mul_of_dvd_right ha (4*K)
  have hc' := dvd_mul_of_dvd_right ha (T*b^2)
  rw [show 4*K*(T*(4*K+T*b^2)*b^5) = 16*K^2*T*b^5 + 4*K*T^2*b^7 by ring] at hb
  rw [show T*b^2*(T*(4*K+T*b^2)*b^5) = 4*K*T^2*b^7+T^3*b^9 by ring] at hc'
  exact (Nat.dvd_add_iff_left ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hd _)).mpr hc')).mpr hb

end RieselBatch

namespace RieselBatch

theorem fifth_large (X K b E : ℕ) (hx : 1024 ≤ X) (hk0 : 0 < K) (hk : K ≤ X^2)
    (hb : 0 < b) (he : 0 < E) (hb' : b ≤ X^20)
    (hp : E*b^4 ≤ 8*X^77)
    (hc : SignedCong (X^237) (E^2) ((2*K+X^84*b^2)^2*b^3))
    (hs : X^9 < b) : False := by
  have hx0 : 0 < X := by omega
  have hE : E ≤ 8*X^41 := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (X^9)^4)
    rw [show 8*X^41*(X^9)^4 = 8*X^77 by ring]
    exact (Nat.mul_le_mul_left E (Nat.pow_le_pow_left hs.le _)).trans hp
  have hl : E^2+(2*K)^2*b^3 < X^84 := calc
    _ ≤ (8*X^41)^2+(2*X^2)^2*(X^20)^3 :=
      Nat.add_le_add (Nat.pow_le_pow_left hE _) (Nat.mul_le_mul
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hk) _) (Nat.pow_le_pow_left hb' _))
    _ = 64*X^82+4*X^64 := by ring
    _ ≤ 68*X^82 := by have := Nat.pow_le_pow_right hx0 (by decide : 64 ≤ 82); omega
    _ < _ := spare _ _ _ _ (by omega) (by decide)
  have hh := reduce_cong (X^84) (X^237) K b E (pow_dvd_pow _ (by decide)) hc he hl
    (by rw [← pow_mul]; exact pow_dvd_pow _ (by decide))
  apply (Nat.le_of_dvd (by positivity) hh).not_gt
  calc
    _ ≤ 16*(X^2)^2*X^84*(X^20)^5 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left hk _))) (Nat.pow_le_pow_left hb' _)
    _ = 16*X^188 := by ring
    _ < _ := spare _ _ _ _ (by omega) (by decide)

end RieselBatch

namespace RieselBatch

theorem factor_digits (m F C p q a : ℕ) (hc : 0 < C) (hf : 4*C < F)
    (hp : 1 < p) (hpq : p ≤ q) (he : m = p*q) (hmod : (m+1)%3 = 2)
    (hnc : ∀ z : ℕ, m+1 ≠ z^3) (hm : m+1 = F^3*C)
    (h : F*a = p+1 ∨ F*a = p-1) :
    ∃ b d, 0<a ∧ 0<b ∧ 0<d ∧ C=a*b+d ∧ (F*d=a^2+b ∨ a^2=F*d+b) := by
  have hf' : 2 < F^2 := by nlinarith only [hc,hf]
  have digit : ∃ b, 0 < b ∧ F*C = a^2+b*p := by
    rcases h with h|h
    · apply second_digit m F p q C a (p+2) hf' hpq he hmod hm (le_refl _)
      rw [h]; ring
    · apply second_digit m F p q C a (p-2) hf' hpq he hmod hm (by omega)
      obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 2 ≤ p from hp)
      rw [h,hx, Nat.add_sub_cancel_left, show 2+x-1=x+1 by omega]
      ring
  obtain ⟨b,hb,he'⟩ := digit
  obtain ⟨ha,d,hab,hs⟩ := split_digits F C p a b hp hf h hb he'
  have hd : 0 < d := by
    by_contra! hn
    rw [show d=0 by omega, mul_zero] at hs
    have hb' : b = a^2 := by omega
    apply hnc (F*a)
    rw [hm,hab,show d=0 by omega,hb']
    ring
  exact ⟨b,d,ha,hb,hd,hab,hs⟩

theorem trace_factor (m s j : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1)
    (ht : loop m s j = 0) (hn : ¬m.Prime) :
    ∃ p q a, 1 < p ∧ p ≤ q ∧ m = p*q ∧ (2^(j+2)*a=p+1 ∨ 2^(j+2)*a=p-1) := by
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
  obtain ⟨a, ha⟩ := he
  exact ⟨p,q,a,hpp,hpq,hmq.symm,ha⟩

end RieselBatch

namespace RieselBatch

theorem fifth_prime (m s j X K : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1)
    (hmod : (m+1)%3 = 2) (hnc : ∀ z : ℕ, m+1 ≠ z^3)
    (hx : 1024 ≤ X) (hk0 : 0 < K) (hk : K ≤ X^2)
    (hf : X^321 = 2^(j+2)) (hM : m+1 = (X^321)^3*(K*X^237))
    (ht : loop m s j = 0) : m.Prime := by
  by_contra hn
  obtain ⟨p,q,a,hp,hpq,hmq,h⟩ := trace_factor m s j hm ho ht hn
  rw [← hf] at h
  have hx0 : 0 < X := by omega
  have h4 : 4*(K*X^237) < X^321 := calc
    _ ≤ 4*(X^2*X^237) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk)
    _ = 4*X^239 := by ring
    _ < _ := spare _ _ _ _ (by omega) (by decide)
  obtain ⟨b,d,ha,hb,hd,hc,hs⟩ := factor_digits _ _ _ _ _ _ (by positivity) h4
    hp hpq hmq hmod hnc hM h
  obtain ⟨hdb,hb3⟩ := fifth_bounds X K a b d hx hk ha hd hc hs
  by_cases hd2 : 2*d^2 < X^237
  · obtain ⟨he,he'⟩ := small_mod (X^321) (X^237) K a b d
      (pow_dvd_pow _ (by decide)) hc hb hs hd2 hb3
    rw [hf] at he h4
    have := Nat.mul_le_mul_left a hb
    exact cube_square a b d j ha hb he he' (by omega)
  · rw [show X^321=X^84*X^237 by ring] at hs
    obtain ⟨E,he,he',hcong⟩ := fifth_cong (X^84) (X^237) K a b d hc hs (by omega)
    obtain ⟨hb',hp'⟩ := fifth_product X b d E hx (by omega) hdb he'
    rcases le_or_gt b (X^9) with hb9|hb9
    · exact fifth_small X K b E hx hk hb he hp' hcong hb9
    · exact fifth_large X K b E hx hk0 hk hb he hb' hp' hcong hb9

end RieselBatch

namespace RieselBatch

def finalDepth (n : ℕ) := 321*(n/1200)-2

theorem fifth_ok (k n s u : ℕ) (hk : 1 ≤ k ∧ k < 509203) (hn : 732000 ≤ n)
    (hr : (k*2^(n%2))%3 = 2)
    (hnc : u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3)
    (h : fast k n s (finalDepth n) = 0) : Success k := by
  let X := 2^(n/1200)
  let K := k*2^(n%1200)
  have hx : 1024 ≤ X := Nat.pow_le_pow_right (by decide : 0 < 2) (show 10 ≤ n/1200 by omega)
  have hk0 := hk.1
  have hk' : K ≤ X^2 := calc
    _ ≤ 2^19*2^(n%1200) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by
      unfold X
      rw [← pow_add, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  have hf : X^321 = 2^(finalDepth n+2) := by
    unfold X finalDepth
    rw [← pow_mul]
    congr 1
    omega
  have h2 : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by omega)
  have hm := Nat.mul_le_mul_right (2^n) hk.1
  have h3 : 3 ≤ k*2^n := by omega
  rw [fast_eq _ _ _ _ h3] at h
  refine ⟨n, by omega, fifth_prime _ _ _ X K (by omega) ?_ ?_ ?_ hx
    (by unfold K; positivity) hk' hf ?_ h⟩
  · have he : 2 ∣ k*2^n :=
      dvd_mul_of_dvd_right (dvd_pow_self _ (show n ≠ 0 by omega)) _
    omega
  · rw [Nat.sub_add_cancel (by omega), mod_three, hr]
  · rw [Nat.sub_add_cancel (by omega)]
    exact between_cubes k n u hnc
  · rw [Nat.sub_add_cancel (by omega),
        show (X^321)^3*(K*X^237) = K*X^1200 by ring]
    unfold K X
    rw [mul_assoc, ← pow_mul, ← pow_add, Nat.mod_add_div' n 1200]

theorem final_end (k n u j y : ℕ) (h : Reach k n j y)
    (e : (1 ≤ k ∧ k < 509203) ∧ 732000 ≤ n ∧ (k*2^(n%2))%3 = 2 ∧
         (u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3) ∧ j ≤ finalDepth n ∧
         wide k n y (finalDepth n-j) = 0) : Success k := by
  obtain ⟨s,hs⟩ := h
  have hpow : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by have := e.2.1; omega)
  have hm := Nat.mul_le_mul_right (2^n) e.1.1
  apply fifth_ok k n s u e.1 e.2.1 e.2.2.1 e.2.2.2.1
  rw [← Nat.add_sub_of_le e.2.2.2.2.1, fast_add, hs, ← wide_eq _ _ _ _ (by omega)]
  exact e.2.2.2.2.2

end RieselBatch

namespace RieselBatch

def shiftSeed (k n y : ℕ) :=
  advance k n ((1 <<< n)-1) ((k <<< n)-1) (depth n-finalDepth n) y

def suggested (k n : ℕ) :=
  let m := (k <<< n)-1
  advance k n ((1 <<< n)-1) m (n-2-finalDepth n) (ladder m 3 k 19).1

abbrev TaskRow := ℕ × ℕ × ℕ × ℕ × ℕ

def ReadyFor (r : TaskRow) : Prop :=
  let (k,n,u,j,y) := r
  Reach k n j y ∧ (1 ≤ k ∧ k < 509203) ∧ 732000 ≤ n ∧ (k*2^(n%2))%3 = 2 ∧
    (u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3) ∧ j ≤ finalDepth n

def leftSum : List TaskRow → ℕ
  | [] => 0
  | (k,n,_,j,y)::rs => wide k n y (finalDepth n-j) + leftSum rs

theorem ready_cons {k n u j y} {rs : List TaskRow}
    (h : Reach k n j y)
    (e : (1 ≤ k ∧ k < 509203) ∧ 732000 ≤ n ∧ (k*2^(n%2))%3 = 2 ∧
         (u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3) ∧ j ≤ finalDepth n)
    (hr : ∀ r ∈ rs, ReadyFor r) : ∀ r ∈ (k,n,u,j,y)::rs, ReadyFor r := by
  intro r hm
  rcases List.mem_cons.mp hm with rfl|h'
  · exact ⟨h,e⟩
  · exact hr _ h'

theorem leftSum_ok {rs : List TaskRow} (ha : ∀ r ∈ rs, ReadyFor r)
    (h : leftSum rs = 0) : ∀ k ∈ rs.map Prod.fst, Success k := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rcases r with ⟨k,n,u,j,y⟩
    rw [leftSum,Nat.add_eq_zero_iff] at h
    obtain ⟨hr,hk,hn,hm,hc,hj⟩ := ha _ (List.mem_cons_self)
    exact extend (final_end k n u j y hr ⟨hk,hn,hm,hc,hj,h.1⟩)
      (ih (fun r he => ha r (List.mem_cons_of_mem _ he)) h.2)

end RieselBatch

namespace RieselBatch

def spun (k n mask offset m z : ℕ) :=
  ((z >>> n)+k*(z &&& mask)+offset)%m

def spin (k n y : ℕ) : ℕ → ℕ
  | 0 => y
  | j+1 =>
    let x := spin k n y j
    spun k n ((1 <<< n)-1) (((k-2) <<< n)-1) ((k <<< n)-1) (x*x)

def turn (k n mask offset m : ℕ) : ℕ → ℕ → ℕ
  | 0,y => y
  | j+1,y => turn k n mask offset m j (spun k n mask offset m (y*y))

def turns (k n j y : ℕ) :=
  turn k n ((1 <<< n)-1) (((k-2) <<< n)-1) ((k <<< n)-1) j y

end RieselBatch

namespace RieselBatch

theorem spun_mod (k n m z : ℕ) (hk : 3 ≤ k) (hm : m+1=k*2^n) :
    k*spun k n ((1 <<< n)-1) (((k-2) <<< n)-1) m z + 2 ≡ k^2*z [MOD m] := by
  have h0 : k*2^n ≡ 1 [MOD m] := by rw [← hm]; simp [Nat.ModEq]
  have h1 : 0 < 2^n := by positivity
  have he : (k-2)*2^n-1+2*2^n=m := by
    have h2 := Nat.mul_le_mul_right (2^n) hk
    rw [Nat.sub_mul]; omega
  have h2 : k*((k-2)*2^n-1)+2 ≡ 0 [MOD m] := by
    have h3 : k*(2*2^n) ≡ 2 [MOD m] := by
      rw [mul_left_comm]
      simpa using h0.mul_left 2
    apply (Nat.ModEq.add_left _ h3.symm).trans
    rw [← mul_add,he]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have h3 : k*(z/2^n) ≡ k^2*(2^n*(z/2^n)) [MOD m] := by
    have hh := (h0.symm.mul_right (z/2^n)).mul_left k
    rw [one_mul] at hh
    convert hh using 1
    ring
  unfold spun
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.shiftLeft_eq,one_mul,
      Nat.and_two_pow_sub_one_eq_mod]
  refine ((Nat.mod_modEq _ _).mul_left k |>.add_right 2).trans ?_
  rw [mul_add,add_assoc, mul_add]
  apply ((h3.add (Nat.ModEq.refl _)).add h2).trans
  rw [add_zero, show k*(k*(z%2^n))=k^2*(z%2^n) by ring,← mul_add,
    add_comm, Nat.mod_add_div]

end RieselBatch

namespace RieselBatch

def scaled (k n y : ℕ) := (k*y) % ((k <<< n)-1)

theorem spin_eq (k n y j : ℕ) (hk : 3 ≤ k) :
    fast k n (scaled k n y) j = scaled k n (spin k n y j) := by
  have hp : 0 < 2^n := by positivity
  have h3 : 3 ≤ k*2^n := hk.trans (Nat.le_mul_of_pos_right _ hp)
  let m := k*2^n-1
  have hm : m+1=k*2^n := by unfold m; omega
  rw [fast_eq _ _ _ _ h3]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [loop,ih,spin]
    let x := spin k n y j
    have hz := spun_mod k n m (x*x) hk hm
    have hs : scaled k n x ≡ k*x [MOD m] := by
      unfold scaled
      rw [Nat.shiftLeft_eq]
      exact Nat.mod_modEq _ _
    have hh : scaled k n x*scaled k n x+m-2 ≡
        k*spun k n ((1 <<< n)-1) (((k-2) <<< n)-1) m (x*x) [MOD m] := by
      apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 2)
      rw [Nat.sub_add_cancel (by omega)]
      apply Nat.ModEq.trans _ hz.symm
      rw [show k^2*(x*x) = k*x*(k*x) by ring]
      exact (show _+m ≡ _ [MOD m] from by simp [Nat.ModEq]).trans (hs.mul hs)
    unfold scaled
    rw [Nat.shiftLeft_eq]
    unfold scaled at hh
    rw [Nat.shiftLeft_eq] at hh
    exact hh

end RieselBatch

namespace RieselBatch

def spinMarkers (k n B j initial : ℕ) : List ℕ :=
  let rec go : ℕ → ℕ → List ℕ
    | 0, x => [x]
    | i+1, x => x :: go i (turns k n B x)
  go j initial

def spinSeed (k n x : ℕ) :=
  turns k n (depth n-finalDepth n) ((x <<< n)%((k <<< n)-1))

def SpinChain (k n B : ℕ) (l : List ℕ) (i : ℕ) : Prop :=
  fast k n (scaled k n (atIndex l 0)) (i*B) = scaled k n (atIndex l i)

theorem spin_first {k n B l} : SpinChain k n B l 0 := by
  rw [SpinChain, Nat.zero_mul]
  rfl

theorem spin_step {k n B l i} (h : SpinChain k n B l i)
    (e : 3 ≤ k ∧ spin k n (atIndex l i) B = atIndex l (i+1)) :
    SpinChain k n B l (i+1) := by
  unfold SpinChain at *
  rw [Nat.succ_mul, fast_add, h, spin_eq _ _ _ _ e.1, e.2]

theorem spin_append {k n j y B l i}
    (h : Reach k n j (scaled k n y)) (hc : SpinChain k n B l i) (hy : atIndex l 0 = y) :
    Reach k n (j+i*B) (scaled k n (atIndex l i)) := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s,by rw [fast_add,hs,← hy]; exact hc⟩

end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
def trialSeed : ℕ := eval% chooseSeed 14347 25997 3
set_option maxHeartbeats 0 in
def trialA : List ℕ := eval% markers 14347 25997 128 30 (later 14347 25997 trialSeed)
set_option maxHeartbeats 0 in
theorem pieceA : Reach 14347 25997 3840 (atIndex trialA 30) := by
  apply reach_append (y:=atIndex trialA 0) (i:=30) (B:=128) reach_start
  · iterate 30 apply wide_step
    exact first_point
    all_goals decide +kernel
  · rfl
set_option maxHeartbeats 0 in
def trialB : List ℕ := eval% markers 14347 25997 128 25 (atIndex trialA 30)
set_option maxHeartbeats 0 in
theorem pieceB : Reach 14347 25997 7040 (atIndex trialB 25) := by
  apply reach_append (i:=25) (B:=128) pieceA
  · iterate 25 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel
set_option maxHeartbeats 0 in
theorem small_test : Success 14347 := by
  apply reach_end 14347 25997 38 _ _ pieceB
  decide +kernel
end RieselBatch

namespace RieselBatch

def canonical (k n : ℕ) :=
  let m := (k <<< n)-1
  turns k n (n-2-finalDepth n) (((ladder m 3 k 19).1 <<< n)%m)

def readWords (xs : List ℕ) : ℕ :=
  xs.foldl (fun a v => (a <<< 8192) + v) 0

end RieselBatch

namespace RieselBatch

theorem unit_divisor_bound (T U z H B K : ℕ) (hK : Nat.Coprime T K)
    (ht : ∃ e : ℕ, T = 2^e) (hu : ∃ e : ℕ, U = 2^e)
    (hh : 0 < H) (hb : 0 < B) (hz : T ≤ z) (hs : H*B < T)
    (hc : z ≡ B*K [MOD T]) (hd : z ∣ H*U) : False := by
  let g := z.gcd U
  have hg : g ∣ T := by
    have hcmp : g ∣ T ∨ T ∣ g := by
      obtain ⟨e, he⟩ := ht
      obtain ⟨d, hd'⟩ := hu
      have hg' : g ∣ 2^d := hd' ▸ Nat.gcd_dvd_right z U
      obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hg'
      rw [he,hv]
      exact (le_total v e).imp (pow_dvd_pow _) (pow_dvd_pow _)
    rcases hcmp with h | h
    · exact h
    · have hm := (hc.dvd_iff (dvd_refl T)).mp (h.trans (Nat.gcd_dvd_left _ _))
      have := Nat.le_of_dvd hb (hK.dvd_of_dvd_mul_right hm)
      have := Nat.le_mul_of_pos_left B hh
      omega
  have hgb : g ∣ B :=
    (Nat.Coprime.of_dvd_left hg hK).dvd_of_dvd_mul_right
      ((hc.dvd_iff hg).mp (Nat.gcd_dvd_left _ _))
  have hgl : g ≤ B := Nat.le_of_dvd hb hgb
  have hgp : 0 < z.gcd U := Nat.gcd_pos_of_pos_left _ (by omega)
  have hz' : z / g ∣ H := by
    apply (Nat.coprime_div_gcd_div_gcd hgp).dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_right hgp
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), mul_assoc,
      Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
    exact hd
  have h := Nat.mul_le_mul (Nat.le_of_dvd hh hz') hgl
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at h
  omega

theorem pow_two_divisor_bound (T U z H B : ℕ)
    (ht : ∃ e : ℕ, T = 2^e) (hu : ∃ e : ℕ, U = 2^e)
    (hh : 0 < H) (hb : 0 < B) (hz : T ≤ z) (hs : H*B < T)
    (hc : z ≡ B [MOD T]) (hd : z ∣ H*U) : False := by
  exact unit_divisor_bound T U z H B 1 (Nat.coprime_one_right T) ht hu hh hb hz hs
    (by simpa using hc) hd

end RieselBatch

namespace RieselBatch

def Gap (x y e : ℕ) := x+e=y ∨ x=y+e

theorem gap_mul {x y e : ℕ} (k : ℕ) (h : Gap x y e) : Gap (k*x) (k*y) (k*e) := by
  unfold Gap at *
  rw [← mul_add, ← mul_add]
  exact h.imp (congrArg (k*·)) (congrArg (k*·))

theorem gap_cancel {x y e z : ℕ} : Gap (x+z) (y+z) e ↔ Gap x y e := by
  unfold Gap
  rw [add_right_comm x z e,add_right_comm y z e]
  omega

theorem desc_first (k T E a b u : ℕ)
    (hk : 0<k) (ha : 0<a) (hu : 0<u) (ht : 2*k*E<T)
    (h : Gap (a^2+T*u*(b*a)) (T*u*(k*u)) (E*b)) :
    ∃ v, k*u=b*a+v ∧ Gap (a^2) (T*u*v) (E*b) := by
  have hle : b*a ≤ k*u := by
    by_contra! hn
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hn.le
    have hc0 : 0 < c := by omega
    rw [hc,mul_add] at h
    unfold Gap at h
    have h1 : T*(u*c) ≤ E*b := by rw [← mul_assoc]; omega
    have h2 : b ≤ 2*k*(u*c) := calc
      _ ≤ b*a := Nat.le_mul_of_pos_right _ ha
      _ = k*u+c := hc
      _ ≤ k*u*c+k*u*c := Nat.add_le_add (Nat.le_mul_of_pos_right _ hc0)
        (Nat.le_mul_of_pos_left _ (by positivity))
      _ = _ := by ring
    have h3 := (h1.trans (Nat.mul_le_mul_left E h2))
    rw [← mul_assoc E,show E*(2*k)=2*k*E by ring] at h3
    exact (Nat.mul_lt_mul_of_pos_right ht (by positivity)).not_ge h3
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨v,hv,?_⟩
  rw [hv,mul_add,add_comm (T*u*(b*a)),gap_cancel] at h
  exact h

theorem desc_second (k T E a b u v : ℕ) (hk : 0<k) (ha : 0<a) (hb : 0<b)
    (ht : 2*k^2*E<T) (hv : k*u=b*a+v) (h : Gap (a^2) (T*u*v) (E*b)) :
    ∃ A, k*a=T*b*v+A ∧ Gap (A^2+T*v*(b*A)) (T*v*(k*v)) (k^2*E*b) := by
  have h0 := gap_mul k h
  rw [show k*a^2=k*a*a by ring,
      show k*(T*u*v)=T*b*v*a+T*v^2 by
        rw [show k*(T*u*v)=T*(k*u)*v by ring,hv]; ring] at h0
  have hle : T*b*v ≤ k*a := by
    by_contra! hn
    have hv0 : 0<v := by by_contra! hz; rw [show v=0 by omega,mul_zero] at hn; omega
    obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hn.le
    have hc0 : 0<c := by omega
    rw [hc,add_mul] at h0
    unfold Gap at h0
    have h1 : c*a ≤ k*(E*b) := by omega
    apply (Nat.mul_lt_mul_of_pos_right ht hb).not_ge
    calc
      T*b ≤ T*b*v := Nat.le_mul_of_pos_right _ hv0
      _ = k*a+c := hc
      _ ≤ k*a*c+k*a*c := Nat.add_le_add (Nat.le_mul_of_pos_right _ hc0)
        (Nat.le_mul_of_pos_left _ (by positivity))
      _ = 2*k*(c*a) := by ring
      _ ≤ 2*k*(k*(E*b)) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  obtain ⟨A,hA⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨A,hA,?_⟩
  rw [hA,add_mul,add_comm (T*b*v*a),add_comm (T*b*v*a),gap_cancel] at h0
  have h2 := gap_mul k h0
  rw [show k*(A*a)=A*(k*a) by ring,hA] at h2
  convert h2 using 1 <;> ring

end RieselBatch

namespace RieselBatch

structure DescInv (k T U b i a u P R : ℕ) : Prop where
  pos : 0 < P
  big : T ≤ P ∨ b*a < k*u
  pc : P ≡ k^i [MOD T]
  rc : R ≡ i*k^i [MOD T]
  eqn : k^(2*i+1)*U = k*P*u + R*b*a

theorem desc_matrix (k T U b i a u P R A v : ℕ)
    (hk : 0<k) (hb : 0<b) (ht : 0<T)
    (h : DescInv k T U b i a u P R)
    (hv : k*u=b*a+v) (hA : k*a=T*b*v+A) :
    ∃ P' R', DescInv k T U b (i+1) A v P' R' ∧ T ≤ P' ∧ (T ≤ R' ∨ 0<v) := by
  let P' := k*P+T*(b^2*(P+R))
  let R' := k*(P+R)
  have hp := h.pos
  have ht' : T ≤ P' := by
    have := Nat.le_mul_of_pos_right T (show 0 < b^2*(P+R) by positivity)
    unfold P'
    omega
  refine ⟨P',R',⟨ht.trans_le ht',.inl ht',?_,?_,?_⟩,ht',?_⟩
  · have hz : T*(b^2*(P+R)) ≡ 0 [MOD T] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    rw [pow_succ']
    simpa only [add_zero] using (h.pc.mul_left k).add hz
  · have hh := (h.pc.add h.rc).mul_left k
    rw [show (i+1)*k^(i+1)=k*(k^i+i*k^i) by rw [pow_succ k i]; ring]
    exact hh
  · unfold P' R'
    calc
      _ = k^2*(k^(2*i+1)*U) := by rw [← mul_assoc, ← pow_add]; congr 2; omega
      _ = k*P*(k*(k*u)) + k*R*b*(k*a) := by rw [h.eqn]; ring
      _ = _ := by rw [hv,mul_add k (b*a) v, mul_left_comm k b,hA]; ring
  · rcases h.big with h|h
    · exact .inl (le_trans (by omega : T ≤ P+R) (Nat.le_mul_of_pos_left _ hk))
    · exact .inr (by omega)

end RieselBatch

namespace RieselBatch

theorem factor_nonzero (k T U b j a u P R C K : ℕ)
    (hc : 0<C) (hf : k^j = C*K) (hK : Nat.Coprime T K)
    (ht : ∃ e : ℕ, T = 2^e) (hu : ∃ e : ℕ, U = 2^e)
    (hk : 0<k) (hj : 0<j) (hsmall : k^(2*j+1)*((j+2)*C)<T)
    (h : DescInv k T U b j a u P R) (hp : T ≤ P) (hr : T ≤ R ∨ 0<u) :
    0<a ∧ 0<u := by
  have he := h.eqn
  constructor
  · by_contra! hz
    rw [show a=0 by omega,mul_zero,add_zero,mul_comm k P,mul_assoc] at he
    apply unit_divisor_bound T U P (k^(2*j+1)) C K hK ht hu (by positivity)
      (by positivity) hp _ (hf ▸ h.pc : P ≡ C*K [MOD T]) ⟨_,he⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))) hsmall
  · by_contra! hz
    rw [show u=0 by omega,mul_zero,zero_add,mul_assoc] at he
    apply unit_divisor_bound T U R (k^(2*j+1)) (j*C) K hK ht hu (by positivity)
      (by positivity) (by omega) _ (by rw [mul_assoc, ← hf]; exact h.rc) ⟨_,he⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))) hsmall

theorem desc_nonzero (k T U b j a u P R : ℕ)
    (ht : ∃ e : ℕ, T = 2^e) (hu : ∃ e : ℕ, U = 2^e)
    (hk : 0<k) (hj : 0<j) (hs : (j+2)*k^(3*j+3)<T)
    (h : DescInv k T U b j a u P R) (hp : T ≤ P) (hr : T ≤ R ∨ 0<u) :
    0<a ∧ 0<u := by
  have hsmall : k^(2*j+1)*((j+2)*k^j) < T := calc
    _ = (j+2)*k^(3*j+1) := by rw [mul_left_comm, ← pow_add,show 2*j+1+j=3*j+1 by omega]
    _ ≤ (j+2)*k^(3*j+3) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by omega))
    _ < _ := hs
  exact factor_nonzero k T U b j a u P R (k^j) 1 (by positivity) (by simp)
    (Nat.coprime_one_right T) ht hu hk hj hsmall h hp hr

theorem odd_nonzero (k T U b j a u P R : ℕ) (hc : Nat.Coprime T k)
    (ht : ∃ e : ℕ, T = 2^e) (hu : ∃ e : ℕ, U = 2^e)
    (hk : 0<k) (hj : 0<j) (hs : (j+2)*k^(2*j+3)<T)
    (h : DescInv k T U b j a u P R) (hp : T ≤ P) (hr : T ≤ R ∨ 0<u) :
    0<a ∧ 0<u := by
  apply factor_nonzero k T U b j a u P R 1 (k^j) (by decide) (by simp)
    (hc.pow_right j) ht hu hk hj _ h hp hr
  rw [mul_one,mul_comm]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by omega))) hs

theorem desc_shrink (k T b a u A v : ℕ) (hb : 0<b)
    (hv : k*u=b*a+v) (hA : k*a=T*b*v+A) : T*v ≤ k^2*u := calc
  _ ≤ T*v*b := Nat.le_mul_of_pos_right _ hb
  _ = T*b*v := by ring
  _ ≤ k*a := by omega
  _ ≤ k*(b*a) := Nat.mul_le_mul_left k (Nat.le_mul_of_pos_left _ hb)
  _ ≤ k*(k*u) := Nat.mul_le_mul_left k (by omega)
  _ = _ := by ring

end RieselBatch

namespace RieselBatch

theorem desc_run_general (k T U b L a₀ : ℕ)
    (ht : ∃ e : ℕ, T = 2^e) (hu : ∃ e : ℕ, U = 2^e)
    (hk : 0<k) (hb : 0<b) (ha₀ : 0<a₀) (h₀ : b*a₀ < k*U)
    (hg₀ : Gap (a₀^2+T*U*(b*a₀)) (T*U*(k*U)) b)
    (hs : (L+2)*k^(2*L+3)<T)
    (he : (L+2)*k^(3*L+3)<T ∨ Nat.Coprime T k) (hl : k^(2*L)*U<T^L) : False := by
  have ht0 : 0<T := by omega
  have hu0 : 0<U := by obtain ⟨e,rfl⟩ := hu; positivity
  have hsm (i : ℕ) (hi : i ≤ L) : (i+2)*k^(2*i+3)<T :=
    lt_of_le_of_lt (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hk (by omega))) hs
  have reach (i : ℕ) (hi : i ≤ L) :
      ∃ a u P R, DescInv k T U b i a u P R ∧ 0<a ∧ 0<u ∧
       Gap (a^2+T*u*(b*a)) (T*u*(k*u)) (k^(2*i)*b) ∧
       T^i*u ≤ k^(2*i)*U := by
    induction i with
    | zero =>
      refine ⟨a₀,U,1,0,⟨by decide,.inr h₀,by simp [Nat.ModEq],by simp [Nat.ModEq],by simp⟩,ha₀,hu0,?_,by simp⟩
      simpa using hg₀
    | succ i ih =>
      obtain ⟨a,u,P,R,hinv,ha,hu',hgap,hsize⟩ := ih (by omega)
      have hbnd : 2*k^2*k^(2*i)<T := calc
        _ = 2*k^(2+2*i) := by rw [mul_assoc,← pow_add]
        _ ≤ (i+2)*k^(2*i+3) :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hk (by omega))
        _ < _ := hsm i (by omega)
      have hbnd' : 2*k*k^(2*i)<T :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by
          rw [sq]; exact Nat.le_mul_of_pos_right k hk))) hbnd
      obtain ⟨v,hv,hg⟩ := desc_first k T _ a b u hk ha hu' hbnd' hgap
      obtain ⟨A,hA,hg'⟩ := desc_second k T _ a b u v hk ha hb hbnd hv hg
      obtain ⟨P',R',hinv',hp,hr⟩ := desc_matrix k T U b i a u P R A v hk hb ht0 hinv hv hA
      have both : 0<A ∧ 0<v := by
        rcases he with he | he
        · apply desc_nonzero k T U b (i+1) A v P' R' ht hu hk (by omega) _ hinv' hp hr
          exact lt_of_le_of_lt (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hk (by omega))) he
        · exact odd_nonzero k T U b (i+1) A v P' R' he ht hu hk (by omega) (hsm _ hi) hinv' hp hr
      obtain ⟨ha',hv'⟩ := both
      rw [← pow_add,show 2+2*i=2*(i+1) by omega] at hg'
      refine ⟨A,v,P',R',hinv',ha',hv',hg',?_⟩
      calc
        _ = T^i*(T*v) := by rw [pow_succ,mul_assoc]
        _ ≤ T^i*(k^2*u) := Nat.mul_le_mul_left _ (desc_shrink k T b a u A v hb hv hA)
        _ = k^2*(T^i*u) := by ring
        _ ≤ k^2*(k^(2*i)*U) := Nat.mul_le_mul_left _ hsize
        _ = _ := by rw [← mul_assoc, ← pow_add,show 2+2*i=2*(i+1) by omega]
  obtain ⟨_,u,_,_,_,_,hu',_,hsize⟩ := reach L le_rfl
  exact hl.not_ge ((Nat.le_mul_of_pos_right _ hu').trans hsize)

theorem desc_run (k T U b L a₀ : ℕ)
    (ht : ∃ e : ℕ, T = 2^e) (hu : ∃ e : ℕ, U = 2^e)
    (hk : 0<k) (hb : 0<b) (ha₀ : 0<a₀) (h₀ : b*a₀ < k*U)
    (hg₀ : Gap (a₀^2+T*U*(b*a₀)) (T*U*(k*U)) b)
    (hs : (L+2)*k^(3*L+3)<T) (hl : k^(2*L)*U<T^L) : False := by
  apply desc_run_general k T U b L a₀ ht hu hk hb ha₀ h₀ hg₀ _ (.inl hs) hl
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by omega))) hs

end RieselBatch

namespace RieselBatch

theorem desc_prime_general (m s j T U k L : ℕ) (hm : 2 ≤ m) (ho : m%2=1)
    (hmod : (m+1)%3=2) (hnc : ∀ z : ℕ, m+1 ≠ z^3)
    (ht : ∃ e : ℕ, T = 2^e) (hu : ∃ e : ℕ, U = 2^e)
    (hk : 0<k) (h4 : 4*k<T)
    (hf : T*U = 2^(j+2)) (hM : m+1 = (T*U)^3*(k*U))
    (hs : (L+2)*k^(2*L+3)<T)
    (he : (L+2)*k^(3*L+3)<T ∨ Nat.Coprime T k) (hl : k^(2*L)*U<T^L)
    (hz : loop m s j=0) : m.Prime := by
  by_contra hn
  obtain ⟨p,q,a,hp,hpq,hmq,h⟩ := trace_factor m s j hm ho hz hn
  rw [← hf] at h
  have hu0 : 0<U := by obtain ⟨e,rfl⟩ := hu; positivity
  have h4' : 4*(k*U)<T*U := by rw [← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right h4 hu0
  obtain ⟨b,d,ha,hb,hd,hc,hr⟩ := factor_digits m _ _ _ _ _ (by positivity) h4'
    hp hpq hmq hmod hnc hM h
  rw [mul_comm a b] at hc
  apply desc_run_general k T U b L a ht hu hk hb ha (by omega) _ hs he hl
  rw [hc,mul_add,add_comm (T*U*(b*a)),gap_cancel]
  exact hr.imp Eq.symm id

theorem desc_prime (m s j T U k L : ℕ) (hm : 2 ≤ m) (ho : m%2=1)
    (hmod : (m+1)%3=2) (hnc : ∀ z : ℕ, m+1 ≠ z^3)
    (ht : ∃ e : ℕ, T = 2^e) (hu : ∃ e : ℕ, U = 2^e)
    (hk : 0<k) (h4 : 4*k<T)
    (hf : T*U = 2^(j+2)) (hM : m+1 = (T*U)^3*(k*U))
    (hs : (L+2)*k^(3*L+3)<T) (hl : k^(2*L)*U<T^L)
    (hz : loop m s j=0) : m.Prime := by
  apply desc_prime_general m s j T U k L hm ho hmod hnc ht hu hk h4 hf hM _ (.inl hs) hl hz
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by omega))) hs

def quarter (n : ℕ) := n/4+4999

theorem desc_sizes (k t u : ℕ) (hk : k < 509203) (ht : 20001 ≤ t)
    (hu : u ≤ 6000000) :
    4*k < 2^t ∧ (320+2)*k^(3*320+3) < 2^t ∧ k^(2*320)*2^u < (2^t)^320 := by
  have hk' : k ≤ 2^19 := by omega
  refine ⟨?_,?_,?_⟩
  · have h : 2^22 ≤ (2:ℕ)^t := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · calc
      _ ≤ 2^9*(2^19)^(3*320+3) :=
        Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hk' _)
      _ < _ := by
        rw [← pow_mul,← pow_add]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
  · calc
      _ ≤ (2^19)^(2*320)*2^u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk' _)
      _ < _ := by
        rw [← pow_mul, ← pow_add, ← pow_mul]
        exact Nat.pow_lt_pow_right (by decide) (by omega)

end RieselBatch

namespace RieselBatch

theorem quarter_ok (k n s u : ℕ) (hk : 1 ≤ k ∧ k < 509203)
    (hn : 100000 ≤ n ∧ n ≤ 24000000) (hr : (k*2^(n%2))%3=2)
    (hnc : u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3)
    (h : fast k n s (quarter n)=0) : Success k := by
  let r := quarter n+2
  let v := n-3*r
  let t := r-v
  have ht : 20001 ≤ t := by unfold t v r quarter; omega
  have hv : v ≤ 6000000 := by unfold v r quarter; omega
  have he : t+v=r := by unfold t v r quarter; omega
  have hn' : r*3+v=n := by unfold v r quarter; omega
  obtain ⟨h4,hs,hl⟩ := desc_sizes k t v hk.2 ht hv
  have h2 : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by omega)
  have hm := Nat.mul_le_mul_right (2^n) hk.1
  have h3 : 3 ≤ k*2^n := by omega
  rw [fast_eq _ _ _ _ h3] at h
  refine ⟨n, by omega, desc_prime _ _ _ (2^t) (2^v) k 320 (by omega) ?_ ?_ ?_
    ⟨_,rfl⟩ ⟨_,rfl⟩ hk.1 h4 (by rw [← pow_add,he]) ?_ hs hl h⟩
  · have he : 2 ∣ k*2^n :=
      dvd_mul_of_dvd_right (dvd_pow_self _ (show n ≠ 0 by omega)) _
    omega
  · rw [Nat.sub_add_cancel (by omega), mod_three, hr]
  · rw [Nat.sub_add_cancel (by omega)]
    exact between_cubes k n u hnc
  · rw [Nat.sub_add_cancel (by omega),← pow_add, he,← pow_mul,
        mul_left_comm _ k, ← pow_add,hn']

theorem quarter_end (k n u j y : ℕ) (h : Reach k n j y)
    (e : (1 ≤ k ∧ k < 509203) ∧ (100000 ≤ n ∧ n ≤ 24000000) ∧ (k*2^(n%2))%3 = 2 ∧
         (u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3) ∧ j ≤ quarter n ∧
         wide k n y (quarter n-j) = 0) : Success k := by
  obtain ⟨s,hs⟩ := h
  have hpow : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by have := e.2.1.1; omega)
  have hm := Nat.mul_le_mul_right (2^n) e.1.1
  apply quarter_ok k n s u e.1 e.2.1 e.2.2.1 e.2.2.2.1
  rw [← Nat.add_sub_of_le e.2.2.2.2.1, fast_add, hs, ← wide_eq _ _ _ _ (by omega)]
  exact e.2.2.2.2.2

def trim (k n y : ℕ) := turns k n (finalDepth n-quarter n) y

end RieselBatch

namespace RieselBatch

theorem shorter {k n j y} (i : ℕ) (h : Reach k n j y) (hi : i ≤ j) : Reach k n i y := by
  obtain ⟨s,hs⟩ := h
  exact ⟨fast k n s (j-i), by rw [← fast_add,Nat.sub_add_cancel hi,hs]⟩

def quarterSeed (k n : ℕ) := scaled k n (trim k n (canonical k n))

def QuarterReady (r : TaskRow) : Prop :=
  let (k,n,u,j,y) := r
  Reach k n j y ∧ (1 ≤ k ∧ k < 509203) ∧ (100000 ≤ n ∧ n ≤ 24000000) ∧ (k*2^(n%2))%3 = 2 ∧
    (u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3) ∧ j ≤ quarter n

def quarterSum : List TaskRow → ℕ
  | [] => 0
  | (k,n,_,j,y)::rs => wide k n y (quarter n-j) + quarterSum rs

theorem quarter_cons {k n u j y} {rs : List TaskRow}
    (h : Reach k n j y)
    (e : (1 ≤ k ∧ k < 509203) ∧ (100000 ≤ n ∧ n ≤ 24000000) ∧ (k*2^(n%2))%3 = 2 ∧
         (u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3) ∧ j ≤ quarter n)
    (hr : ∀ r ∈ rs, QuarterReady r) : ∀ r ∈ (k,n,u,j,y)::rs, QuarterReady r := by
  intro r hm
  rcases List.mem_cons.mp hm with rfl|h'
  · exact ⟨h,e⟩
  · exact hr _ h'

theorem quarterSum_ok {rs : List TaskRow} (ha : ∀ r ∈ rs, QuarterReady r)
    (h : quarterSum rs = 0) : ∀ k ∈ rs.map Prod.fst, Success k := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rcases r with ⟨k,n,u,j,y⟩
    rw [quarterSum,Nat.add_eq_zero_iff] at h
    obtain ⟨hr,hk,hn,hm,hc,hj⟩ := ha _ (List.mem_cons_self)
    exact extend (quarter_end k n u j y hr ⟨hk,hn,hm,hc,hj,h.1⟩)
      (ih (fun r he => ha r (List.mem_cons_of_mem _ he)) h.2)

end RieselBatch

namespace RieselBatch

def bitsFor (k : ℕ) := k.log2 + 1

def descentCost (k n : ℕ) :=
  if 3300000 ≤ n ∧ k%2=1 then 2 else 3

def descentLength (k n : ℕ) :=
  if n < 3000000 then 320 else (n / (4 * descentCost k n * bitsFor k)).sqrt + 1

def tuned (k n : ℕ) :=
  if n < 3000000 then quarter n else
    n / 4 + ((descentCost k n * descentLength k n + 3) * bitsFor k + 20) / 4 - 2

def fits (k n : ℕ) : Bool :=
  let r := tuned k n + 2
  let b := bitsFor k
  let L := descentLength k n
  let t := 4*r-n
  let v := n-3*r
  decide (3*r ≤ n ∧ n < 4*r ∧ k ≤ 2^b ∧ b+2 < t ∧
    L+2 ≤ 1024 ∧ 10+b*(2*L+3) < t ∧
    (10+b*(3*L+3) < t ∨ k%2=1) ∧ 2*b*L+v < t*L)

theorem tuned_sizes (k n : ℕ) (hf : fits k n = true) :
    let r := tuned k n + 2
    let L := descentLength k n
    let t := 4*r-n
    let v := n-3*r
    3*r ≤ n ∧ n < 4*r ∧ 4*k < 2^t ∧ (L+2)*k^(2*L+3) < 2^t ∧
      ((L+2)*k^(3*L+3) < 2^t ∨ Nat.Coprime (2^t) k) ∧
      k^(2*L)*2^v < (2^t)^L := by
  let b := bitsFor k
  let L := descentLength k n
  let r := tuned k n + 2
  let t := 4*r-n
  let v := n-3*r
  simp only [fits,decide_eq_true_eq] at hf
  obtain ⟨h3,h4,hk,ht,hl,hs,he,hu⟩ := hf
  refine ⟨h3,h4,?_,?_,?_,?_⟩
  · calc
      _ ≤ 2^2 * 2^b := Nat.mul_le_mul_left 4 hk
      _ < 2^t := by
        rw [← pow_add, add_comm 2 b]
        exact Nat.pow_lt_pow_right (by decide) ht
  · calc
      _ ≤ 2^10 * (2^b)^(2*L+3) := Nat.mul_le_mul hl (Nat.pow_le_pow_left hk _)
      _ < 2^t := by
        rw [← pow_mul,← pow_add]
        exact Nat.pow_lt_pow_right (by decide) hs
  · rcases he with he | he
    · left
      calc
        _ ≤ 2^10 * (2^b)^(3*L+3) := Nat.mul_le_mul hl (Nat.pow_le_pow_left hk _)
        _ < 2^t := by
          rw [← pow_mul,← pow_add]
          exact Nat.pow_lt_pow_right (by decide) he
    · right
      exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr he)).pow_left t
  · calc
      _ ≤ (2^b)^(2*L) * 2^v := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk _)
      _ < (2^t)^L := by
        rw [← pow_mul,← pow_add,← pow_mul,← mul_assoc, mul_comm b 2]
        exact Nat.pow_lt_pow_right (by decide) hu

end RieselBatch

namespace RieselBatch

theorem tuned_ok (k n s u : ℕ) (hk : 1 ≤ k ∧ k < 509203)
    (hn : fits k n = true) (hr : (k*2^(n%2))%3=2)
    (hnc : u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3)
    (h : fast k n s (tuned k n)=0) : Success k := by
  let r := tuned k n+2
  let v := n-3*r
  let t := 4*r-n
  obtain ⟨hL,hR,h4,hs,hc,hl⟩ := tuned_sizes k n hn
  have he : t+v=r := by unfold t v r; omega
  have hn' : r*3+v=n := by unfold v r; omega
  have h2 : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by omega)
  have hm := Nat.mul_le_mul_right (2^n) hk.1
  have h3 : 3 ≤ k*2^n := by omega
  rw [fast_eq _ _ _ _ h3] at h
  refine ⟨n, by omega, desc_prime_general _ _ _ (2^t) (2^v) k (descentLength k n) (by omega) ?_ ?_ ?_
    ⟨_,rfl⟩ ⟨_,rfl⟩ hk.1 h4 (by rw [← pow_add,he]) ?_ hs hc hl h⟩
  · have he : 2 ∣ k*2^n :=
      dvd_mul_of_dvd_right (dvd_pow_self _ (show n ≠ 0 by omega)) _
    omega
  · rw [Nat.sub_add_cancel (by omega), mod_three, hr]
  · rw [Nat.sub_add_cancel (by omega)]
    exact between_cubes k n u hnc
  · rw [Nat.sub_add_cancel (by omega),← pow_add, he,← pow_mul,
        mul_left_comm _ k, ← pow_add,hn']

theorem tuned_end (k n u j y : ℕ) (h : Reach k n j y)
    (e : (1 ≤ k ∧ k < 509203) ∧ (fits k n = true) ∧ (k*2^(n%2))%3 = 2 ∧
         (u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3) ∧ j ≤ tuned k n ∧
         wide k n y (tuned k n-j) = 0) : Success k := by
  obtain ⟨s,hs⟩ := h
  have hmin := (tuned_sizes k n e.2.1).1
  have hpow : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by omega)
  have hm := Nat.mul_le_mul_right (2^n) e.1.1
  apply tuned_ok k n s u e.1 e.2.1 e.2.2.1 e.2.2.2.1
  rw [← Nat.add_sub_of_le e.2.2.2.2.1, fast_add, hs, ← wide_eq _ _ _ _ (by omega)]
  exact e.2.2.2.2.2

def tuneStart (k n y : ℕ) := turns k n (finalDepth n-tuned k n) y

end RieselBatch

namespace RieselBatch

def tunedReady (r : TaskRow) : Bool :=
  let (k,n,_,j,_) := r
  fits k n && decide (j ≤ tuned k n)

def origin (k n j y : ℕ) :=
  if j = 0 then scaled k n (tuneStart k n (canonical k n)) else y

def tunedSum : List TaskRow → ℕ
  | [] => 0
  | (k,n,_,j,y)::rs =>
    wide k n (origin k n j y) (tuned k n-j) + tunedSum rs

theorem origin_ok {k n j y} (h : Reach k n j y) :
    Reach k n j (origin k n j y) := by
  by_cases hj : j=0
  · subst j
    exact reach_start
  · simpa only [origin,if_neg hj] using h

theorem tunedSum_ok {rs : List TaskRow} (ha : ∀ r ∈ rs, QuarterReady r)
    (he : rs.all tunedReady = true) (h : tunedSum rs = 0) :
    ∀ k ∈ rs.map Prod.fst, Success k := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rcases r with ⟨k,n,u,j,y⟩
    rw [tunedSum,Nat.add_eq_zero_iff] at h
    obtain ⟨hr,hk,_,hm,hc,_⟩ := ha _ (List.mem_cons_self)
    simp only [List.all_cons,tunedReady,Bool.and_eq_true,decide_eq_true_eq] at he
    exact extend (tuned_end k n u j _ (origin_ok hr) ⟨hk,he.1.1,hm,hc,he.1.2,h.1⟩)
      (ih (fun r he => ha r (List.mem_cons_of_mem _ he)) he.2 h.2)

end RieselBatch

namespace RieselBatch

abbrev Piece := ℕ × ℕ × ℕ × ℕ

def Ordered (k n D : ℕ) : ℕ → List Piece → Prop
  | _, [] => True
  | j, (p,w,x,y)::ps =>
    j ≤ p ∧ p+w ≤ D ∧ fast k n x w = y ∧ Ordered k n D (p+w) ps

def skipPieces (k n D : ℕ) : ℕ → ℕ → List Piece → ℕ
  | j, z, [] => wide k n z (D-j)
  | j, z, (p,w,x,y)::ps =>
    if wide k n z (p-j) = x then skipPieces k n D (p+w) y ps else 1

theorem ordered_cons {k n D j p B i l ps}
    (hc : SpinChain k n B l i)
    (he : j ≤ p ∧ p+i*B ≤ D) (ht : Ordered k n D (p+i*B) ps) :
    Ordered k n D j ((p,i*B,scaled k n (atIndex l 0),scaled k n (atIndex l i))::ps) :=
  ⟨he.1,he.2,hc,ht⟩

theorem skipPieces_ok {k n D j z ps} (hm : 3 ≤ k*2^n) (h : Ordered k n D j ps)
    (hz : skipPieces k n D j z ps = 0) : wide k n z (D-j) = 0 := by
  induction ps generalizing j z with
  | nil => exact hz
  | cons r ps ih =>
    rcases r with ⟨p,w,x,y⟩
    rw [Ordered] at h
    obtain ⟨hp,hw,hs,ht⟩ := h
    rw [skipPieces] at hz
    split at hz
    next he =>
      have hr := ih ht hz
      rw [wide_eq _ _ _ _ hm] at he hr ⊢
      rw [show D-j=p-j+w+(D-(p+w)) by omega,fast_add,fast_add,he,hs,hr]
    next => contradiction

end RieselBatch

namespace RieselBatch

def Linked : List TaskRow → List (List Piece) → Prop
  | [], [] => True
  | (k,n,_,j,_)::rs, ps::rest => Ordered k n (tuned k n) j ps ∧ Linked rs rest
  | _, _ => False

def gapSum : List TaskRow → List (List Piece) → ℕ
  | [], [] => 0
  | (k,n,_,j,y)::rs, ps::rest =>
    skipPieces k n (tuned k n) j (origin k n j y) ps + gapSum rs rest
  | _, _ => 1

theorem gapSum_ok {rs : List TaskRow} {groups : List (List Piece)}
    (ha : ∀ r ∈ rs, QuarterReady r) (hl : Linked rs groups) (hz : gapSum rs groups = 0) :
    tunedSum rs = 0 := by
  induction rs generalizing groups with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨k,n,u,j,y⟩
    cases groups with
    | nil => simp [gapSum] at hz
    | cons ps rest =>
      rw [Linked] at hl
      rw [gapSum,Nat.add_eq_zero_iff] at hz
      obtain ⟨_,hk,hn,_⟩ := ha _ List.mem_cons_self
      have hp : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by omega)
      have hm : 3 ≤ k*2^n := le_trans (by omega : 3 ≤ 2^n) (Nat.le_mul_of_pos_left _ hk.1)
      rw [tunedSum,Nat.add_eq_zero_iff]
      exact ⟨skipPieces_ok hm hl.1 hz.1,
        ih (fun r hr => ha _ (List.mem_cons_of_mem _ hr)) hl.2 hz.2⟩

end RieselBatch

namespace RieselBatch

def gapSteps (D : ℕ) : ℕ → List Piece → ℕ
  | j, [] => D-j
  | j, (p,w,_,_)::ps => p-j + gapSteps D (p+w) ps

def certifiedSteps : List Piece → ℕ
  | [] => 0
  | (_,w,_,_)::ps => w + certifiedSteps ps

theorem steps_partition {k n D j ps} (h : Ordered k n D j ps) :
    gapSteps D j ps + certifiedSteps ps = D-j := by
  induction ps generalizing j with
  | nil => simp [gapSteps,certifiedSteps]
  | cons r ps ih =>
    rcases r with ⟨p,w,x,y⟩
    rw [Ordered] at h
    obtain ⟨hp,hw,_,ht⟩ := h
    have := ih ht
    rw [gapSteps,certifiedSteps]
    omega

def gapCount : List TaskRow → List (List Piece) → ℕ
  | (k,n,_,j,_)::rs, ps::rest => gapSteps (tuned k n) j ps + gapCount rs rest
  | _, _ => 0

def prefixRemainder : List TaskRow → ℕ
  | [] => 0
  | (k,n,_,j,_)::rs => (tuned k n - j) + prefixRemainder rs

theorem gapCount_eq {rs groups} (h : Linked rs groups) :
    gapCount rs groups + (groups.map certifiedSteps).sum = prefixRemainder rs := by
  induction rs generalizing groups with
  | nil =>
    cases groups with
    | nil => rfl
    | cons p ps => simp [Linked] at h
  | cons r rs ih =>
    rcases r with ⟨k,n,u,j,y⟩
    cases groups with
    | nil => simp [Linked] at h
    | cons ps rest =>
      rw [Linked] at h
      have hh := steps_partition h.1
      have ht := ih h.2
      rw [gapCount,List.map_cons,List.sum_cons,prefixRemainder]
      omega

end RieselBatch

namespace RieselBatch

theorem reach_spin {k n B l i} (hc : SpinChain k n B l i) :
    Reach k n (i*B) (scaled k n (atIndex l i)) :=
  ⟨scaled k n (atIndex l 0),hc⟩

end RieselBatch











namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def halfway192089 : ℕ := eval% halfway 192089 1395688
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def prepared192089 : ℕ := eval% completeSeed 192089 1395688 halfway192089
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm56_0 : List ℕ := eval% spinMarkers 192089 1395688 1280 39 (spinSeed 192089 1395688 prepared192089)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach56_0 : Reach 192089 1395688 49920 (scaled 192089 1395688 (atIndex mm56_0 39)) := by
  apply spin_append (y:=atIndex mm56_0 0) (i:=39) (B:=1280) reach_start
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm56_1 : List ℕ := eval% spinMarkers 192089 1395688 1280 39 (atIndex mm56_0 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach56_1 : Reach 192089 1395688 99840 (scaled 192089 1395688 (atIndex mm56_1 39)) := by
  apply spin_append (i:=39) (B:=1280) reach56_0
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm56_2 : List ℕ := eval% spinMarkers 192089 1395688 1280 39 (atIndex mm56_1 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach56_2 : Reach 192089 1395688 149760 (scaled 192089 1395688 (atIndex mm56_2 39)) := by
  apply spin_append (i:=39) (B:=1280) reach56_1
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm56_3 : List ℕ := eval% spinMarkers 192089 1395688 1280 39 (atIndex mm56_2 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach56_3 : Reach 192089 1395688 199680 (scaled 192089 1395688 (atIndex mm56_3 39)) := by
  apply spin_append (i:=39) (B:=1280) reach56_2
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm56_4 : List ℕ := eval% spinMarkers 192089 1395688 1280 39 (atIndex mm56_3 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach56_4 : Reach 192089 1395688 249600 (scaled 192089 1395688 (atIndex mm56_4 39)) := by
  apply spin_append (i:=39) (B:=1280) reach56_3
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm56_5 : List ℕ := eval% spinMarkers 192089 1395688 1280 39 (atIndex mm56_4 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach56_5 : Reach 192089 1395688 299520 (scaled 192089 1395688 (atIndex mm56_5 39)) := by
  apply spin_append (i:=39) (B:=1280) reach56_4
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm56_6 : List ℕ := eval% spinMarkers 192089 1395688 1280 39 (atIndex mm56_5 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach56_6 : Reach 192089 1395688 349440 (scaled 192089 1395688 (atIndex mm56_6 39)) := by
  apply spin_append (i:=39) (B:=1280) reach56_5
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm56_7 : List ℕ := eval% spinMarkers 192089 1395688 1280 18 (atIndex mm56_6 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach56_7 : Reach 192089 1395688 372480 (scaled 192089 1395688 (atIndex mm56_7 18)) := by
  apply spin_append (i:=18) (B:=1280) reach56_6
  · iterate 18 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def halfway149797 : ℕ := eval% halfway 149797 1414137
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def prepared149797 : ℕ := eval% completeSeed 149797 1414137 halfway149797
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm57_0 : List ℕ := eval% spinMarkers 149797 1414137 1280 39 (spinSeed 149797 1414137 prepared149797)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach57_0 : Reach 149797 1414137 49920 (scaled 149797 1414137 (atIndex mm57_0 39)) := by
  apply spin_append (y:=atIndex mm57_0 0) (i:=39) (B:=1280) reach_start
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm57_1 : List ℕ := eval% spinMarkers 149797 1414137 1280 39 (atIndex mm57_0 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach57_1 : Reach 149797 1414137 99840 (scaled 149797 1414137 (atIndex mm57_1 39)) := by
  apply spin_append (i:=39) (B:=1280) reach57_0
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm57_2 : List ℕ := eval% spinMarkers 149797 1414137 1280 39 (atIndex mm57_1 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach57_2 : Reach 149797 1414137 149760 (scaled 149797 1414137 (atIndex mm57_2 39)) := by
  apply spin_append (i:=39) (B:=1280) reach57_1
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm57_3 : List ℕ := eval% spinMarkers 149797 1414137 1280 39 (atIndex mm57_2 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach57_3 : Reach 149797 1414137 199680 (scaled 149797 1414137 (atIndex mm57_3 39)) := by
  apply spin_append (i:=39) (B:=1280) reach57_2
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm57_4 : List ℕ := eval% spinMarkers 149797 1414137 1280 39 (atIndex mm57_3 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach57_4 : Reach 149797 1414137 249600 (scaled 149797 1414137 (atIndex mm57_4 39)) := by
  apply spin_append (i:=39) (B:=1280) reach57_3
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm57_5 : List ℕ := eval% spinMarkers 149797 1414137 1280 39 (atIndex mm57_4 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach57_5 : Reach 149797 1414137 299520 (scaled 149797 1414137 (atIndex mm57_5 39)) := by
  apply spin_append (i:=39) (B:=1280) reach57_4
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm57_6 : List ℕ := eval% spinMarkers 149797 1414137 1280 39 (atIndex mm57_5 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach57_6 : Reach 149797 1414137 349440 (scaled 149797 1414137 (atIndex mm57_6 39)) := by
  apply spin_append (i:=39) (B:=1280) reach57_5
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm57_7 : List ℕ := eval% spinMarkers 149797 1414137 1280 22 (atIndex mm57_6 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach57_7 : Reach 149797 1414137 377600 (scaled 149797 1414137 (atIndex mm57_7 22)) := by
  apply spin_append (i:=22) (B:=1280) reach57_6
  · iterate 22 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def halfway325627 : ℕ := eval% halfway 325627 1472117
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def prepared325627 : ℕ := eval% completeSeed 325627 1472117 halfway325627
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm58_0 : List ℕ := eval% spinMarkers 325627 1472117 1280 39 (spinSeed 325627 1472117 prepared325627)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_0 : Reach 325627 1472117 49920 (scaled 325627 1472117 (atIndex mm58_0 39)) := by
  apply spin_append (y:=atIndex mm58_0 0) (i:=39) (B:=1280) reach_start
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm58_1 : List ℕ := eval% spinMarkers 325627 1472117 1280 39 (atIndex mm58_0 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_1 : Reach 325627 1472117 99840 (scaled 325627 1472117 (atIndex mm58_1 39)) := by
  apply spin_append (i:=39) (B:=1280) reach58_0
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm58_2 : List ℕ := eval% spinMarkers 325627 1472117 1280 39 (atIndex mm58_1 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_2 : Reach 325627 1472117 149760 (scaled 325627 1472117 (atIndex mm58_2 39)) := by
  apply spin_append (i:=39) (B:=1280) reach58_1
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm58_3 : List ℕ := eval% spinMarkers 325627 1472117 1280 39 (atIndex mm58_2 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_3 : Reach 325627 1472117 199680 (scaled 325627 1472117 (atIndex mm58_3 39)) := by
  apply spin_append (i:=39) (B:=1280) reach58_2
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm58_4 : List ℕ := eval% spinMarkers 325627 1472117 1280 11 (atIndex mm58_3 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_4 : Reach 325627 1472117 213760 (scaled 325627 1472117 (atIndex mm58_4 11)) := by
  apply spin_append (i:=11) (B:=1280) reach58_3
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm58_5 : List ℕ := eval% spinMarkers 325627 1472117 1280 11 (atIndex mm58_4 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_5 : Reach 325627 1472117 227840 (scaled 325627 1472117 (atIndex mm58_5 11)) := by
  apply spin_append (i:=11) (B:=1280) reach58_4
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm58_6 : List ℕ := eval% spinMarkers 325627 1472117 1280 11 (atIndex mm58_5 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_6 : Reach 325627 1472117 241920 (scaled 325627 1472117 (atIndex mm58_6 11)) := by
  apply spin_append (i:=11) (B:=1280) reach58_5
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm58_7 : List ℕ := eval% spinMarkers 325627 1472117 1280 11 (atIndex mm58_6 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_7 : Reach 325627 1472117 256000 (scaled 325627 1472117 (atIndex mm58_7 11)) := by
  apply spin_append (i:=11) (B:=1280) reach58_6
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm58_8 : List ℕ := eval% spinMarkers 325627 1472117 1280 11 (atIndex mm58_7 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_8 : Reach 325627 1472117 270080 (scaled 325627 1472117 (atIndex mm58_8 11)) := by
  apply spin_append (i:=11) (B:=1280) reach58_7
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm58_9 : List ℕ := eval% spinMarkers 325627 1472117 1280 11 (atIndex mm58_8 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_9 : Reach 325627 1472117 284160 (scaled 325627 1472117 (atIndex mm58_9 11)) := by
  apply spin_append (i:=11) (B:=1280) reach58_8
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm58_10 : List ℕ := eval% spinMarkers 325627 1472117 1280 11 (atIndex mm58_9 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_10 : Reach 325627 1472117 298240 (scaled 325627 1472117 (atIndex mm58_10 11)) := by
  apply spin_append (i:=11) (B:=1280) reach58_9
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm58_11 : List ℕ := eval% spinMarkers 325627 1472117 1280 11 (atIndex mm58_10 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_11 : Reach 325627 1472117 312320 (scaled 325627 1472117 (atIndex mm58_11 11)) := by
  apply spin_append (i:=11) (B:=1280) reach58_10
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm58_12 : List ℕ := eval% spinMarkers 325627 1472117 1280 11 (atIndex mm58_11 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_12 : Reach 325627 1472117 326400 (scaled 325627 1472117 (atIndex mm58_12 11)) := by
  apply spin_append (i:=11) (B:=1280) reach58_11
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm58_13 : List ℕ := eval% spinMarkers 325627 1472117 1280 11 (atIndex mm58_12 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_13 : Reach 325627 1472117 340480 (scaled 325627 1472117 (atIndex mm58_13 11)) := by
  apply spin_append (i:=11) (B:=1280) reach58_12
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm58_14 : List ℕ := eval% spinMarkers 325627 1472117 1280 11 (atIndex mm58_13 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_14 : Reach 325627 1472117 354560 (scaled 325627 1472117 (atIndex mm58_14 11)) := by
  apply spin_append (i:=11) (B:=1280) reach58_13
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm58_15 : List ℕ := eval% spinMarkers 325627 1472117 1280 11 (atIndex mm58_14 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_15 : Reach 325627 1472117 368640 (scaled 325627 1472117 (atIndex mm58_15 11)) := by
  apply spin_append (i:=11) (B:=1280) reach58_14
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm58_16 : List ℕ := eval% spinMarkers 325627 1472117 1280 11 (atIndex mm58_15 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_16 : Reach 325627 1472117 382720 (scaled 325627 1472117 (atIndex mm58_16 11)) := by
  apply spin_append (i:=11) (B:=1280) reach58_15
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm58_17 : List ℕ := eval% spinMarkers 325627 1472117 1280 8 (atIndex mm58_16 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach58_17 : Reach 325627 1472117 392960 (scaled 325627 1472117 (atIndex mm58_17 8)) := by
  apply spin_append (i:=8) (B:=1280) reach58_16
  · iterate 8 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def halfway234847 : ℕ := eval% halfway 234847 1535589
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def prepared234847 : ℕ := eval% completeSeed 234847 1535589 halfway234847
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm59_0 : List ℕ := eval% spinMarkers 234847 1535589 1280 39 (spinSeed 234847 1535589 prepared234847)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach59_0 : Reach 234847 1535589 49920 (scaled 234847 1535589 (atIndex mm59_0 39)) := by
  apply spin_append (y:=atIndex mm59_0 0) (i:=39) (B:=1280) reach_start
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm59_1 : List ℕ := eval% spinMarkers 234847 1535589 1280 39 (atIndex mm59_0 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach59_1 : Reach 234847 1535589 99840 (scaled 234847 1535589 (atIndex mm59_1 39)) := by
  apply spin_append (i:=39) (B:=1280) reach59_0
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm59_2 : List ℕ := eval% spinMarkers 234847 1535589 1280 39 (atIndex mm59_1 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach59_2 : Reach 234847 1535589 149760 (scaled 234847 1535589 (atIndex mm59_2 39)) := by
  apply spin_append (i:=39) (B:=1280) reach59_1
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm59_3 : List ℕ := eval% spinMarkers 234847 1535589 1280 39 (atIndex mm59_2 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach59_3 : Reach 234847 1535589 199680 (scaled 234847 1535589 (atIndex mm59_3 39)) := by
  apply spin_append (i:=39) (B:=1280) reach59_2
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm59_4 : List ℕ := eval% spinMarkers 234847 1535589 1280 11 (atIndex mm59_3 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach59_4 : Reach 234847 1535589 213760 (scaled 234847 1535589 (atIndex mm59_4 11)) := by
  apply spin_append (i:=11) (B:=1280) reach59_3
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm59_5 : List ℕ := eval% spinMarkers 234847 1535589 1280 11 (atIndex mm59_4 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach59_5 : Reach 234847 1535589 227840 (scaled 234847 1535589 (atIndex mm59_5 11)) := by
  apply spin_append (i:=11) (B:=1280) reach59_4
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm59_6 : List ℕ := eval% spinMarkers 234847 1535589 1280 11 (atIndex mm59_5 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach59_6 : Reach 234847 1535589 241920 (scaled 234847 1535589 (atIndex mm59_6 11)) := by
  apply spin_append (i:=11) (B:=1280) reach59_5
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm59_7 : List ℕ := eval% spinMarkers 234847 1535589 1280 11 (atIndex mm59_6 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach59_7 : Reach 234847 1535589 256000 (scaled 234847 1535589 (atIndex mm59_7 11)) := by
  apply spin_append (i:=11) (B:=1280) reach59_6
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm59_8 : List ℕ := eval% spinMarkers 234847 1535589 1280 11 (atIndex mm59_7 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach59_8 : Reach 234847 1535589 270080 (scaled 234847 1535589 (atIndex mm59_8 11)) := by
  apply spin_append (i:=11) (B:=1280) reach59_7
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm59_9 : List ℕ := eval% spinMarkers 234847 1535589 1280 11 (atIndex mm59_8 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach59_9 : Reach 234847 1535589 284160 (scaled 234847 1535589 (atIndex mm59_9 11)) := by
  apply spin_append (i:=11) (B:=1280) reach59_8
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm59_10 : List ℕ := eval% spinMarkers 234847 1535589 1280 11 (atIndex mm59_9 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach59_10 : Reach 234847 1535589 298240 (scaled 234847 1535589 (atIndex mm59_10 11)) := by
  apply spin_append (i:=11) (B:=1280) reach59_9
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm59_11 : List ℕ := eval% spinMarkers 234847 1535589 1280 11 (atIndex mm59_10 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach59_11 : Reach 234847 1535589 312320 (scaled 234847 1535589 (atIndex mm59_11 11)) := by
  apply spin_append (i:=11) (B:=1280) reach59_10
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm59_12 : List ℕ := eval% spinMarkers 234847 1535589 1280 11 (atIndex mm59_11 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach59_12 : Reach 234847 1535589 326400 (scaled 234847 1535589 (atIndex mm59_12 11)) := by
  apply spin_append (i:=11) (B:=1280) reach59_11
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm59_13 : List ℕ := eval% spinMarkers 234847 1535589 1280 11 (atIndex mm59_12 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach59_13 : Reach 234847 1535589 340480 (scaled 234847 1535589 (atIndex mm59_13 11)) := by
  apply spin_append (i:=11) (B:=1280) reach59_12
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm59_14 : List ℕ := eval% spinMarkers 234847 1535589 1280 11 (atIndex mm59_13 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach59_14 : Reach 234847 1535589 354560 (scaled 234847 1535589 (atIndex mm59_14 11)) := by
  apply spin_append (i:=11) (B:=1280) reach59_13
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm59_15 : List ℕ := eval% spinMarkers 234847 1535589 1280 11 (atIndex mm59_14 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach59_15 : Reach 234847 1535589 368640 (scaled 234847 1535589 (atIndex mm59_15 11)) := by
  apply spin_append (i:=11) (B:=1280) reach59_14
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm59_16 : List ℕ := eval% spinMarkers 234847 1535589 1280 11 (atIndex mm59_15 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach59_16 : Reach 234847 1535589 382720 (scaled 234847 1535589 (atIndex mm59_16 11)) := by
  apply spin_append (i:=11) (B:=1280) reach59_15
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm59_17 : List ℕ := eval% spinMarkers 234847 1535589 1280 11 (atIndex mm59_16 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach59_17 : Reach 234847 1535589 396800 (scaled 234847 1535589 (atIndex mm59_17 11)) := by
  apply spin_append (i:=11) (B:=1280) reach59_16
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm59_18 : List ℕ := eval% spinMarkers 234847 1535589 1280 10 (atIndex mm59_17 11)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach59_18 : Reach 234847 1535589 409600 (scaled 234847 1535589 (atIndex mm59_18 10)) := by
  apply spin_append (i:=10) (B:=1280) reach59_17
  · iterate 10 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def halfway110413 : ℕ := eval% halfway 110413 1591999
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def prepared110413 : ℕ := eval% completeSeed 110413 1591999 halfway110413
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm60_0 : List ℕ := eval% spinMarkers 110413 1591999 1280 39 (spinSeed 110413 1591999 prepared110413)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach60_0 : Reach 110413 1591999 49920 (scaled 110413 1591999 (atIndex mm60_0 39)) := by
  apply spin_append (y:=atIndex mm60_0 0) (i:=39) (B:=1280) reach_start
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm60_1 : List ℕ := eval% spinMarkers 110413 1591999 1280 39 (atIndex mm60_0 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach60_1 : Reach 110413 1591999 99840 (scaled 110413 1591999 (atIndex mm60_1 39)) := by
  apply spin_append (i:=39) (B:=1280) reach60_0
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm60_2 : List ℕ := eval% spinMarkers 110413 1591999 1280 39 (atIndex mm60_1 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach60_2 : Reach 110413 1591999 149760 (scaled 110413 1591999 (atIndex mm60_2 39)) := by
  apply spin_append (i:=39) (B:=1280) reach60_1
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm60_3 : List ℕ := eval% spinMarkers 110413 1591999 1280 39 (atIndex mm60_2 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach60_3 : Reach 110413 1591999 199680 (scaled 110413 1591999 (atIndex mm60_3 39)) := by
  apply spin_append (i:=39) (B:=1280) reach60_2
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm60_4 : List ℕ := eval% spinMarkers 110413 1591999 1280 39 (atIndex mm60_3 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach60_4 : Reach 110413 1591999 249600 (scaled 110413 1591999 (atIndex mm60_4 39)) := by
  apply spin_append (i:=39) (B:=1280) reach60_3
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm60_5 : List ℕ := eval% spinMarkers 110413 1591999 1280 39 (atIndex mm60_4 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach60_5 : Reach 110413 1591999 299520 (scaled 110413 1591999 (atIndex mm60_5 39)) := by
  apply spin_append (i:=39) (B:=1280) reach60_4
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm60_6 : List ℕ := eval% spinMarkers 110413 1591999 1280 39 (atIndex mm60_5 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach60_6 : Reach 110413 1591999 349440 (scaled 110413 1591999 (atIndex mm60_6 39)) := by
  apply spin_append (i:=39) (B:=1280) reach60_5
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm60_7 : List ℕ := eval% spinMarkers 110413 1591999 1280 39 (atIndex mm60_6 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach60_7 : Reach 110413 1591999 399360 (scaled 110413 1591999 (atIndex mm60_7 39)) := by
  apply spin_append (i:=39) (B:=1280) reach60_6
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm60_8 : List ℕ := eval% spinMarkers 110413 1591999 1280 20 (atIndex mm60_7 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach60_8 : Reach 110413 1591999 424960 (scaled 110413 1591999 (atIndex mm60_8 20)) := by
  apply spin_append (i:=20) (B:=1280) reach60_7
  · iterate 20 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def halfway469949 : ℕ := eval% halfway 469949 1649228
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def prepared469949 : ℕ := eval% completeSeed 469949 1649228 halfway469949
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm61_0 : List ℕ := eval% spinMarkers 469949 1649228 1280 39 (spinSeed 469949 1649228 prepared469949)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach61_0 : Reach 469949 1649228 49920 (scaled 469949 1649228 (atIndex mm61_0 39)) := by
  apply spin_append (y:=atIndex mm61_0 0) (i:=39) (B:=1280) reach_start
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm61_1 : List ℕ := eval% spinMarkers 469949 1649228 1280 39 (atIndex mm61_0 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach61_1 : Reach 469949 1649228 99840 (scaled 469949 1649228 (atIndex mm61_1 39)) := by
  apply spin_append (i:=39) (B:=1280) reach61_0
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm61_2 : List ℕ := eval% spinMarkers 469949 1649228 1280 39 (atIndex mm61_1 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach61_2 : Reach 469949 1649228 149760 (scaled 469949 1649228 (atIndex mm61_2 39)) := by
  apply spin_append (i:=39) (B:=1280) reach61_1
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm61_3 : List ℕ := eval% spinMarkers 469949 1649228 1280 39 (atIndex mm61_2 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach61_3 : Reach 469949 1649228 199680 (scaled 469949 1649228 (atIndex mm61_3 39)) := by
  apply spin_append (i:=39) (B:=1280) reach61_2
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm61_4 : List ℕ := eval% spinMarkers 469949 1649228 1280 39 (atIndex mm61_3 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach61_4 : Reach 469949 1649228 249600 (scaled 469949 1649228 (atIndex mm61_4 39)) := by
  apply spin_append (i:=39) (B:=1280) reach61_3
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm61_5 : List ℕ := eval% spinMarkers 469949 1649228 1280 39 (atIndex mm61_4 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach61_5 : Reach 469949 1649228 299520 (scaled 469949 1649228 (atIndex mm61_5 39)) := by
  apply spin_append (i:=39) (B:=1280) reach61_4
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm61_6 : List ℕ := eval% spinMarkers 469949 1649228 1280 39 (atIndex mm61_5 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach61_6 : Reach 469949 1649228 349440 (scaled 469949 1649228 (atIndex mm61_6 39)) := by
  apply spin_append (i:=39) (B:=1280) reach61_5
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm61_7 : List ℕ := eval% spinMarkers 469949 1649228 1280 39 (atIndex mm61_6 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach61_7 : Reach 469949 1649228 399360 (scaled 469949 1649228 (atIndex mm61_7 39)) := by
  apply spin_append (i:=39) (B:=1280) reach61_6
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm61_8 : List ℕ := eval% spinMarkers 469949 1649228 1280 32 (atIndex mm61_7 39)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach61_8 : Reach 469949 1649228 440320 (scaled 469949 1649228 (atIndex mm61_8 32)) := by
  apply spin_append (i:=32) (B:=1280) reach61_7
  · iterate 32 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def halfway357659 : ℕ := eval% halfway 357659 1779748
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def prepared357659 : ℕ := eval% completeSeed 357659 1779748 halfway357659
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm62_0 : List ℕ := eval% spinMarkers 357659 1779748 1152 43 (spinSeed 357659 1779748 prepared357659)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach62_0 : Reach 357659 1779748 49536 (scaled 357659 1779748 (atIndex mm62_0 43)) := by
  apply spin_append (y:=atIndex mm62_0 0) (i:=43) (B:=1152) reach_start
  · iterate 43 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm62_1 : List ℕ := eval% spinMarkers 357659 1779748 1152 43 (atIndex mm62_0 43)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach62_1 : Reach 357659 1779748 99072 (scaled 357659 1779748 (atIndex mm62_1 43)) := by
  apply spin_append (i:=43) (B:=1152) reach62_0
  · iterate 43 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm62_2 : List ℕ := eval% spinMarkers 357659 1779748 1152 43 (atIndex mm62_1 43)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach62_2 : Reach 357659 1779748 148608 (scaled 357659 1779748 (atIndex mm62_2 43)) := by
  apply spin_append (i:=43) (B:=1152) reach62_1
  · iterate 43 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm62_3 : List ℕ := eval% spinMarkers 357659 1779748 1152 43 (atIndex mm62_2 43)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach62_3 : Reach 357659 1779748 198144 (scaled 357659 1779748 (atIndex mm62_3 43)) := by
  apply spin_append (i:=43) (B:=1152) reach62_2
  · iterate 43 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm62_4 : List ℕ := eval% spinMarkers 357659 1779748 1152 43 (atIndex mm62_3 43)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach62_4 : Reach 357659 1779748 247680 (scaled 357659 1779748 (atIndex mm62_4 43)) := by
  apply spin_append (i:=43) (B:=1152) reach62_3
  · iterate 43 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm62_5 : List ℕ := eval% spinMarkers 357659 1779748 1152 43 (atIndex mm62_4 43)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach62_5 : Reach 357659 1779748 297216 (scaled 357659 1779748 (atIndex mm62_5 43)) := by
  apply spin_append (i:=43) (B:=1152) reach62_4
  · iterate 43 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm62_6 : List ℕ := eval% spinMarkers 357659 1779748 1152 43 (atIndex mm62_5 43)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach62_6 : Reach 357659 1779748 346752 (scaled 357659 1779748 (atIndex mm62_6 43)) := by
  apply spin_append (i:=43) (B:=1152) reach62_5
  · iterate 43 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm62_7 : List ℕ := eval% spinMarkers 357659 1779748 1152 43 (atIndex mm62_6 43)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach62_7 : Reach 357659 1779748 396288 (scaled 357659 1779748 (atIndex mm62_7 43)) := by
  apply spin_append (i:=43) (B:=1152) reach62_6
  · iterate 43 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm62_8 : List ℕ := eval% spinMarkers 357659 1779748 1152 43 (atIndex mm62_7 43)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach62_8 : Reach 357659 1779748 445824 (scaled 357659 1779748 (atIndex mm62_8 43)) := by
  apply spin_append (i:=43) (B:=1152) reach62_7
  · iterate 43 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm62_9 : List ℕ := eval% spinMarkers 357659 1779748 1152 26 (atIndex mm62_8 43)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach62_9 : Reach 357659 1779748 475776 (scaled 357659 1779748 (atIndex mm62_9 26)) := by
  apply spin_append (i:=26) (B:=1152) reach62_8
  · iterate 26 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def halfway417643 : ℕ := eval% halfway 417643 1800787
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def prepared417643 : ℕ := eval% completeSeed 417643 1800787 halfway417643
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm63_0 : List ℕ := eval% spinMarkers 417643 1800787 1152 43 (spinSeed 417643 1800787 prepared417643)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach63_0 : Reach 417643 1800787 49536 (scaled 417643 1800787 (atIndex mm63_0 43)) := by
  apply spin_append (y:=atIndex mm63_0 0) (i:=43) (B:=1152) reach_start
  · iterate 43 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm63_1 : List ℕ := eval% spinMarkers 417643 1800787 1152 43 (atIndex mm63_0 43)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach63_1 : Reach 417643 1800787 99072 (scaled 417643 1800787 (atIndex mm63_1 43)) := by
  apply spin_append (i:=43) (B:=1152) reach63_0
  · iterate 43 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm63_2 : List ℕ := eval% spinMarkers 417643 1800787 1152 43 (atIndex mm63_1 43)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach63_2 : Reach 417643 1800787 148608 (scaled 417643 1800787 (atIndex mm63_2 43)) := by
  apply spin_append (i:=43) (B:=1152) reach63_1
  · iterate 43 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm63_3 : List ℕ := eval% spinMarkers 417643 1800787 1152 43 (atIndex mm63_2 43)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach63_3 : Reach 417643 1800787 198144 (scaled 417643 1800787 (atIndex mm63_3 43)) := by
  apply spin_append (i:=43) (B:=1152) reach63_2
  · iterate 43 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm63_4 : List ℕ := eval% spinMarkers 417643 1800787 1152 43 (atIndex mm63_3 43)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach63_4 : Reach 417643 1800787 247680 (scaled 417643 1800787 (atIndex mm63_4 43)) := by
  apply spin_append (i:=43) (B:=1152) reach63_3
  · iterate 43 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm63_5 : List ℕ := eval% spinMarkers 417643 1800787 1152 43 (atIndex mm63_4 43)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach63_5 : Reach 417643 1800787 297216 (scaled 417643 1800787 (atIndex mm63_5 43)) := by
  apply spin_append (i:=43) (B:=1152) reach63_4
  · iterate 43 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm63_6 : List ℕ := eval% spinMarkers 417643 1800787 1152 43 (atIndex mm63_5 43)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach63_6 : Reach 417643 1800787 346752 (scaled 417643 1800787 (atIndex mm63_6 43)) := by
  apply spin_append (i:=43) (B:=1152) reach63_5
  · iterate 43 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm63_7 : List ℕ := eval% spinMarkers 417643 1800787 1152 43 (atIndex mm63_6 43)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach63_7 : Reach 417643 1800787 396288 (scaled 417643 1800787 (atIndex mm63_7 43)) := by
  apply spin_append (i:=43) (B:=1152) reach63_6
  · iterate 43 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm63_8 : List ℕ := eval% spinMarkers 417643 1800787 1152 43 (atIndex mm63_7 43)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach63_8 : Reach 417643 1800787 445824 (scaled 417643 1800787 (atIndex mm63_8 43)) := by
  apply spin_append (i:=43) (B:=1152) reach63_7
  · iterate 43 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm63_9 : List ℕ := eval% spinMarkers 417643 1800787 1152 30 (atIndex mm63_8 43)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach63_9 : Reach 417643 1800787 480384 (scaled 417643 1800787 (atIndex mm63_9 30)) := by
  apply spin_append (i:=30) (B:=1152) reach63_8
  · iterate 30 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def proposal64 : ℕ := eval% canonical 345067 1876573
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm64_0 : List ℕ := eval% spinMarkers 345067 1876573 1024 48 (trim 345067 1876573 proposal64)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach64_0 : Reach 345067 1876573 49152 (scaled 345067 1876573 (atIndex mm64_0 48)) := by
  apply spin_append (y:=atIndex mm64_0 0) (i:=48) (B:=1024) reach_start
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm64_1 : List ℕ := eval% spinMarkers 345067 1876573 1024 48 (atIndex mm64_0 48)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach64_1 : Reach 345067 1876573 98304 (scaled 345067 1876573 (atIndex mm64_1 48)) := by
  apply spin_append (i:=48) (B:=1024) reach64_0
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm64_2 : List ℕ := eval% spinMarkers 345067 1876573 1024 48 (atIndex mm64_1 48)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach64_2 : Reach 345067 1876573 147456 (scaled 345067 1876573 (atIndex mm64_2 48)) := by
  apply spin_append (i:=48) (B:=1024) reach64_1
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm64_3 : List ℕ := eval% spinMarkers 345067 1876573 1024 48 (atIndex mm64_2 48)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach64_3 : Reach 345067 1876573 196608 (scaled 345067 1876573 (atIndex mm64_3 48)) := by
  apply spin_append (i:=48) (B:=1024) reach64_2
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm64_4 : List ℕ := eval% spinMarkers 345067 1876573 1024 48 (atIndex mm64_3 48)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach64_4 : Reach 345067 1876573 245760 (scaled 345067 1876573 (atIndex mm64_4 48)) := by
  apply spin_append (i:=48) (B:=1024) reach64_3
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm64_5 : List ℕ := eval% spinMarkers 345067 1876573 1024 48 (atIndex mm64_4 48)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach64_5 : Reach 345067 1876573 294912 (scaled 345067 1876573 (atIndex mm64_5 48)) := by
  apply spin_append (i:=48) (B:=1024) reach64_4
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm64_6 : List ℕ := eval% spinMarkers 345067 1876573 1024 48 (atIndex mm64_5 48)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach64_6 : Reach 345067 1876573 344064 (scaled 345067 1876573 (atIndex mm64_6 48)) := by
  apply spin_append (i:=48) (B:=1024) reach64_5
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm64_7 : List ℕ := eval% spinMarkers 345067 1876573 1024 48 (atIndex mm64_6 48)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach64_7 : Reach 345067 1876573 393216 (scaled 345067 1876573 (atIndex mm64_7 48)) := by
  apply spin_append (i:=48) (B:=1024) reach64_6
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm64_8 : List ℕ := eval% spinMarkers 345067 1876573 1024 48 (atIndex mm64_7 48)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach64_8 : Reach 345067 1876573 442368 (scaled 345067 1876573 (atIndex mm64_8 48)) := by
  apply spin_append (i:=48) (B:=1024) reach64_7
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm64_9 : List ℕ := eval% spinMarkers 345067 1876573 1024 31 (atIndex mm64_8 48)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach64_9 : Reach 345067 1876573 474112 (scaled 345067 1876573 (atIndex mm64_9 31)) := by
  apply spin_append (i:=31) (B:=1024) reach64_8
  · iterate 31 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def proposal65 : ℕ := eval% canonical 467917 1993429
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm65_0 : List ℕ := eval% spinMarkers 467917 1993429 1024 48 (trim 467917 1993429 proposal65)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach65_0 : Reach 467917 1993429 49152 (scaled 467917 1993429 (atIndex mm65_0 48)) := by
  apply spin_append (y:=atIndex mm65_0 0) (i:=48) (B:=1024) reach_start
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm65_1 : List ℕ := eval% spinMarkers 467917 1993429 1024 48 (atIndex mm65_0 48)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach65_1 : Reach 467917 1993429 98304 (scaled 467917 1993429 (atIndex mm65_1 48)) := by
  apply spin_append (i:=48) (B:=1024) reach65_0
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm65_2 : List ℕ := eval% spinMarkers 467917 1993429 1024 48 (atIndex mm65_1 48)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach65_2 : Reach 467917 1993429 147456 (scaled 467917 1993429 (atIndex mm65_2 48)) := by
  apply spin_append (i:=48) (B:=1024) reach65_1
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm65_3 : List ℕ := eval% spinMarkers 467917 1993429 1024 48 (atIndex mm65_2 48)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach65_3 : Reach 467917 1993429 196608 (scaled 467917 1993429 (atIndex mm65_3 48)) := by
  apply spin_append (i:=48) (B:=1024) reach65_2
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm65_4 : List ℕ := eval% spinMarkers 467917 1993429 1024 48 (atIndex mm65_3 48)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach65_4 : Reach 467917 1993429 245760 (scaled 467917 1993429 (atIndex mm65_4 48)) := by
  apply spin_append (i:=48) (B:=1024) reach65_3
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm65_5 : List ℕ := eval% spinMarkers 467917 1993429 1024 48 (atIndex mm65_4 48)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach65_5 : Reach 467917 1993429 294912 (scaled 467917 1993429 (atIndex mm65_5 48)) := by
  apply spin_append (i:=48) (B:=1024) reach65_4
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm65_6 : List ℕ := eval% spinMarkers 467917 1993429 1024 48 (atIndex mm65_5 48)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach65_6 : Reach 467917 1993429 344064 (scaled 467917 1993429 (atIndex mm65_6 48)) := by
  apply spin_append (i:=48) (B:=1024) reach65_5
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm65_7 : List ℕ := eval% spinMarkers 467917 1993429 1024 48 (atIndex mm65_6 48)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach65_7 : Reach 467917 1993429 393216 (scaled 467917 1993429 (atIndex mm65_7 48)) := by
  apply spin_append (i:=48) (B:=1024) reach65_6
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm65_8 : List ℕ := eval% spinMarkers 467917 1993429 1024 48 (atIndex mm65_7 48)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach65_8 : Reach 467917 1993429 442368 (scaled 467917 1993429 (atIndex mm65_8 48)) := by
  apply spin_append (i:=48) (B:=1024) reach65_7
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm65_9 : List ℕ := eval% spinMarkers 467917 1993429 1024 48 (atIndex mm65_8 48)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach65_9 : Reach 467917 1993429 491520 (scaled 467917 1993429 (atIndex mm65_9 48)) := by
  apply spin_append (i:=48) (B:=1024) reach65_8
  · iterate 48 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm65_10 : List ℕ := eval% spinMarkers 467917 1993429 1024 11 (atIndex mm65_9 48)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach65_10 : Reach 467917 1993429 502784 (scaled 467917 1993429 (atIndex mm65_10 11)) := by
  apply spin_append (i:=11) (B:=1024) reach65_9
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def proposal66 : ℕ := eval% trim 196597 2178109 (canonical 196597 2178109)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm66_0 : List ℕ := eval% spinMarkers 196597 2178109 896 55 proposal66
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach66_0 : Reach 196597 2178109 49280 (scaled 196597 2178109 (atIndex mm66_0 55)) := by
  apply spin_append (y:=atIndex mm66_0 0) (i:=55) (B:=896) reach_start
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm66_1 : List ℕ := eval% spinMarkers 196597 2178109 896 55 (atIndex mm66_0 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach66_1 : Reach 196597 2178109 98560 (scaled 196597 2178109 (atIndex mm66_1 55)) := by
  apply spin_append (i:=55) (B:=896) reach66_0
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm66_2 : List ℕ := eval% spinMarkers 196597 2178109 896 55 (atIndex mm66_1 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach66_2 : Reach 196597 2178109 147840 (scaled 196597 2178109 (atIndex mm66_2 55)) := by
  apply spin_append (i:=55) (B:=896) reach66_1
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm66_3 : List ℕ := eval% spinMarkers 196597 2178109 896 55 (atIndex mm66_2 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach66_3 : Reach 196597 2178109 197120 (scaled 196597 2178109 (atIndex mm66_3 55)) := by
  apply spin_append (i:=55) (B:=896) reach66_2
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm66_4 : List ℕ := eval% spinMarkers 196597 2178109 896 55 (atIndex mm66_3 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach66_4 : Reach 196597 2178109 246400 (scaled 196597 2178109 (atIndex mm66_4 55)) := by
  apply spin_append (i:=55) (B:=896) reach66_3
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm66_5 : List ℕ := eval% spinMarkers 196597 2178109 896 55 (atIndex mm66_4 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach66_5 : Reach 196597 2178109 295680 (scaled 196597 2178109 (atIndex mm66_5 55)) := by
  apply spin_append (i:=55) (B:=896) reach66_4
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def middle66 : ℕ := eval% atIndex mm66_5 55
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm66_6 : List ℕ := eval% spinMarkers 196597 2178109 896 55 middle66
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment66_6 : SpinChain 196597 2178109 896 mm66_6 55 := by
  iterate 55 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach66_6 : Reach 196597 2178109 344960 (scaled 196597 2178109 (atIndex mm66_6 55)) := by
  apply spin_append (i:=55) (B:=896) reach66_5
  · exact segment66_6
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm66_7 : List ℕ := eval% spinMarkers 196597 2178109 896 55 (atIndex mm66_6 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment66_7 : SpinChain 196597 2178109 896 mm66_7 55 := by
  iterate 55 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach66_7 : Reach 196597 2178109 394240 (scaled 196597 2178109 (atIndex mm66_7 55)) := by
  apply spin_append (i:=55) (B:=896) reach66_6
  · exact segment66_7
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm66_8 : List ℕ := eval% spinMarkers 196597 2178109 896 55 (atIndex mm66_7 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment66_8 : SpinChain 196597 2178109 896 mm66_8 55 := by
  iterate 55 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach66_8 : Reach 196597 2178109 443520 (scaled 196597 2178109 (atIndex mm66_8 55)) := by
  apply spin_append (i:=55) (B:=896) reach66_7
  · exact segment66_8
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm66_9 : List ℕ := eval% spinMarkers 196597 2178109 896 55 (atIndex mm66_8 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment66_9 : SpinChain 196597 2178109 896 mm66_9 55 := by
  iterate 55 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach66_9 : Reach 196597 2178109 492800 (scaled 196597 2178109 (atIndex mm66_9 55)) := by
  apply spin_append (i:=55) (B:=896) reach66_8
  · exact segment66_9
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm66_10 : List ℕ := eval% spinMarkers 196597 2178109 896 55 (atIndex mm66_9 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment66_10 : SpinChain 196597 2178109 896 mm66_10 55 := by
  iterate 55 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach66_10 : Reach 196597 2178109 542080 (scaled 196597 2178109 (atIndex mm66_10 55)) := by
  apply spin_append (i:=55) (B:=896) reach66_9
  · exact segment66_10
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm66_11 : List ℕ := eval% spinMarkers 196597 2178109 896 8 (atIndex mm66_10 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment66_11 : SpinChain 196597 2178109 896 mm66_11 8 := by
  iterate 8 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach66_11 : Reach 196597 2178109 549248 (scaled 196597 2178109 (atIndex mm66_11 8)) := by
  apply spin_append (i:=8) (B:=896) reach66_10
  · exact segment66_11
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def proposal67 : ℕ := eval% trim 114487 2198389 (canonical 114487 2198389)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm67_0 : List ℕ := eval% spinMarkers 114487 2198389 896 55 proposal67
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach67_0 : Reach 114487 2198389 49280 (scaled 114487 2198389 (atIndex mm67_0 55)) := by
  apply spin_append (y:=atIndex mm67_0 0) (i:=55) (B:=896) reach_start
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm67_1 : List ℕ := eval% spinMarkers 114487 2198389 896 55 (atIndex mm67_0 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach67_1 : Reach 114487 2198389 98560 (scaled 114487 2198389 (atIndex mm67_1 55)) := by
  apply spin_append (i:=55) (B:=896) reach67_0
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm67_2 : List ℕ := eval% spinMarkers 114487 2198389 896 55 (atIndex mm67_1 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach67_2 : Reach 114487 2198389 147840 (scaled 114487 2198389 (atIndex mm67_2 55)) := by
  apply spin_append (i:=55) (B:=896) reach67_1
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm67_3 : List ℕ := eval% spinMarkers 114487 2198389 896 55 (atIndex mm67_2 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach67_3 : Reach 114487 2198389 197120 (scaled 114487 2198389 (atIndex mm67_3 55)) := by
  apply spin_append (i:=55) (B:=896) reach67_2
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm67_4 : List ℕ := eval% spinMarkers 114487 2198389 896 55 (atIndex mm67_3 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach67_4 : Reach 114487 2198389 246400 (scaled 114487 2198389 (atIndex mm67_4 55)) := by
  apply spin_append (i:=55) (B:=896) reach67_3
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm67_5 : List ℕ := eval% spinMarkers 114487 2198389 896 55 (atIndex mm67_4 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach67_5 : Reach 114487 2198389 295680 (scaled 114487 2198389 (atIndex mm67_5 55)) := by
  apply spin_append (i:=55) (B:=896) reach67_4
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def middle67 : ℕ := eval% atIndex mm67_5 55
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm67_6 : List ℕ := eval% spinMarkers 114487 2198389 896 55 middle67
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment67_6 : SpinChain 114487 2198389 896 mm67_6 55 := by
  iterate 55 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach67_6 : Reach 114487 2198389 344960 (scaled 114487 2198389 (atIndex mm67_6 55)) := by
  apply spin_append (i:=55) (B:=896) reach67_5
  · exact segment67_6
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm67_7 : List ℕ := eval% spinMarkers 114487 2198389 896 55 (atIndex mm67_6 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment67_7 : SpinChain 114487 2198389 896 mm67_7 55 := by
  iterate 55 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach67_7 : Reach 114487 2198389 394240 (scaled 114487 2198389 (atIndex mm67_7 55)) := by
  apply spin_append (i:=55) (B:=896) reach67_6
  · exact segment67_7
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm67_8 : List ℕ := eval% spinMarkers 114487 2198389 896 55 (atIndex mm67_7 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment67_8 : SpinChain 114487 2198389 896 mm67_8 55 := by
  iterate 55 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach67_8 : Reach 114487 2198389 443520 (scaled 114487 2198389 (atIndex mm67_8 55)) := by
  apply spin_append (i:=55) (B:=896) reach67_7
  · exact segment67_8
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm67_9 : List ℕ := eval% spinMarkers 114487 2198389 896 55 (atIndex mm67_8 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment67_9 : SpinChain 114487 2198389 896 mm67_9 55 := by
  iterate 55 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach67_9 : Reach 114487 2198389 492800 (scaled 114487 2198389 (atIndex mm67_9 55)) := by
  apply spin_append (i:=55) (B:=896) reach67_8
  · exact segment67_9
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm67_10 : List ℕ := eval% spinMarkers 114487 2198389 896 55 (atIndex mm67_9 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment67_10 : SpinChain 114487 2198389 896 mm67_10 55 := by
  iterate 55 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach67_10 : Reach 114487 2198389 542080 (scaled 114487 2198389 (atIndex mm67_10 55)) := by
  apply spin_append (i:=55) (B:=896) reach67_9
  · exact segment67_10
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm67_11 : List ℕ := eval% spinMarkers 114487 2198389 896 13 (atIndex mm67_10 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment67_11 : SpinChain 114487 2198389 896 mm67_11 13 := by
  iterate 13 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach67_11 : Reach 114487 2198389 553728 (scaled 114487 2198389 (atIndex mm67_11 13)) := by
  apply spin_append (i:=13) (B:=896) reach67_10
  · exact segment67_11
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def proposal68 : ℕ := eval% trim 450457 2307905 (canonical 450457 2307905)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm68_0 : List ℕ := eval% spinMarkers 450457 2307905 896 55 proposal68
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach68_0 : Reach 450457 2307905 49280 (scaled 450457 2307905 (atIndex mm68_0 55)) := by
  apply spin_append (y:=atIndex mm68_0 0) (i:=55) (B:=896) reach_start
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm68_1 : List ℕ := eval% spinMarkers 450457 2307905 896 55 (atIndex mm68_0 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach68_1 : Reach 450457 2307905 98560 (scaled 450457 2307905 (atIndex mm68_1 55)) := by
  apply spin_append (i:=55) (B:=896) reach68_0
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm68_2 : List ℕ := eval% spinMarkers 450457 2307905 896 55 (atIndex mm68_1 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach68_2 : Reach 450457 2307905 147840 (scaled 450457 2307905 (atIndex mm68_2 55)) := by
  apply spin_append (i:=55) (B:=896) reach68_1
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm68_3 : List ℕ := eval% spinMarkers 450457 2307905 896 55 (atIndex mm68_2 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach68_3 : Reach 450457 2307905 197120 (scaled 450457 2307905 (atIndex mm68_3 55)) := by
  apply spin_append (i:=55) (B:=896) reach68_2
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm68_4 : List ℕ := eval% spinMarkers 450457 2307905 896 55 (atIndex mm68_3 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach68_4 : Reach 450457 2307905 246400 (scaled 450457 2307905 (atIndex mm68_4 55)) := by
  apply spin_append (i:=55) (B:=896) reach68_3
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm68_5 : List ℕ := eval% spinMarkers 450457 2307905 896 55 (atIndex mm68_4 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach68_5 : Reach 450457 2307905 295680 (scaled 450457 2307905 (atIndex mm68_5 55)) := by
  apply spin_append (i:=55) (B:=896) reach68_4
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm68_6 : List ℕ := eval% spinMarkers 450457 2307905 896 55 (atIndex mm68_5 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach68_6 : Reach 450457 2307905 344960 (scaled 450457 2307905 (atIndex mm68_6 55)) := by
  apply spin_append (i:=55) (B:=896) reach68_5
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def middle68 : ℕ := eval% atIndex mm68_6 55
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm68_7 : List ℕ := eval% spinMarkers 450457 2307905 896 55 middle68
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment68_7 : SpinChain 450457 2307905 896 mm68_7 55 := by
  iterate 55 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach68_7 : Reach 450457 2307905 394240 (scaled 450457 2307905 (atIndex mm68_7 55)) := by
  apply spin_append (i:=55) (B:=896) reach68_6
  · exact segment68_7
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm68_8 : List ℕ := eval% spinMarkers 450457 2307905 896 55 (atIndex mm68_7 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment68_8 : SpinChain 450457 2307905 896 mm68_8 55 := by
  iterate 55 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach68_8 : Reach 450457 2307905 443520 (scaled 450457 2307905 (atIndex mm68_8 55)) := by
  apply spin_append (i:=55) (B:=896) reach68_7
  · exact segment68_8
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm68_9 : List ℕ := eval% spinMarkers 450457 2307905 896 55 (atIndex mm68_8 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment68_9 : SpinChain 450457 2307905 896 mm68_9 55 := by
  iterate 55 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach68_9 : Reach 450457 2307905 492800 (scaled 450457 2307905 (atIndex mm68_9 55)) := by
  apply spin_append (i:=55) (B:=896) reach68_8
  · exact segment68_9
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm68_10 : List ℕ := eval% spinMarkers 450457 2307905 896 55 (atIndex mm68_9 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment68_10 : SpinChain 450457 2307905 896 mm68_10 55 := by
  iterate 55 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach68_10 : Reach 450457 2307905 542080 (scaled 450457 2307905 (atIndex mm68_10 55)) := by
  apply spin_append (i:=55) (B:=896) reach68_9
  · exact segment68_10
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm68_11 : List ℕ := eval% spinMarkers 450457 2307905 896 44 (atIndex mm68_10 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment68_11 : SpinChain 450457 2307905 896 mm68_11 44 := by
  iterate 44 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach68_11 : Reach 450457 2307905 581504 (scaled 450457 2307905 (atIndex mm68_11 44)) := by
  apply spin_append (i:=44) (B:=896) reach68_10
  · exact segment68_11
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def proposal69 : ℕ := eval% trim 275293 2335007 (canonical 275293 2335007)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm69_0 : List ℕ := eval% spinMarkers 275293 2335007 896 55 proposal69
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach69_0 : Reach 275293 2335007 49280 (scaled 275293 2335007 (atIndex mm69_0 55)) := by
  apply spin_append (y:=atIndex mm69_0 0) (i:=55) (B:=896) reach_start
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm69_1 : List ℕ := eval% spinMarkers 275293 2335007 896 55 (atIndex mm69_0 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach69_1 : Reach 275293 2335007 98560 (scaled 275293 2335007 (atIndex mm69_1 55)) := by
  apply spin_append (i:=55) (B:=896) reach69_0
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm69_2 : List ℕ := eval% spinMarkers 275293 2335007 896 55 (atIndex mm69_1 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach69_2 : Reach 275293 2335007 147840 (scaled 275293 2335007 (atIndex mm69_2 55)) := by
  apply spin_append (i:=55) (B:=896) reach69_1
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm69_3 : List ℕ := eval% spinMarkers 275293 2335007 896 55 (atIndex mm69_2 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach69_3 : Reach 275293 2335007 197120 (scaled 275293 2335007 (atIndex mm69_3 55)) := by
  apply spin_append (i:=55) (B:=896) reach69_2
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm69_4 : List ℕ := eval% spinMarkers 275293 2335007 896 55 (atIndex mm69_3 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach69_4 : Reach 275293 2335007 246400 (scaled 275293 2335007 (atIndex mm69_4 55)) := by
  apply spin_append (i:=55) (B:=896) reach69_3
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm69_5 : List ℕ := eval% spinMarkers 275293 2335007 896 55 (atIndex mm69_4 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach69_5 : Reach 275293 2335007 295680 (scaled 275293 2335007 (atIndex mm69_5 55)) := by
  apply spin_append (i:=55) (B:=896) reach69_4
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm69_6 : List ℕ := eval% spinMarkers 275293 2335007 896 55 (atIndex mm69_5 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach69_6 : Reach 275293 2335007 344960 (scaled 275293 2335007 (atIndex mm69_6 55)) := by
  apply spin_append (i:=55) (B:=896) reach69_5
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def middle69 : ℕ := eval% atIndex mm69_6 55
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm69_7 : List ℕ := eval% spinMarkers 275293 2335007 896 55 middle69
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment69_7 : SpinChain 275293 2335007 896 mm69_7 55 := by
  iterate 55 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach69_7 : Reach 275293 2335007 394240 (scaled 275293 2335007 (atIndex mm69_7 55)) := by
  apply spin_append (i:=55) (B:=896) reach69_6
  · exact segment69_7
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm69_8 : List ℕ := eval% spinMarkers 275293 2335007 896 55 (atIndex mm69_7 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment69_8 : SpinChain 275293 2335007 896 mm69_8 55 := by
  iterate 55 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach69_8 : Reach 275293 2335007 443520 (scaled 275293 2335007 (atIndex mm69_8 55)) := by
  apply spin_append (i:=55) (B:=896) reach69_7
  · exact segment69_8
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm69_9 : List ℕ := eval% spinMarkers 275293 2335007 896 55 (atIndex mm69_8 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment69_9 : SpinChain 275293 2335007 896 mm69_9 55 := by
  iterate 55 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach69_9 : Reach 275293 2335007 492800 (scaled 275293 2335007 (atIndex mm69_9 55)) := by
  apply spin_append (i:=55) (B:=896) reach69_8
  · exact segment69_9
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm69_10 : List ℕ := eval% spinMarkers 275293 2335007 896 55 (atIndex mm69_9 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment69_10 : SpinChain 275293 2335007 896 mm69_10 55 := by
  iterate 55 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach69_10 : Reach 275293 2335007 542080 (scaled 275293 2335007 (atIndex mm69_10 55)) := by
  apply spin_append (i:=55) (B:=896) reach69_9
  · exact segment69_10
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm69_11 : List ℕ := eval% spinMarkers 275293 2335007 896 52 (atIndex mm69_10 55)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment69_11 : SpinChain 275293 2335007 896 mm69_11 52 := by
  iterate 52 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach69_11 : Reach 275293 2335007 588672 (scaled 275293 2335007 (atIndex mm69_11 52)) := by
  apply spin_append (i:=52) (B:=896) reach69_10
  · exact segment69_11
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def proposal70 : ℕ := eval% trim 26773 2465343 (canonical 26773 2465343)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm70_0 : List ℕ := eval% spinMarkers 26773 2465343 768 65 proposal70
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach70_0 : Reach 26773 2465343 49920 (scaled 26773 2465343 (atIndex mm70_0 65)) := by
  apply spin_append (y:=atIndex mm70_0 0) (i:=65) (B:=768) reach_start
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm70_1 : List ℕ := eval% spinMarkers 26773 2465343 768 65 (atIndex mm70_0 65)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach70_1 : Reach 26773 2465343 99840 (scaled 26773 2465343 (atIndex mm70_1 65)) := by
  apply spin_append (i:=65) (B:=768) reach70_0
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm70_2 : List ℕ := eval% spinMarkers 26773 2465343 768 65 (atIndex mm70_1 65)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach70_2 : Reach 26773 2465343 149760 (scaled 26773 2465343 (atIndex mm70_2 65)) := by
  apply spin_append (i:=65) (B:=768) reach70_1
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm70_3 : List ℕ := eval% spinMarkers 26773 2465343 768 65 (atIndex mm70_2 65)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach70_3 : Reach 26773 2465343 199680 (scaled 26773 2465343 (atIndex mm70_3 65)) := by
  apply spin_append (i:=65) (B:=768) reach70_2
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm70_4 : List ℕ := eval% spinMarkers 26773 2465343 768 65 (atIndex mm70_3 65)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach70_4 : Reach 26773 2465343 249600 (scaled 26773 2465343 (atIndex mm70_4 65)) := by
  apply spin_append (i:=65) (B:=768) reach70_3
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm70_5 : List ℕ := eval% spinMarkers 26773 2465343 768 65 (atIndex mm70_4 65)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach70_5 : Reach 26773 2465343 299520 (scaled 26773 2465343 (atIndex mm70_5 65)) := by
  apply spin_append (i:=65) (B:=768) reach70_4
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm70_6 : List ℕ := eval% spinMarkers 26773 2465343 768 65 (atIndex mm70_5 65)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach70_6 : Reach 26773 2465343 349440 (scaled 26773 2465343 (atIndex mm70_6 65)) := by
  apply spin_append (i:=65) (B:=768) reach70_5
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm70_7 : List ℕ := eval% spinMarkers 26773 2465343 768 65 (atIndex mm70_6 65)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach70_7 : Reach 26773 2465343 399360 (scaled 26773 2465343 (atIndex mm70_7 65)) := by
  apply spin_append (i:=65) (B:=768) reach70_6
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm70_8 : List ℕ := eval% spinMarkers 26773 2465343 768 65 (atIndex mm70_7 65)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach70_8 : Reach 26773 2465343 449280 (scaled 26773 2465343 (atIndex mm70_8 65)) := by
  apply spin_append (i:=65) (B:=768) reach70_7
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def middle70 : ℕ := eval% atIndex mm70_8 65
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm70_9 : List ℕ := eval% spinMarkers 26773 2465343 768 65 middle70
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment70_9 : SpinChain 26773 2465343 768 mm70_9 65 := by
  iterate 65 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach70_9 : Reach 26773 2465343 499200 (scaled 26773 2465343 (atIndex mm70_9 65)) := by
  apply spin_append (i:=65) (B:=768) reach70_8
  · exact segment70_9
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm70_10 : List ℕ := eval% spinMarkers 26773 2465343 768 65 (atIndex mm70_9 65)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment70_10 : SpinChain 26773 2465343 768 mm70_10 65 := by
  iterate 65 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach70_10 : Reach 26773 2465343 549120 (scaled 26773 2465343 (atIndex mm70_10 65)) := by
  apply spin_append (i:=65) (B:=768) reach70_9
  · exact segment70_10
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm70_11 : List ℕ := eval% spinMarkers 26773 2465343 768 65 (atIndex mm70_10 65)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment70_11 : SpinChain 26773 2465343 768 mm70_11 65 := by
  iterate 65 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach70_11 : Reach 26773 2465343 599040 (scaled 26773 2465343 (atIndex mm70_11 65)) := by
  apply spin_append (i:=65) (B:=768) reach70_10
  · exact segment70_11
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm70_12 : List ℕ := eval% spinMarkers 26773 2465343 768 29 (atIndex mm70_11 65)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment70_12 : SpinChain 26773 2465343 768 mm70_12 29 := by
  iterate 29 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach70_12 : Reach 26773 2465343 621312 (scaled 26773 2465343 (atIndex mm70_12 29)) := by
  apply spin_append (i:=29) (B:=768) reach70_11
  · exact segment70_12
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def proposal71 : ℕ := eval% trim 342673 2639439 (canonical 342673 2639439)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm71_0 : List ℕ := eval% spinMarkers 342673 2639439 768 65 proposal71
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach71_0 : Reach 342673 2639439 49920 (scaled 342673 2639439 (atIndex mm71_0 65)) := by
  apply spin_append (y:=atIndex mm71_0 0) (i:=65) (B:=768) reach_start
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm71_1 : List ℕ := eval% spinMarkers 342673 2639439 768 65 (atIndex mm71_0 65)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach71_1 : Reach 342673 2639439 99840 (scaled 342673 2639439 (atIndex mm71_1 65)) := by
  apply spin_append (i:=65) (B:=768) reach71_0
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm71_2 : List ℕ := eval% spinMarkers 342673 2639439 768 65 (atIndex mm71_1 65)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach71_2 : Reach 342673 2639439 149760 (scaled 342673 2639439 (atIndex mm71_2 65)) := by
  apply spin_append (i:=65) (B:=768) reach71_1
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm71_3 : List ℕ := eval% spinMarkers 342673 2639439 768 65 (atIndex mm71_2 65)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach71_3 : Reach 342673 2639439 199680 (scaled 342673 2639439 (atIndex mm71_3 65)) := by
  apply spin_append (i:=65) (B:=768) reach71_2
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm71_4 : List ℕ := eval% spinMarkers 342673 2639439 768 65 (atIndex mm71_3 65)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach71_4 : Reach 342673 2639439 249600 (scaled 342673 2639439 (atIndex mm71_4 65)) := by
  apply spin_append (i:=65) (B:=768) reach71_3
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm71_5 : List ℕ := eval% spinMarkers 342673 2639439 768 65 (atIndex mm71_4 65)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach71_5 : Reach 342673 2639439 299520 (scaled 342673 2639439 (atIndex mm71_5 65)) := by
  apply spin_append (i:=65) (B:=768) reach71_4
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm71_6 : List ℕ := eval% spinMarkers 342673 2639439 768 65 (atIndex mm71_5 65)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach71_6 : Reach 342673 2639439 349440 (scaled 342673 2639439 (atIndex mm71_6 65)) := by
  apply spin_append (i:=65) (B:=768) reach71_5
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm71_7 : List ℕ := eval% spinMarkers 342673 2639439 768 65 (atIndex mm71_6 65)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach71_7 : Reach 342673 2639439 399360 (scaled 342673 2639439 (atIndex mm71_7 65)) := by
  apply spin_append (i:=65) (B:=768) reach71_6
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm71_8 : List ℕ := eval% spinMarkers 342673 2639439 768 65 (atIndex mm71_7 65)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach71_8 : Reach 342673 2639439 449280 (scaled 342673 2639439 (atIndex mm71_8 65)) := by
  apply spin_append (i:=65) (B:=768) reach71_7
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm71_9 : List ℕ := eval% spinMarkers 342673 2639439 768 65 (atIndex mm71_8 65)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach71_9 : Reach 342673 2639439 499200 (scaled 342673 2639439 (atIndex mm71_9 65)) := by
  apply spin_append (i:=65) (B:=768) reach71_8
  · iterate 65 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def middle71 : ℕ := eval% atIndex mm71_9 65
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm71_10 : List ℕ := eval% spinMarkers 342673 2639439 768 65 middle71
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment71_10 : SpinChain 342673 2639439 768 mm71_10 65 := by
  iterate 65 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach71_10 : Reach 342673 2639439 549120 (scaled 342673 2639439 (atIndex mm71_10 65)) := by
  apply spin_append (i:=65) (B:=768) reach71_9
  · exact segment71_10
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm71_11 : List ℕ := eval% spinMarkers 342673 2639439 768 65 (atIndex mm71_10 65)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment71_11 : SpinChain 342673 2639439 768 mm71_11 65 := by
  iterate 65 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach71_11 : Reach 342673 2639439 599040 (scaled 342673 2639439 (atIndex mm71_11 65)) := by
  apply spin_append (i:=65) (B:=768) reach71_10
  · exact segment71_11
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm71_12 : List ℕ := eval% spinMarkers 342673 2639439 768 65 (atIndex mm71_11 65)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment71_12 : SpinChain 342673 2639439 768 mm71_12 65 := by
  iterate 65 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach71_12 : Reach 342673 2639439 648960 (scaled 342673 2639439 (atIndex mm71_12 65)) := by
  apply spin_append (i:=65) (B:=768) reach71_11
  · exact segment71_12
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm71_13 : List ℕ := eval% spinMarkers 342673 2639439 768 20 (atIndex mm71_12 65)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment71_13 : SpinChain 342673 2639439 768 mm71_13 20 := by
  iterate 20 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach71_13 : Reach 342673 2639439 664320 (scaled 342673 2639439 (atIndex mm71_13 20)) := by
  apply spin_append (i:=20) (B:=768) reach71_12
  · exact segment71_13
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def proposal72 : ℕ := eval% tuneStart 113983 3201175 (canonical 113983 3201175)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm72_0 : List ℕ := eval% spinMarkers 113983 3201175 640 78 proposal72
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_0 : Reach 113983 3201175 49920 (scaled 113983 3201175 (atIndex mm72_0 78)) := by
  apply spin_append (y:=atIndex mm72_0 0) (i:=78) (B:=640) reach_start
  · iterate 78 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm72_1 : List ℕ := eval% spinMarkers 113983 3201175 640 78 (atIndex mm72_0 78)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_1 : Reach 113983 3201175 99840 (scaled 113983 3201175 (atIndex mm72_1 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_0
  · iterate 78 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm72_2 : List ℕ := eval% spinMarkers 113983 3201175 640 78 (atIndex mm72_1 78)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_2 : Reach 113983 3201175 149760 (scaled 113983 3201175 (atIndex mm72_2 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_1
  · iterate 78 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm72_3 : List ℕ := eval% spinMarkers 113983 3201175 640 78 (atIndex mm72_2 78)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_3 : Reach 113983 3201175 199680 (scaled 113983 3201175 (atIndex mm72_3 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_2
  · iterate 78 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm72_4 : List ℕ := eval% spinMarkers 113983 3201175 640 78 (atIndex mm72_3 78)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_4 : Reach 113983 3201175 249600 (scaled 113983 3201175 (atIndex mm72_4 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_3
  · iterate 78 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def middle72 : ℕ := eval% atIndex mm72_4 78
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm72_5 : List ℕ := eval% spinMarkers 113983 3201175 640 78 middle72
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment72_5 : SpinChain 113983 3201175 640 mm72_5 78 := by
  iterate 78 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_5 : Reach 113983 3201175 299520 (scaled 113983 3201175 (atIndex mm72_5 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_4
  · exact segment72_5
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm72_6 : List ℕ := eval% spinMarkers 113983 3201175 640 78 (atIndex mm72_5 78)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment72_6 : SpinChain 113983 3201175 640 mm72_6 78 := by
  iterate 78 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_6 : Reach 113983 3201175 349440 (scaled 113983 3201175 (atIndex mm72_6 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_5
  · exact segment72_6
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm72_7 : List ℕ := eval% spinMarkers 113983 3201175 640 78 (atIndex mm72_6 78)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment72_7 : SpinChain 113983 3201175 640 mm72_7 78 := by
  iterate 78 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_7 : Reach 113983 3201175 399360 (scaled 113983 3201175 (atIndex mm72_7 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_6
  · exact segment72_7
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm72_8 : List ℕ := eval% spinMarkers 113983 3201175 640 78 (atIndex mm72_7 78)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment72_8 : SpinChain 113983 3201175 640 mm72_8 78 := by
  iterate 78 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_8 : Reach 113983 3201175 449280 (scaled 113983 3201175 (atIndex mm72_8 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_7
  · exact segment72_8
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def middle72x9 : ℕ := eval% atIndex mm72_8 78
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm72_9 : List ℕ := eval% spinMarkers 113983 3201175 640 78 middle72x9
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment72_9 : SpinChain 113983 3201175 640 mm72_9 78 := by
  iterate 78 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_9 : Reach 113983 3201175 499200 (scaled 113983 3201175 (atIndex mm72_9 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_8
  · exact segment72_9
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm72_10 : List ℕ := eval% spinMarkers 113983 3201175 640 78 (atIndex mm72_9 78)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment72_10 : SpinChain 113983 3201175 640 mm72_10 78 := by
  iterate 78 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_10 : Reach 113983 3201175 549120 (scaled 113983 3201175 (atIndex mm72_10 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_9
  · exact segment72_10
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm72_11 : List ℕ := eval% spinMarkers 113983 3201175 640 78 (atIndex mm72_10 78)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment72_11 : SpinChain 113983 3201175 640 mm72_11 78 := by
  iterate 78 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_11 : Reach 113983 3201175 599040 (scaled 113983 3201175 (atIndex mm72_11 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_10
  · exact segment72_11
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm72_12 : List ℕ := eval% spinMarkers 113983 3201175 640 78 (atIndex mm72_11 78)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment72_12 : SpinChain 113983 3201175 640 mm72_12 78 := by
  iterate 78 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_12 : Reach 113983 3201175 648960 (scaled 113983 3201175 (atIndex mm72_12 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_11
  · exact segment72_12
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def middle72x13 : ℕ := eval% atIndex mm72_12 78
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm72_13 : List ℕ := eval% spinMarkers 113983 3201175 640 78 middle72x13
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment72_13 : SpinChain 113983 3201175 640 mm72_13 78 := by
  iterate 78 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_13 : Reach 113983 3201175 698880 (scaled 113983 3201175 (atIndex mm72_13 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_12
  · exact segment72_13
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm72_14 : List ℕ := eval% spinMarkers 113983 3201175 640 78 (atIndex mm72_13 78)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment72_14 : SpinChain 113983 3201175 640 mm72_14 78 := by
  iterate 78 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_14 : Reach 113983 3201175 748800 (scaled 113983 3201175 (atIndex mm72_14 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_13
  · exact segment72_14
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm72_15 : List ℕ := eval% spinMarkers 113983 3201175 640 78 (atIndex mm72_14 78)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment72_15 : SpinChain 113983 3201175 640 mm72_15 78 := by
  iterate 78 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_15 : Reach 113983 3201175 798720 (scaled 113983 3201175 (atIndex mm72_15 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_14
  · exact segment72_15
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm72_16 : List ℕ := eval% spinMarkers 113983 3201175 640 4 (atIndex mm72_15 78)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment72_16 : SpinChain 113983 3201175 640 mm72_16 4 := by
  iterate 4 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_16 : Reach 113983 3201175 801280 (scaled 113983 3201175 (atIndex mm72_16 4)) := by
  apply spin_append (i:=4) (B:=640) reach72_15
  · exact segment72_16
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def proposal73 : ℕ := eval% tuneStart 191249 3417696 (canonical 191249 3417696)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm73_0 : List ℕ := eval% spinMarkers 191249 3417696 512 97 proposal73
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_0 : Reach 191249 3417696 49664 (scaled 191249 3417696 (atIndex mm73_0 97)) := by
  apply spin_append (y:=atIndex mm73_0 0) (i:=97) (B:=512) reach_start
  · iterate 97 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm73_1 : List ℕ := eval% spinMarkers 191249 3417696 512 97 (atIndex mm73_0 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment73_1 : SpinChain 191249 3417696 512 mm73_1 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_1 : Reach 191249 3417696 99328 (scaled 191249 3417696 (atIndex mm73_1 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_0
  · exact segment73_1
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm73_2 : List ℕ := eval% spinMarkers 191249 3417696 512 97 (atIndex mm73_1 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment73_2 : SpinChain 191249 3417696 512 mm73_2 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_2 : Reach 191249 3417696 148992 (scaled 191249 3417696 (atIndex mm73_2 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_1
  · exact segment73_2
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm73_3 : List ℕ := eval% spinMarkers 191249 3417696 512 97 (atIndex mm73_2 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment73_3 : SpinChain 191249 3417696 512 mm73_3 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_3 : Reach 191249 3417696 198656 (scaled 191249 3417696 (atIndex mm73_3 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_2
  · exact segment73_3
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm73_4 : List ℕ := eval% spinMarkers 191249 3417696 512 97 (atIndex mm73_3 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment73_4 : SpinChain 191249 3417696 512 mm73_4 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_4 : Reach 191249 3417696 248320 (scaled 191249 3417696 (atIndex mm73_4 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_3
  · exact segment73_4
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm73_5 : List ℕ := eval% spinMarkers 191249 3417696 512 97 (atIndex mm73_4 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment73_5 : SpinChain 191249 3417696 512 mm73_5 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_5 : Reach 191249 3417696 297984 (scaled 191249 3417696 (atIndex mm73_5 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_4
  · exact segment73_5
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm73_6 : List ℕ := eval% spinMarkers 191249 3417696 512 97 (atIndex mm73_5 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment73_6 : SpinChain 191249 3417696 512 mm73_6 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_6 : Reach 191249 3417696 347648 (scaled 191249 3417696 (atIndex mm73_6 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_5
  · exact segment73_6
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm73_7 : List ℕ := eval% spinMarkers 191249 3417696 512 97 (atIndex mm73_6 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment73_7 : SpinChain 191249 3417696 512 mm73_7 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_7 : Reach 191249 3417696 397312 (scaled 191249 3417696 (atIndex mm73_7 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_6
  · exact segment73_7
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm73_8 : List ℕ := eval% spinMarkers 191249 3417696 512 97 (atIndex mm73_7 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment73_8 : SpinChain 191249 3417696 512 mm73_8 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_8 : Reach 191249 3417696 446976 (scaled 191249 3417696 (atIndex mm73_8 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_7
  · exact segment73_8
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm73_9 : List ℕ := eval% spinMarkers 191249 3417696 512 97 (atIndex mm73_8 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment73_9 : SpinChain 191249 3417696 512 mm73_9 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_9 : Reach 191249 3417696 496640 (scaled 191249 3417696 (atIndex mm73_9 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_8
  · exact segment73_9
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm73_10 : List ℕ := eval% spinMarkers 191249 3417696 512 97 (atIndex mm73_9 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment73_10 : SpinChain 191249 3417696 512 mm73_10 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_10 : Reach 191249 3417696 546304 (scaled 191249 3417696 (atIndex mm73_10 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_9
  · exact segment73_10
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm73_11 : List ℕ := eval% spinMarkers 191249 3417696 512 97 (atIndex mm73_10 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment73_11 : SpinChain 191249 3417696 512 mm73_11 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_11 : Reach 191249 3417696 595968 (scaled 191249 3417696 (atIndex mm73_11 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_10
  · exact segment73_11
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm73_12 : List ℕ := eval% spinMarkers 191249 3417696 512 97 (atIndex mm73_11 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment73_12 : SpinChain 191249 3417696 512 mm73_12 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_12 : Reach 191249 3417696 645632 (scaled 191249 3417696 (atIndex mm73_12 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_11
  · exact segment73_12
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm73_13 : List ℕ := eval% spinMarkers 191249 3417696 512 97 (atIndex mm73_12 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment73_13 : SpinChain 191249 3417696 512 mm73_13 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_13 : Reach 191249 3417696 695296 (scaled 191249 3417696 (atIndex mm73_13 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_12
  · exact segment73_13
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm73_14 : List ℕ := eval% spinMarkers 191249 3417696 512 97 (atIndex mm73_13 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment73_14 : SpinChain 191249 3417696 512 mm73_14 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_14 : Reach 191249 3417696 744960 (scaled 191249 3417696 (atIndex mm73_14 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_13
  · exact segment73_14
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm73_15 : List ℕ := eval% spinMarkers 191249 3417696 512 97 (atIndex mm73_14 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment73_15 : SpinChain 191249 3417696 512 mm73_15 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_15 : Reach 191249 3417696 794624 (scaled 191249 3417696 (atIndex mm73_15 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_14
  · exact segment73_15
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm73_16 : List ℕ := eval% spinMarkers 191249 3417696 512 97 (atIndex mm73_15 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment73_16 : SpinChain 191249 3417696 512 mm73_16 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_16 : Reach 191249 3417696 844288 (scaled 191249 3417696 (atIndex mm73_16 97)) := by
  apply spin_append (i:=97) (B:=512) reach73_15
  · exact segment73_16
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm73_17 : List ℕ := eval% spinMarkers 191249 3417696 512 22 (atIndex mm73_16 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment73_17 : SpinChain 191249 3417696 512 mm73_17 22 := by
  iterate 22 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach73_17 : Reach 191249 3417696 855552 (scaled 191249 3417696 (atIndex mm73_17 22)) := by
  apply spin_append (i:=22) (B:=512) reach73_16
  · exact segment73_17
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def proposal74 : ℕ := eval% tuneStart 428639 3506452 (canonical 428639 3506452)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm74_0 : List ℕ := eval% spinMarkers 428639 3506452 512 97 proposal74
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_0 : Reach 428639 3506452 49664 (scaled 428639 3506452 (atIndex mm74_0 97)) := by
  apply spin_append (y:=atIndex mm74_0 0) (i:=97) (B:=512) reach_start
  · iterate 97 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm74_1 : List ℕ := eval% spinMarkers 428639 3506452 512 97 (atIndex mm74_0 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment74_1 : SpinChain 428639 3506452 512 mm74_1 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_1 : Reach 428639 3506452 99328 (scaled 428639 3506452 (atIndex mm74_1 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_0
  · exact segment74_1
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm74_2 : List ℕ := eval% spinMarkers 428639 3506452 512 97 (atIndex mm74_1 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment74_2 : SpinChain 428639 3506452 512 mm74_2 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_2 : Reach 428639 3506452 148992 (scaled 428639 3506452 (atIndex mm74_2 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_1
  · exact segment74_2
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm74_3 : List ℕ := eval% spinMarkers 428639 3506452 512 97 (atIndex mm74_2 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment74_3 : SpinChain 428639 3506452 512 mm74_3 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_3 : Reach 428639 3506452 198656 (scaled 428639 3506452 (atIndex mm74_3 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_2
  · exact segment74_3
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm74_4 : List ℕ := eval% spinMarkers 428639 3506452 512 97 (atIndex mm74_3 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment74_4 : SpinChain 428639 3506452 512 mm74_4 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_4 : Reach 428639 3506452 248320 (scaled 428639 3506452 (atIndex mm74_4 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_3
  · exact segment74_4
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm74_5 : List ℕ := eval% spinMarkers 428639 3506452 512 97 (atIndex mm74_4 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment74_5 : SpinChain 428639 3506452 512 mm74_5 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_5 : Reach 428639 3506452 297984 (scaled 428639 3506452 (atIndex mm74_5 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_4
  · exact segment74_5
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm74_6 : List ℕ := eval% spinMarkers 428639 3506452 512 97 (atIndex mm74_5 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment74_6 : SpinChain 428639 3506452 512 mm74_6 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_6 : Reach 428639 3506452 347648 (scaled 428639 3506452 (atIndex mm74_6 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_5
  · exact segment74_6
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm74_7 : List ℕ := eval% spinMarkers 428639 3506452 512 97 (atIndex mm74_6 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment74_7 : SpinChain 428639 3506452 512 mm74_7 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_7 : Reach 428639 3506452 397312 (scaled 428639 3506452 (atIndex mm74_7 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_6
  · exact segment74_7
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm74_8 : List ℕ := eval% spinMarkers 428639 3506452 512 97 (atIndex mm74_7 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment74_8 : SpinChain 428639 3506452 512 mm74_8 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_8 : Reach 428639 3506452 446976 (scaled 428639 3506452 (atIndex mm74_8 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_7
  · exact segment74_8
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm74_9 : List ℕ := eval% spinMarkers 428639 3506452 512 97 (atIndex mm74_8 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment74_9 : SpinChain 428639 3506452 512 mm74_9 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_9 : Reach 428639 3506452 496640 (scaled 428639 3506452 (atIndex mm74_9 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_8
  · exact segment74_9
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm74_10 : List ℕ := eval% spinMarkers 428639 3506452 512 97 (atIndex mm74_9 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment74_10 : SpinChain 428639 3506452 512 mm74_10 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_10 : Reach 428639 3506452 546304 (scaled 428639 3506452 (atIndex mm74_10 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_9
  · exact segment74_10
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm74_11 : List ℕ := eval% spinMarkers 428639 3506452 512 97 (atIndex mm74_10 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment74_11 : SpinChain 428639 3506452 512 mm74_11 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_11 : Reach 428639 3506452 595968 (scaled 428639 3506452 (atIndex mm74_11 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_10
  · exact segment74_11
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm74_12 : List ℕ := eval% spinMarkers 428639 3506452 512 97 (atIndex mm74_11 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment74_12 : SpinChain 428639 3506452 512 mm74_12 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_12 : Reach 428639 3506452 645632 (scaled 428639 3506452 (atIndex mm74_12 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_11
  · exact segment74_12
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm74_13 : List ℕ := eval% spinMarkers 428639 3506452 512 97 (atIndex mm74_12 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment74_13 : SpinChain 428639 3506452 512 mm74_13 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_13 : Reach 428639 3506452 695296 (scaled 428639 3506452 (atIndex mm74_13 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_12
  · exact segment74_13
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm74_14 : List ℕ := eval% spinMarkers 428639 3506452 512 97 (atIndex mm74_13 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment74_14 : SpinChain 428639 3506452 512 mm74_14 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_14 : Reach 428639 3506452 744960 (scaled 428639 3506452 (atIndex mm74_14 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_13
  · exact segment74_14
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm74_15 : List ℕ := eval% spinMarkers 428639 3506452 512 97 (atIndex mm74_14 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment74_15 : SpinChain 428639 3506452 512 mm74_15 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_15 : Reach 428639 3506452 794624 (scaled 428639 3506452 (atIndex mm74_15 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_14
  · exact segment74_15
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm74_16 : List ℕ := eval% spinMarkers 428639 3506452 512 97 (atIndex mm74_15 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment74_16 : SpinChain 428639 3506452 512 mm74_16 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_16 : Reach 428639 3506452 844288 (scaled 428639 3506452 (atIndex mm74_16 97)) := by
  apply spin_append (i:=97) (B:=512) reach74_15
  · exact segment74_16
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm74_17 : List ℕ := eval% spinMarkers 428639 3506452 512 65 (atIndex mm74_16 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment74_17 : SpinChain 428639 3506452 512 mm74_17 65 := by
  iterate 65 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_17 : Reach 428639 3506452 877568 (scaled 428639 3506452 (atIndex mm74_17 65)) := by
  apply spin_append (i:=65) (B:=512) reach74_16
  · exact segment74_17
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def proposal75 : ℕ := eval% tuneStart 485767 3609357 (canonical 485767 3609357)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm75_0 : List ℕ := eval% spinMarkers 485767 3609357 512 97 proposal75
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_0 : Reach 485767 3609357 49664 (scaled 485767 3609357 (atIndex mm75_0 97)) := by
  apply spin_append (y:=atIndex mm75_0 0) (i:=97) (B:=512) reach_start
  · iterate 97 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm75_1 : List ℕ := eval% spinMarkers 485767 3609357 512 97 (atIndex mm75_0 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment75_1 : SpinChain 485767 3609357 512 mm75_1 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_1 : Reach 485767 3609357 99328 (scaled 485767 3609357 (atIndex mm75_1 97)) := by
  apply spin_append (i:=97) (B:=512) reach75_0
  · exact segment75_1
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm75_2 : List ℕ := eval% spinMarkers 485767 3609357 512 97 (atIndex mm75_1 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment75_2 : SpinChain 485767 3609357 512 mm75_2 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_2 : Reach 485767 3609357 148992 (scaled 485767 3609357 (atIndex mm75_2 97)) := by
  apply spin_append (i:=97) (B:=512) reach75_1
  · exact segment75_2
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm75_3 : List ℕ := eval% spinMarkers 485767 3609357 512 97 (atIndex mm75_2 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment75_3 : SpinChain 485767 3609357 512 mm75_3 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_3 : Reach 485767 3609357 198656 (scaled 485767 3609357 (atIndex mm75_3 97)) := by
  apply spin_append (i:=97) (B:=512) reach75_2
  · exact segment75_3
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm75_4 : List ℕ := eval% spinMarkers 485767 3609357 512 97 (atIndex mm75_3 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment75_4 : SpinChain 485767 3609357 512 mm75_4 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_4 : Reach 485767 3609357 248320 (scaled 485767 3609357 (atIndex mm75_4 97)) := by
  apply spin_append (i:=97) (B:=512) reach75_3
  · exact segment75_4
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm75_5 : List ℕ := eval% spinMarkers 485767 3609357 512 97 (atIndex mm75_4 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment75_5 : SpinChain 485767 3609357 512 mm75_5 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_5 : Reach 485767 3609357 297984 (scaled 485767 3609357 (atIndex mm75_5 97)) := by
  apply spin_append (i:=97) (B:=512) reach75_4
  · exact segment75_5
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm75_6 : List ℕ := eval% spinMarkers 485767 3609357 512 97 (atIndex mm75_5 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment75_6 : SpinChain 485767 3609357 512 mm75_6 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_6 : Reach 485767 3609357 347648 (scaled 485767 3609357 (atIndex mm75_6 97)) := by
  apply spin_append (i:=97) (B:=512) reach75_5
  · exact segment75_6
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm75_7 : List ℕ := eval% spinMarkers 485767 3609357 512 97 (atIndex mm75_6 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem segment75_7 : SpinChain 485767 3609357 512 mm75_7 97 := by
  iterate 97 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach75_7 : Reach 485767 3609357 397312 (scaled 485767 3609357 (atIndex mm75_7 97)) := by
  apply spin_append (i:=97) (B:=512) reach75_6
  · exact segment75_7
  · decide +kernel
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm75_8 : List ℕ := eval% spinMarkers 485767 3609357 512 97 (atIndex mm75_7 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm75_9 : List ℕ := eval% spinMarkers 485767 3609357 512 97 (atIndex mm75_8 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm75_10 : List ℕ := eval% spinMarkers 485767 3609357 512 97 (atIndex mm75_9 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm75_11 : List ℕ := eval% spinMarkers 485767 3609357 512 97 (atIndex mm75_10 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm75_12 : List ℕ := eval% spinMarkers 485767 3609357 512 97 (atIndex mm75_11 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm75_13 : List ℕ := eval% spinMarkers 485767 3609357 512 97 (atIndex mm75_12 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm75_14 : List ℕ := eval% spinMarkers 485767 3609357 512 97 (atIndex mm75_13 97)
end RieselBatch

namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm75_15 : List ℕ := eval% spinMarkers 485767 3609357 512 97 (atIndex mm75_14 97)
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table504613 : List ℕ := eval% markers 504613 1136459 1536 214 (atIndex begin504613 32)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness504613 : Success 504613 := by
  apply resume_end 504613 1136459 1536 begin504613 table504613 32 214 began504613
  · iterate 214 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel
  · decide +kernel

def extraW50 : List ℕ := [504613]
theorem doneW50 : ∀ k ∈ extraW50, Success k := extend witness504613 (by simp)
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table500621 : List ℕ := eval% markers 500621 1138518 1536 215 (atIndex begin500621 32)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness500621 : Success 500621 := by
  apply resume_end 500621 1138518 1536 begin500621 table500621 32 215 began500621
  · iterate 215 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel
  · decide +kernel

def extraW51 : List ℕ := [500621]
theorem doneW51 : ∀ k ∈ extraW51, Success k := extend witness500621 (by simp)
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table350107 : List ℕ := eval% markers 350107 1144101 1536 216 (atIndex begin350107 32)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness350107 : Success 350107 := by
  apply resume_end 350107 1144101 1536 begin350107 table350107 32 216 began350107
  · iterate 216 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel
  · decide +kernel

def extraW52 : List ℕ := [350107]
theorem doneW52 : ∀ k ∈ extraW52, Success k := extend witness350107 (by simp)
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table152713 : List ℕ := eval% markers 152713 1154707 1536 218 (atIndex begin152713 32)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness152713 : Success 152713 := by
  apply resume_end 152713 1154707 1536 begin152713 table152713 32 218 began152713
  · iterate 218 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel
  · decide +kernel

def extraW53 : List ℕ := [152713]
theorem doneW53 : ∀ k ∈ extraW53, Success k := extend witness152713 (by simp)
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table71009 : List ℕ := eval% markers 71009 1185112 1536 225 (atIndex begin71009 32)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness71009 : Success 71009 := by
  apply resume_end 71009 1185112 1536 begin71009 table71009 32 225 began71009
  · iterate 225 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel
  · decide +kernel

def extraW54 : List ℕ := [71009]
theorem doneW54 : ∀ k ∈ extraW54, Success k := extend witness71009 (by simp)
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table502541 : List ℕ := eval% markers 502541 1199930 1536 228 (atIndex begin502541 32)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness502541 : Success 502541 := by
  apply resume_end 502541 1199930 1536 begin502541 table502541 32 228 began502541
  · iterate 228 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel
  · decide +kernel

def extraW55 : List ℕ := [502541]
theorem doneW55 : ∀ k ∈ extraW55, Success k := extend witness502541 (by simp)
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness192089 : Success 192089 := by
  apply final_end 192089 1395688 72 _ _ reach56_7
  decide +kernel

def extraW56 : List ℕ := [192089]
theorem doneW56 : ∀ k ∈ extraW56, Success k := extend witness192089 (by simp)
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness149797 : Success 149797 := by
  apply final_end 149797 1414137 53 _ _ reach57_7
  decide +kernel

def extraW57 : List ℕ := [149797]
theorem doneW57 : ∀ k ∈ extraW57, Success k := extend witness149797 (by simp)
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness325627 : Success 325627 := by
  apply final_end 325627 1472117 109 _ _ reach58_17
  decide +kernel

def extraW58 : List ℕ := [325627]
theorem doneW58 : ∀ k ∈ extraW58, Success k := extend witness325627 (by simp)
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness234847 : Success 234847 := by
  apply final_end 234847 1535589 61 _ _ reach59_18
  decide +kernel

def extraW59 : List ℕ := [234847]
theorem doneW59 : ∀ k ∈ extraW59, Success k := extend witness234847 (by simp)
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness110413 : Success 110413 := by
  apply final_end 110413 1591999 60 _ _ reach60_8
  decide +kernel

def extraW60 : List ℕ := [110413]
theorem doneW60 : ∀ k ∈ extraW60, Success k := extend witness110413 (by simp)
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness469949 : Success 469949 := by
  apply final_end 469949 1649228 123 _ _ reach61_8
  decide +kernel

def extraW61 : List ℕ := [469949]
theorem doneW61 : ∀ k ∈ extraW61, Success k := extend witness469949 (by simp)
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness357659 : Success 357659 := by
  apply final_end 357659 1779748 89 _ _ reach62_9
  decide +kernel

def extraW62 : List ℕ := [357659]
theorem doneW62 : ∀ k ∈ extraW62, Success k := extend witness357659 (by simp)
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness417643 : Success 417643 := by
  apply final_end 417643 1800787 94 _ _ reach63_9
  decide +kernel

def extraW63 : List ℕ := [417643]
theorem doneW63 : ∀ k ∈ extraW63, Success k := extend witness417643 (by simp)
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness345067 : Success 345067 := by
  apply quarter_end 345067 1876573 88 _ _ reach64_9
  decide +kernel

def extraW64 : List ℕ := [345067]
theorem doneW64 : ∀ k ∈ extraW64, Success k := extend witness345067 (by simp)
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness467917 : Success 467917 := by
  apply quarter_end 467917 1993429 97 _ _ reach65_10
  decide +kernel

def extraW65 : List ℕ := [467917]
theorem doneW65 : ∀ k ∈ extraW65, Success k := extend witness467917 (by simp)
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness196597 : Success 196597 := by
  apply quarter_end 196597 2178109 73 _ _ reach66_11
  decide +kernel

def extraW66 : List ℕ := [196597]
theorem doneW66 : ∀ k ∈ extraW66, Success k := extend witness196597 (by simp)
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness114487 : Success 114487 := by
  apply quarter_end 114487 2198389 61 _ _ reach67_11
  decide +kernel

def extraW67 : List ℕ := [114487]
theorem doneW67 : ∀ k ∈ extraW67, Success k := extend witness114487 (by simp)
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness450457 : Success 450457 := by
  apply quarter_end 450457 2307905 121 _ _ reach68_11
  decide +kernel

def extraW68 : List ℕ := [450457]
theorem doneW68 : ∀ k ∈ extraW68, Success k := extend witness450457 (by simp)
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness275293 : Success 275293 := by
  apply quarter_end 275293 2335007 103 _ _ reach69_11
  decide +kernel

def extraW69 : List ℕ := [275293]
theorem doneW69 : ∀ k ∈ extraW69, Success k := extend witness275293 (by simp)
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness26773 : Success 26773 := by
  apply quarter_end 26773 2465343 29 _ _ reach70_12
  decide +kernel

def extraW70 : List ℕ := [26773]
theorem doneW70 : ∀ k ∈ extraW70, Success k := extend witness26773 (by simp)
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness342673 : Success 342673 := by
  apply quarter_end 342673 2639439 69 _ _ reach71_13
  decide +kernel

def extraW71 : List ℕ := [342673]
theorem doneW71 : ∀ k ∈ extraW71, Success k := extend witness342673 (by simp)
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness113983 : Success 113983 := by
  apply tuned_end 113983 3201175 61 _ _ reach72_16
  decide +kernel

def extraW72 : List ℕ := [113983]
theorem doneW72 : ∀ k ∈ extraW72, Success k := extend witness113983 (by simp)
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness191249 : Success 191249 := by
  apply tuned_end 191249 3417696 57 _ _ reach73_17
  decide +kernel

def extraW73 : List ℕ := [191249]
theorem doneW73 : ∀ k ∈ extraW73, Success k := extend witness191249 (by simp)
end RieselBatch

namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness428639 : Success 428639 := by
  apply tuned_end 428639 3506452 94 _ _ reach74_17
  decide +kernel

def extraW74 : List ℕ := [428639]
theorem doneW74 : ∀ k ∈ extraW74, Success k := extend witness428639 (by simp)
end RieselBatch

namespace RieselBatch
open OMA.R_wp_is_509_203_the_lowest_riesel_number_R1

theorem append_ok {a b : List ℕ} (ha : ∀ k ∈ a, Success k) (hb : ∀ k ∈ b, Success k) :
    ∀ k ∈ a ++ b, Success k := by
  intro k hk
  exact (List.mem_append.mp hk).elim (ha k) (hb k)

def verified : List ℕ := ((((((extraD ++ extraE) ++ (extraF ++ (extraG ++ extraH))) ++ ((extraI ++ extraJ) ++ (extraK ++ (extraL ++ extraLast)))) ++ (((extraM ++ extraN) ++ (extraO ++ (extraP ++ extraQ))) ++ ((extraR ++ extraS) ++ (extraT ++ (extraU ++ extraW15))))) ++ ((((extraW16 ++ extraW17) ++ (extraW18 ++ (extraW19 ++ extraW20))) ++ ((extraW21 ++ extraW22) ++ (extraW23 ++ (extraW24 ++ extraW25)))) ++ (((extraW26 ++ extraW27) ++ (extraW28 ++ (extraW29 ++ extraW30))) ++ ((extraW31 ++ extraW32) ++ (extraW33 ++ (extraW34 ++ extraW35)))))) ++ (((((extraW36 ++ extraW37) ++ (extraW38 ++ (extraW39 ++ extraW40))) ++ ((extraW41 ++ extraW42) ++ (extraW43 ++ (extraW44 ++ extraW45)))) ++ (((extraW46 ++ extraW47) ++ (extraW48 ++ (extraW49 ++ extraW50))) ++ ((extraW51 ++ extraW52) ++ (extraW53 ++ (extraW54 ++ extraW55))))) ++ ((((extraW56 ++ extraW57) ++ (extraW58 ++ (extraW59 ++ extraW60))) ++ ((extraW61 ++ extraW62) ++ (extraW63 ++ (extraW64 ++ extraW65)))) ++ (((extraW66 ++ extraW67) ++ (extraW68 ++ (extraW69 ++ extraW70))) ++ ((extraW71 ++ extraW72) ++ (extraW73 ++ (extraW74 ++ ([267763] : List ℕ))))))))

theorem verified_ok : ∀ k ∈ verified, Success k :=
  (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok doneD doneE) (append_ok doneF (append_ok doneG doneH))) (append_ok (append_ok doneI doneJ) (append_ok doneK (append_ok doneL doneLast)))) (append_ok (append_ok (append_ok doneM doneN) (append_ok doneO (append_ok doneP doneQ))) (append_ok (append_ok doneR doneS) (append_ok doneT (append_ok doneU doneW15))))) (append_ok (append_ok (append_ok (append_ok doneW16 doneW17) (append_ok doneW18 (append_ok doneW19 doneW20))) (append_ok (append_ok doneW21 doneW22) (append_ok doneW23 (append_ok doneW24 doneW25)))) (append_ok (append_ok (append_ok doneW26 doneW27) (append_ok doneW28 (append_ok doneW29 doneW30))) (append_ok (append_ok doneW31 doneW32) (append_ok doneW33 (append_ok doneW34 doneW35)))))) (append_ok (append_ok (append_ok (append_ok (append_ok doneW36 doneW37) (append_ok doneW38 (append_ok doneW39 doneW40))) (append_ok (append_ok doneW41 doneW42) (append_ok doneW43 (append_ok doneW44 doneW45)))) (append_ok (append_ok (append_ok doneW46 doneW47) (append_ok doneW48 (append_ok doneW49 doneW50))) (append_ok (append_ok doneW51 doneW52) (append_ok doneW53 (append_ok doneW54 doneW55))))) (append_ok (append_ok (append_ok (append_ok doneW56 doneW57) (append_ok doneW58 (append_ok doneW59 doneW60))) (append_ok (append_ok doneW61 doneW62) (append_ok doneW63 (append_ok doneW64 doneW65)))) (append_ok (append_ok (append_ok doneW66 doneW67) (append_ok doneW68 (append_ok doneW69 doneW70))) (append_ok (append_ok doneW71 doneW72) (append_ok doneW73 (append_ok doneW74 (extend witness267763 (by simp)))))))))

def todo : List ℕ := [2293, 9221, 40597, 65531, 93839, 97139, 107347, 123547, 141941, 146561, 192971, 206039, 252191, 273809, 304207, 353159, 398023, 402539, 415267, 485767, 502573]

theorem todo_count : todo.length = 21 := by decide +kernel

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
  [(2293, 12918431), (9221, 11392194), (40597, 6808509), (65531, 3629342), (93839, 15337656), (97139, 18397548), (107347, 23427517), (123547, 3804809), (141941, 4299438), (146561, 11280802), (192971, 14773498), (206039, 13104952), (252191, 5497878), (273809, 8932416), (304207, 6643565), (353159, 4331116), (398023, 6418059), (402539, 7173024), (415267, 3771929), (485767, 3609357), (502573, 7181987)]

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
open OMA.R_wp_is_509_203_the_lowest_riesel_number_R1

def pending : List TaskRow :=
  [(2293,12918431,20,0,(suggested 2293 12918431)),
   (9221,11392194,20,0,(suggested 9221 11392194)),
   (40597,6808509,34,0,(suggested 40597 6808509)),
   (65531,3629342,63,0,(suggested 65531 3629342)),
   (93839,15337656,45,0,(suggested 93839 15337656)),
   (97139,18397548,45,0,(suggested 97139 18397548)),
   (107347,23427517,59,0,(suggested 107347 23427517)),
   (123547,3804809,79,0,(suggested 123547 3804809)),
   (141941,4299438,52,0,(suggested 141941 4299438)),
   (146561,11280802,66,0,(suggested 146561 11280802)),
   (192971,14773498,72,0,(suggested 192971 14773498)),
   (206039,13104952,74,0,(suggested 206039 13104952)),
   (252191,5497878,63,0,(suggested 252191 5497878)),
   (273809,8932416,64,0,(suggested 273809 8932416)),
   (304207,6643565,106,0,(suggested 304207 6643565)),
   (353159,4331116,89,0,(suggested 353159 4331116)),
   (398023,6418059,73,0,(suggested 398023 6418059)),
   (402539,7173024,73,0,(suggested 402539 7173024)),
   (415267,3771929,118,0,(suggested 415267 3771929)),
   (485767,3609357,78,0,(suggested 485767 3609357)),
   (502573,7181987,126,0,(suggested 502573 7181987))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem pending_ready : ∀ r ∈ pending, ReadyFor r :=
  ready_cons reach_start (by decide +kernel) (
    ready_cons reach_start (by decide +kernel) (
    ready_cons reach_start (by decide +kernel) (
    ready_cons reach_start (by decide +kernel) (
    ready_cons reach_start (by decide +kernel) (
    ready_cons reach_start (by decide +kernel) (
    ready_cons reach_start (by decide +kernel) (
    ready_cons reach_start (by decide +kernel) (
    ready_cons reach_start (by decide +kernel) (
    ready_cons reach_start (by decide +kernel) (
    ready_cons reach_start (by decide +kernel) (
    ready_cons reach_start (by decide +kernel) (
    ready_cons reach_start (by decide +kernel) (
    ready_cons reach_start (by decide +kernel) (
    ready_cons reach_start (by decide +kernel) (
    ready_cons reach_start (by decide +kernel) (
    ready_cons reach_start (by decide +kernel) (
    ready_cons reach_start (by decide +kernel) (
    ready_cons reach_start (by decide +kernel) (
    ready_cons reach_start (by decide +kernel) (
    ready_cons reach_start (by decide +kernel) (
    λ r h => by simp at h)))))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem pending_keys : pending.map Prod.fst = todo := by decide +kernel

theorem finish_pending (h : leftSum pending = 0) : H1 := by
  apply todo_iff.mpr
  rw [← pending_keys]
  exact leftSum_ok pending_ready h

end RieselBatch

namespace RieselBatch
open OMA.R_wp_is_509_203_the_lowest_riesel_number_R1

def reducedRows : List TaskRow :=
  [(2293,12918431,20,0,(quarterSeed 2293 12918431)),
   (9221,11392194,20,0,(quarterSeed 9221 11392194)),
   (40597,6808509,34,0,(quarterSeed 40597 6808509)),
   (65531,3629342,63,0,(quarterSeed 65531 3629342)),
   (93839,15337656,45,0,(quarterSeed 93839 15337656)),
   (97139,18397548,45,0,(quarterSeed 97139 18397548)),
   (107347,23427517,59,0,(quarterSeed 107347 23427517)),
   (123547,3804809,79,0,(quarterSeed 123547 3804809)),
   (141941,4299438,52,0,(quarterSeed 141941 4299438)),
   (146561,11280802,66,0,(quarterSeed 146561 11280802)),
   (192971,14773498,72,0,(quarterSeed 192971 14773498)),
   (206039,13104952,74,0,(quarterSeed 206039 13104952)),
   (252191,5497878,63,0,(quarterSeed 252191 5497878)),
   (273809,8932416,64,0,(quarterSeed 273809 8932416)),
   (304207,6643565,106,0,(quarterSeed 304207 6643565)),
   (353159,4331116,89,0,(quarterSeed 353159 4331116)),
   (398023,6418059,73,0,(quarterSeed 398023 6418059)),
   (402539,7173024,73,0,(quarterSeed 402539 7173024)),
   (415267,3771929,118,0,(quarterSeed 415267 3771929)),
   (485767,3609357,78,397312,(scaled 485767 3609357 (atIndex mm75_7 97))),
   (502573,7181987,126,0,(quarterSeed 502573 7181987))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reducedRows_ready : ∀ r ∈ reducedRows, QuarterReady r :=
  quarter_cons reach_start (by decide +kernel) (
    quarter_cons reach_start (by decide +kernel) (
    quarter_cons reach_start (by decide +kernel) (
    quarter_cons reach_start (by decide +kernel) (
    quarter_cons reach_start (by decide +kernel) (
    quarter_cons reach_start (by decide +kernel) (
    quarter_cons reach_start (by decide +kernel) (
    quarter_cons reach_start (by decide +kernel) (
    quarter_cons reach_start (by decide +kernel) (
    quarter_cons reach_start (by decide +kernel) (
    quarter_cons reach_start (by decide +kernel) (
    quarter_cons reach_start (by decide +kernel) (
    quarter_cons reach_start (by decide +kernel) (
    quarter_cons reach_start (by decide +kernel) (
    quarter_cons reach_start (by decide +kernel) (
    quarter_cons reach_start (by decide +kernel) (
    quarter_cons reach_start (by decide +kernel) (
    quarter_cons reach_start (by decide +kernel) (
    quarter_cons reach_start (by decide +kernel) (
    quarter_cons reach75_7 (by decide +kernel) (
    quarter_cons reach_start (by decide +kernel) (
    λ r h => by simp at h)))))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reducedRows_keys : reducedRows.map Prod.fst = todo := by decide +kernel

theorem finish_quarter (h : quarterSum reducedRows = 0) : H1 := by
  apply todo_iff.mpr
  rw [← reducedRows_keys]
  exact quarterSum_ok reducedRows_ready h

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tuned_ready : reducedRows.all tunedReady = true := by decide +kernel

theorem finish_tuned (h : tunedSum reducedRows = 0) : H1 := by
  apply todo_iff.mpr
  rw [← reducedRows_keys]
  exact tunedSum_ok reducedRows_ready tuned_ready h

end RieselBatch

namespace RieselBatch
open OMA.R_wp_is_509_203_the_lowest_riesel_number_R1

def pieces : List (List Piece) :=
  [[],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   []]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem pieces_linked : Linked reducedRows pieces :=
  ⟨True.intro,
    ⟨True.intro,
    ⟨True.intro,
    ⟨True.intro,
    ⟨True.intro,
    ⟨True.intro,
    ⟨True.intro,
    ⟨True.intro,
    ⟨True.intro,
    ⟨True.intro,
    ⟨True.intro,
    ⟨True.intro,
    ⟨True.intro,
    ⟨True.intro,
    ⟨True.intro,
    ⟨True.intro,
    ⟨True.intro,
    ⟨True.intro,
    ⟨True.intro,
    ⟨True.intro,
    ⟨True.intro,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem work_exact : gapCount reducedRows pieces = 47831530 := by decide +kernel

theorem finish_gaps (h : gapSum reducedRows pieces = 0) : H1 :=
  finish_tuned (gapSum_ok reducedRows_ready pieces_linked h)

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

namespace RieselBatch

def odds : Finset ℕ := (Finset.range 254601).image (fun i => 2*i+1)

theorem odds_iff (k : ℕ) : k ∈ odds ↔ Odd k ∧ k < 509203 := by
  simp only [odds, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨⟨i,rfl⟩, by omega⟩
  · rintro ⟨⟨i,rfl⟩,h⟩
    exact ⟨i,by omega,rfl⟩

theorem odds_card : odds.card = 254601 := by
  rw [odds, Finset.card_image_of_injective, Finset.card_range]
  intro a b h
  dsimp at h
  omega

def covered : Finset ℕ := odds \ (exceptions ++ todo).toFinset

theorem covered_iff (k : ℕ) : k ∈ covered ↔
    Odd k ∧ k < 509203 ∧ k ∉ exceptions ∧ k ∉ todo := by
  simp only [covered, Finset.mem_sdiff, List.mem_toFinset, List.mem_append,
    odds_iff, not_or, and_assoc]

theorem covered_ok : ∀ k ∈ covered, Success k := by
  intro k hm
  obtain ⟨ho,hb,he,ht⟩ := (covered_iff k).mp hm
  exact outside k ho hb he ht

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem covered_card : covered.card = 254560-todo.length := by
  have ht : (exceptions ++ todo).Nodup ∧
      (exceptions ++ todo).all (fun k => decide (k%2=1 ∧ k<509203))=true := by
    decide +kernel
  have hs : (exceptions ++ todo).toFinset ⊆ odds := by
    intro k hk
    have h := of_decide_eq_true (List.all_eq_true.mp ht.2 k (List.mem_toFinset.mp hk))
    exact (odds_iff _).mpr ⟨Nat.odd_iff.mpr h.1,h.2⟩
  rw [covered,Finset.card_sdiff_of_subset hs,odds_card,List.toFinset_card_of_nodup ht.1,
      List.length_append,show exceptions.length=41 by decide +kernel]
  omega

end RieselBatch

namespace RieselBatch

theorem covered_exact : covered.card = 254539 := by
  rw [covered_card,todo_count]

end RieselBatch

theorem OMA.solution : OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H1 := by
  apply RieselBatch.finish_gaps
