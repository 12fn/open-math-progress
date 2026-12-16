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
