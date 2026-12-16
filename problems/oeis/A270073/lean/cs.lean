import Mathlib
namespace FourSquareRefinement

def bigFactor (n : ℕ) := n / n.gcd 191493523207727120601415087551766204404608484596397087837302416918033571261029442699459456672945910512622972616820713775968406244545878519818592641731975681962693979350300943921205768447779988201714373126009106150075969196334765508675528632076340408544492237655810651247662396834133570016146931813688758459989531435632784097981007102589764098392353215515757134535756955715145429072280907483643294437280583015359413349999080643374114321510646164794589316185047371543232230890057135026460459545808808694206339569172288025165339906305495458139696541940738616182658569397234222888890667096404574245991952186965219276278077025500456133571037175292062683262582446626482739158216986488306277839088414228323796224520805188750492748970471130813282149277135840946940229538208658498078755707806619342620327071187095287734032459800716067328319081029969752649609890763774863102275040613161574072320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def bad4 := 789684529530902304011073578312353048912552970050768911426492033575714115764956253572501433337
def bad8 := 894077780024060440141125145668099428717352187971926250127353799084890584767521972648616241806885

lemma largeFactor {n p : ℕ} (hn : n ≤ 200000) (hn' : 0 < n)
    (hp : p.Prime) (hd : p ∣ n) (hl : 447 < p) : bigFactor n = p := by
  have hf : 191493523207727120601415087551766204404608484596397087837302416918033571261029442699459456672945910512622972616820713775968406244545878519818592641731975681962693979350300943921205768447779988201714373126009106150075969196334765508675528632076340408544492237655810651247662396834133570016146931813688758459989531435632784097981007102589764098392353215515757134535756955715145429072280907483643294437280583015359413349999080643374114321510646164794589316185047371543232230890057135026460459545808808694206339569172288025165339906305495458139696541940738616182658569397234222888890667096404574245991952186965219276278077025500456133571037175292062683262582446626482739158216986488306277839088414228323796224520805188750492748970471130813282149277135840946940229538208658498078755707806619342620327071187095287734032459800716067328319081029969752649609890763774863102275040613161574072320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = Nat.factorial 447 := by decide +kernel
  obtain ⟨m,rfl⟩ := hd
  have hm := Nat.pos_of_mul_pos_left hn'
  have hm' : m ≤ 447 := by nlinarith
  have hc := hp.coprime_iff_not_dvd.mpr (mt hp.dvd_factorial.mp (not_le_of_gt hl))
  unfold bigFactor
  rw [hf,hc.gcd_mul_left_cancel, Nat.gcd_eq_left (Nat.dvd_factorial hm hm'),Nat.mul_div_cancel _ hm]

def passes (n : ℕ) : Bool :=
  n % 4 != 0 && n % 9 != 0 && n % 25 != 0 && n % 49 != 0 &&
    (n.gcd bad4 != 1 || bigFactor n % 4 == 3) &&
    (n.gcd bad8 != 1 || bigFactor n % 8 == 5 || bigFactor n % 8 == 7)

def possiblePrime (p : ℕ) : Prop :=
  p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p.gcd 121645100408832000 = 1

instance (p : ℕ) : Decidable (possiblePrime p) := by unfold possiblePrime; infer_instance

lemma possibleOfPrime {p : ℕ} (hp : p.Prime) : possiblePrime p := by
  have h := hp.two_le
  rcases le_or_gt p 19 with h'|h'
  · interval_cases p <;> first | decide | norm_num at hp
  · have hc := hp.coprime_iff_not_dvd.mpr (mt hp.dvd_factorial.mp (not_le_of_gt h'))
    have he : Nat.factorial 19 = 121645100408832000 := by decide
    rw [he] at hc
    unfold possiblePrime
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc.gcd_eq_one)))))))

lemma passesOf {n : ℕ} (hn : n ≤ 200000) (hs : Squarefree n)
    (h₄ : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 4 = 3)
    (h₈ : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p % 8 = 5 ∨ p % 8 = 7)) :
    passes n = true := by
  have hn' := Nat.pos_of_ne_zero hs.ne_zero
  have hbad (p : ℕ) (hp : 1 < p) : n % (p*p) ≠ 0 := fun he =>
    (show ¬IsUnit p by rw [Nat.isUnit_iff]; omega) (hs p (Nat.dvd_of_mod_eq_zero he))
  have h₁ : n.gcd bad4 ≠ 1 ∨ bigFactor n % 4 = 3 := by
    obtain ⟨p,hp,hd,hm⟩ := h₄
    rcases lt_or_ge 447 p with hl|hl
    · exact .inr (by rw [largeFactor hn hn' hp hd hl,hm])
    · have hh : ∀ i : Fin 448, possiblePrime i.val → i.val % 4 = 3 → i.val ∣ bad4 := by decide +kernel
      exact .inl (fun he => hp.not_dvd_one (he ▸ Nat.dvd_gcd hd (hh ⟨p,by omega⟩ (possibleOfPrime hp) hm)))
  have h₂ : n.gcd bad8 ≠ 1 ∨ bigFactor n % 8 = 5 ∨ bigFactor n % 8 = 7 := by
    obtain ⟨p,hp,hd,hm⟩ := h₈
    rcases lt_or_ge 447 p with hl|hl
    · exact .inr (by rwa [largeFactor hn hn' hp hd hl])
    · have hh : ∀ i : Fin 448, possiblePrime i.val → i.val % 8 = 5 ∨ i.val % 8 = 7 → i.val ∣ bad8 :=
        by decide +kernel
      exact .inl (fun he => hp.not_dvd_one (he ▸ Nat.dvd_gcd hd (hh ⟨p,by omega⟩ (possibleOfPrime hp) hm)))
  simp only [passes, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  have h := hbad 2 (by decide)
  have h' := hbad 3 (by decide)
  have h'' := hbad 5 (by decide)
  have h''' := hbad 7 (by decide)
  omega

def Good (n : ℕ) : Prop :=
  ∃ x y z : ℕ, ∃ w : ℤ, x ≤ y ∧ |w| ≤ z ∧ (n : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    IsSquare ((x * y : ℤ) + 2 * z * w)

lemma orderPair (z w : ℤ) :
    ∃ c : ℕ, ∃ d : ℤ, |d| ≤ c ∧ (c : ℤ)^2 + d^2 = z^2 + w^2 ∧ (c : ℤ)*d = z*w := by
  suffices h : ∀ a b : ℤ, |b| ≤ |a| →
      ∃ c : ℕ, ∃ d : ℤ, |d| ≤ c ∧ (c : ℤ)^2 + d^2 = a^2 + b^2 ∧ (c : ℤ)*d = a*b by
    rcases le_total |w| |z| with h'|h'
    · exact h z w h'
    · rw [add_comm (z^2), mul_comm z]
      exact h w z h'
  intro a b hab
  by_cases ha : 0 ≤ a
  · exact ⟨a.natAbs, b, by simpa, by simp, by rw [Int.natAbs_of_nonneg ha]⟩
  · refine ⟨a.natAbs, -b, by simpa, by simp, ?_⟩
    rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge ha), neg_mul_neg]


lemma ofInt {n : ℕ} (x y z w t : ℤ) (hxy : 0 ≤ x*y)
    (hn : (n : ℤ) = x^2+y^2+z^2+w^2) (hs : x*y+2*z*w = t^2) : Good n := by
  obtain ⟨c,d,hd,hcd,hprod⟩ := orderPair z w
  refine ⟨min x.natAbs y.natAbs, max x.natAbs y.natAbs, c, d,
    min_le_max, hd, ?_, t, ?_⟩
  · rw [add_assoc (_ + _), hcd, hn, add_assoc (x^2 + y^2)]
    rcases le_total x.natAbs y.natAbs with h|h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, add_comm (y^2) (x^2)]
  · rw [← Int.natCast_mul, min_mul_max, ← Int.natAbs_mul, Int.natAbs_of_nonneg hxy,
        mul_assoc (2 : ℤ), hprod, ← mul_assoc, hs, sq]

def record (n x y z w t : ℕ) : Bool :=
  (n == x*x+y*y+z*z+w*w) &&
    ((x*y+2*z*w == t*t) || (x*y == t*t+2*z*w))

lemma ofRecord {n x y z w t : ℕ} (h : record n x y z w t = true) : Good n := by
  simp only [record, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨hn,hp⟩ := h
  rcases hp with hp|hp
  · exact ofInt x y z w t (by positivity)
      (by exact_mod_cast (by simpa only [sq] using hn : n=x^2+y^2+z^2+w^2))
      (by rw [sq]; exact_mod_cast hp)
  · refine ofInt x y z (-w) t (by positivity) ?_ ?_
    · rw [neg_sq]
      exact_mod_cast (by simpa only [sq] using hn : n=x^2+y^2+z^2+w^2)
    · zify at hp
      linear_combination hp


def stepRoot (n g : ℕ) := (g+n/g)/2

def guessRoot (n : ℕ) : ℕ :=
  let g := if n ≥ 65536 then (if n ≥ 262144 then 1024 else 512)
    else if n ≥ 4096 then (if n ≥ 16384 then 256 else 128)
    else if n ≥ 256 then (if n ≥ 1024 then 64 else 32)
    else if n ≥ 16 then (if n ≥ 64 then 16 else 8)
    else if n ≥ 4 then 4 else 2
  stepRoot n (stepRoot n (stepRoot n g))

def verify (n r : ℕ) : Bool :=
  let x := r/16%317
  let y := r/5072%448
  let t := if r%16 == 15 then r/2272256%80 else r%16
  let s := n - x*x - y*y
  let a := guessRoot (s+t*t-x*y)
  let b := guessRoot (s+x*y-t*t)
  record n x y ((a+b)/2) (((a-b)+(b-a))/2) t

def nextCode (r : ℕ) := if r%16 == 15 then r/(2272256*80) else r/2272256

def checkPart (s : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, r => if passes (s+k)
      then verify (s+k) r && checkPart s k (nextCode r)
      else checkPart s k r

def Filtered (s k : ℕ) : Prop := ∀ n, s ≤ n → n < s+k → passes n = true → Good n

lemma checked (s k r : ℕ) (h : checkPart s k r = true) : Filtered s k := by
  induction k generalizing r with
  | zero => intro n hn hl; omega
  | succ k ih =>
    intro n hn hl hp
    rw [checkPart] at h
    split at h
    · rw [Bool.and_eq_true] at h
      rcases (show n < s+k ∨ n = s+k by omega) with h'|rfl
      · exact ih _ h.2 n hn h' hp
      · exact ofRecord h.1
    · exact ih _ h n hn (by by_contra! h'; have : n=s+k := (by omega); subst n; contradiction) hp

lemma merge {s a b : ℕ} (h : Filtered s a) (h' : Filtered (s+a) b) :
    Filtered s (a+b) := by
  intro n hn hm
  rcases lt_or_ge n (s+a) with h''|h''
  · exact h n hn h''
  · exact h' n h'' (by omega)


set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem filtered : Filtered 0 4096 :=
  (merge
  (merge
   (merge
    (checked 0 512 0x1249de6b89c846157bbc835337faba1277a499d6e27de1d21cca4a695d53db7a03fbbb29148f7fa45924cc2eb25b4a87510059783197ab7c5ab2d49b00066dcda4e124b0432aa8732e7bf0c3d97650ef74e83cbb832e865d3a49e976a0eb57f4f1e6a702c4419f54bf81e0c0b2ec322e28768c68c6bdab2c18f61cedfc0525c50fc0f8b44fcc4a6335e996351d005ba799537c904ca361a56080756e16ea1a3950a4de42135e4cef2a37b3eaa9677f16f98bdaf4863960e54f999bad0567a2239d6cfdcdb3bee888193fd564810ca4028d85330ab0feff9b02fbb85aa5b9e9acf8ebce8e53c2b5517503d563e0c88813977ea994e2f7de2c880ada6a2c3ff610f9480928aa52a9663099dc649f7bbfee9f8fb3246bfeccb6521620f5d21e89897c96a3ffd19bbfd14cf909f426f0c900b066da3bafa8e9f16e8f8214c1e872c15bd72ba0b43dcf4776db2936b4648acc1bcb738af931f2c312447b22fb5fe7c70fda09180408d6969b87e159ebb9f64ec9de5098b371a3b8b99d897765cd6047a1764280cbaf4bd5a63b582db6 (by decide +kernel))
    (checked 512 512 0x777281e578681d9674c2a6db5d38935f13ed69e0bf514766f271e7be87ff6955f57396254fb6f16f40db1f30f369b7d682ad91d868c0dd9841402d9c8ada2b16bef6e712a6de7717422de38d35f043149d408da6f3c93316f8323e438185260ee6fc842535f178f22b339175f1e32e7c024ff2d02471f61d6bfae6f8a841902323ed1518613d6dbcf2a249a8495b60df0c9de9202a777fda6e6be48b21acdde7cd01751f34cc1b7132ea36a90dafaa05242bd5873d45c45aa36e3e14538d13fc6bfd65c49005a7615bced0dd365353add2a80cab955cb53876adc45aec28352656ad003c8ad05a33fcd0958e0dc4e89a487ca27ce207b82900d3ddaf03e9bb7b139254d70c3c7026b8983b4cd3aac91d9e83207ac5bd5b3eed5cf4f0c6f1277cb0c46b0fc03d9786ffd60d26ee0abc0153aed92ee1125bbbf9f88f4d3fe736ac66da1a401873202eae1f82fb1f3feb3db57f2239d0ba53efcffb395b0da68a5a2650e6a68ade52a1424b753670afb8134ea3cf5a8bc9087d76ccc2d9a44f7044d838867c28d7432f49b63476d92dee1e774742ef6b60ea09ec0833febb2080ef7186b7e9e4b0fe6fa2ad8bcc4c279e289061 (by decide +kernel)))
   (merge
    (checked 1024 512 0x4b9a93c84c3ec29f53c522c8cd88a80ff5330f2a5b91b6fb3f936af2aa2a163991bf444dc23d0ef79baf69a50a18fbd0a2986802ff9126a9370e3ab698e15bd7f778896ce1383188ce2d13a0483202ce52134618a6cba051da85607c03022684b58963b88d7789baed3bb546e5361f11600757e0d9422a74c3f2c5ea579f97c67a027a4daf9d37a718e489c1d02a483a3bddd8c986b56ca04acd01e818d95d3b6ce0147a4f561981df576b21ea7e892f49fe428d1fa659e7fa1ffdbe3a5f1dcc71c19f1cafb2d37c821ba43fe232661de6a9565acea3c202c1664f2d0749fe6c47fc1d2b4ec0d5dd7f4bfc5835a82db4ec586a5560fd9840eedb424f5413664cb6f045b369965a760d5351d04fa7d4e19cb698e6492d128f939cc1a328fadc50ecb8f0c26c0763a79756459f2ffacfb449bcb872f2dab28003526efd8dc44961aedc5201acc8e354b12588af65eff53ecf8f5b8c9b21c136fbd02a85065d1aa3d5cc81a121ca96af2eaeb88a5e792d74b09242ece76f5247c2b2d21bee69b96e78eea3ae1cc20abada5bb5dc57c603ecdd50f92b75016f8dce406990d47a2453cb7b05e2308c020b3b591934af97deab1b479e177d52df5acfb316cdb33678d520bd5d0 (by decide +kernel))
    (checked 1536 512 0x7caa795eda1d30e40d0283f0538de0e5671cb471078eeb7de652680564320f89bf969a9b117c174e78bd957f7e7b0b61a45361341932dc1353e5b93c3d83ded652c8fa323241101a44470b33232bfd61364fa86b212a6342d891fd770daae66a9abb254c8d49b6aa75e62607b60809e8456d01150f329a6c4fb1b8cbb04a21ef82c3e07b05de0be60848f50379bfaf6f04b7d926b7fdd1d37292506a591a828d491606111e72d71815dd0fdc2958c58f0ef6a76f7ae2b07a7a02dc72d1f5dd020d87b5dded06cf1b78ba41cd4a5b201fff28aced02c48eb5cb56d4a16b80fd8b8e8384cc8b703995adea0e19acc492eb7f2c22602fc9cf231f3f44bcfe329e49fbc119a5e25805e9953a836299a08742cc5d206140cf6c77dd9c57103496ca57c72abad9a399d76f6027499bc0c44d5be15e77c845de9aecd97048c60986d4a05b33c5bdb2f2ab4e554ee7777aebd3afed0d52edc0c215354690f8b9fc1801fbd8679273d7751258c69f98795c87f1ce61cab4ae7b58aace8ea285002ab49484fea9d7be79ba83afa01e065bcb9d4a1cc9c05189654c94b3b11fcab64bb42bd1a739775654c1ab3474795769c9d68a42b5b5d42e356278149686be8d1444b736906d0 (by decide +kernel))))
  (merge
   (merge
    (checked 2048 512 0x1267fe7b217a3dc21ae8d2c4ba4175b2d79a5e05cce3ae39cc01a0a20d9438b7d4adb2353a3a2541cb849f622bfe8d599f01f8a9d28253eff40caaf1ed8fb447580d952b6152d40c4b5028166793ed0679f8058f802daa146991f479534fcc0388bb2ef7aa38fd02defd009bbcf6d554e1adbd344a0db5ffc0f4c894ecaa9a692333df0b1ad7244738c9a10209f51f5426b51307145316114221025fd579facb14a4f2385eace30a2d8a25b1834f713b33f1f14a7f7c7e3ccdbade8ec44e27d00f0483d226f9449cb24d8d9569639dda9346b3cff88c2bc4b70a8492f9351aad52223e264495e368bb7ea52a4d228d284ed8fccd30e051d94b846f74ae17752233319eaee57dece950493129defe19ba087519ab5367b8bd1c4f85bfbacc040a9a80935a4e8ec241e867981f6f500e965e6a41704f0407eb81c69f87572b2a7f05cee46baead89a9bfb6df9228073caf76e5e7eda5ed31470739d5ca187584ee58b5610bc7f52e2184d5c650c06b8291ad45f6633b3c35edb9b6ad501ef2acba7a48e7686e6b0307be9b0478ecb3eadddf6e4914f3f7ab3de8dfb7792c8b4032d163c615cc4c4d413d3fe0a6e189e01919e91480399a7751cac27e7cdcd49a99167fd1d3f846814860c06e7abb25d876190321e136f30399cbe6024c9461 (by decide +kernel))
    (checked 2560 512 0x87583346580fe519cbccea47d4aa0685fbf6e2928bf6c064cc7013053ae5353b25b4a4b93455db3c872fca8f9c70ce590aba605ec18bfd18408ed09a26305237dff567cdf7488898eba64266ac9a3e3fcc29a7a7c3ccdaec5189c7ccc73ac1b020f2859e896cdb92f05956eac1191d6f63df3c4ef5687ee4a1b9145e3a733ed57e980fc1b5d129c0f5537b4033fdeb8ac80cc3ba535365b27d92d50cafa4cdcc2fb53c0dbcde4f4cc593ab43bab00151222f35ed6c124839f4317de8cbd8dc23ecb0bee98a27eb0d9a4df4c21d192608b978ef6aede289c70fd1614c83c72761cf58deaff32cc1a77458fd6be9d04b7cda9149880582083bf53cf1d1845526d1297dd7ae2b2c695e05eebe55a5617d8ca98c606129922033601da349ad7c0f745921310ca3b72c0a8ae3ae1d5af3aeb7feb70e9d5c88a3d8c3b80c828b10b99e9d73a8c5a345ed64058073ac7370242000186c54a46e48ddc216cb6b613452fc14e7723863ab0321a41d4ce5790a8d05484037945762fe75ffc8e228ae9dd82e2b72f0b96359656e996626b601a9fb652f6c061375eb1f95fd414d83eeb0f439b08256e5de2f56735da9b2dadf87e121d892e63ee0ee26e2e49ecb841ca7326e29bd1a61c4860c04c74bc76 (by decide +kernel)))
   (merge
    (checked 3072 512 0xe0dbec9026eedb0fb9716998fd97acc9574505f4fcd5757a1906c56ec2671d3e703c0a8343f55699ef39fe5c7457e03837240598c56e1cafb2425da628da41b1ae66370f1c2a79a19e116f3119b06a68ff887fa5bf65e382a81cf8a0bc2195b92971f10e7b13a6bc0d7ad04890640c7d07af1f0587725eeedfb3d9d685a8c885c0b4f7d1239f5d9ff0066887bedeccb806996914b232bb1feef3ea385cad4978413c5948bf8a11403f0f8df033533e7a264b34c04a247ca0b6fa283cef5d95d816bfd606d262611be73f5d65fabb9184a1dc94279d0e120f24a35e13917847072e6ce97be172bf77a4a7cffe598f9f97debd1516a3ea6b72a395166b474e2df754284e0d1887dcada2440a8784839bfb58f755fd5491e739ecfe49afffb280a35cfdbe31c572436e364af94307cfdaabca28d59c8fb866e656745e38e8c7be16249d04b48be1e9cd02d6beaf383cb5b067fc9382f862606a62afd4ede27713ac93eb97853fe1d2f06bc8953ae0146cefbc6ffbe03c60dcdd658a28948565fa0497f20c657a90a230b30f5c9938526ad42c9243476fd3554cfa0a33d7b49e2f9fd222635e67e39d3ef0934cb1943062863a8f5bfdb521dbf34aa8456ddd6fc8e01108a0c83874f6b0 (by decide +kernel))
    (checked 3584 512 0x30bb72e5b5fb3230092923af6a9142bc9b46839f655afd69ed7de6b761be3eb326371f083e67308a9eb4006745118b387c2d1b25c9b82b8884f50304dd1351c8c611f2f080c0e6b17bb32a5950f378d2476b50020bc878cf7542d22e87d2edd9b8e84d802dcac85253dfe381eeeb30f201333a09ebc3f08afc6907c7f280b7fa93936b5feb1dcba72725deb2c7ef19d14a6c6168d6cf376c3ef36a634ee6ca9a0523148ade3a25b6b2bdba42f1445679eeab48e448d8a84a8ae244b9de2e36059d15e8a97813adbaffb7b49b271e8aa5d6f1dcf41cd544f73ef166057efd76c8037f4d1b39bebb47ad8c7e046b5bc1c61b57c1bd67ceb114811e5134aba111684d2b01866d6b621d3abe60b6c21bd2cdcd7d717374d113a00aabe644ab5314ac968bf799cf063d750880dce1ed369b2de706bc7d3295445477c898168994642d90d7a784bcd659aaa72e6ac09d872e7747fc0b79627c94630d864895ed5dc28daa42d1dfebe90e573f983caeaf93e48b956a77d383e0cd5cc41e9621e50aa7542dca3103904743de4ccb1a3215caf9053a6f4361e9a07451842a033609879166e7778c83c0863fa49211d07a3583b50c6172ba2b23b42eb1dc5232104d9d0f6a672624fdcc958c01256584a2c02d7383d19dbde90857d40ab9c0163e7f0383a (by decide +kernel)))))
#print axioms filtered
