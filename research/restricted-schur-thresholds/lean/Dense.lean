import Tools
namespace Schur
open Finset
variable {a p m l k M t h r x y v z n i j : ℕ} {b : Bool} {c : ℕ → Bool}
variable {S T U : Finset ℕ}

theorem pair (hc : S.card ≤ r) (h1 : 2*a+2*r+3 ≤ t)
    (h2 : t+2*r+1 ≤ 2*(a+M)) :
    ∃ x y, a < x ∧ x < y ∧ y ≤ a+M ∧ x+y=t ∧ x ∉ S ∧ y ∉ S := by
  let lo := max (a+1) (t-(a+M))
  by_contra no
  let f := fun i => if lo+i ∈ S then lo+i else t-(lo+i)
  have h : (range (r+1)).card ≤ S.card := by
    apply card_le_card_of_injOn f
    · intro i hi
      change f i ∈ S
      have hi' := mem_range.mp hi
      dsimp [f]
      split
      · assumption
      · by_contra hn
        apply no
        exact ⟨lo+i,t-(lo+i),by unfold lo; omega,by unfold lo; omega,
          by unfold lo; omega,by unfold lo; omega,by assumption,hn⟩
    · intro i hi j hj hij
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      dsimp [f,lo] at hij
      split at hij <;> split at hij <;> omega
  rw [card_range] at h
  omega

def Core (c : ℕ → Bool) (b : Bool) (a M : ℕ) :=
  (Ioc a (a+M)).filter (fun x => c x = b)

theorem coreMem : x ∈ Core c b a M ↔ a < x ∧ x ≤ a+M ∧ c x = b := by
  simp [Core,and_assoc]

theorem denseSum (hc : (Core c b a M).card + h = M)
    (hs : S ⊆ Core c b a M) (hp : S.card = p) (hx : x ∈ S) (hy : y ∈ S)
    (hk : k = p+2+i+j) (hl : l = p+2) (hr : r = h+p)
    (hz : z = total S+i*x+j*y)
    (h1 : z+(2*a+2*r+3) ≤ t) (h2 : t+2*r+1 ≤ z+2*(a+M)) :
    Rep c b k l t := by
  let holes := Ioc a (a+M) \ Core c b a M
  have hh : holes.card = h := by
    unfold holes
    unfold Core at *; rw [card_sdiff_of_subset (filter_subset _ _),Nat.card_Ioc]; omega
  have h' : (holes ∪ S).card ≤ r := (card_union_le _ _).trans (by omega)
  obtain ⟨w,u,hw,hu,hu',hsum,hw',hu''⟩ := pair h' (a:=a) (M:=M) (t:=t-z) (by omega) (by omega)
  have found : ∀ v, a < v → v ≤ a+M → v ∉ holes ∪ S → v ∈ Core c b a M ∧ v ∉ S := by
    intro v hv hv' hn
    simp only [holes,mem_union,mem_sdiff,mem_Ioc] at hn
    exact ⟨by by_contra he; exact hn (.inl ⟨⟨hv,hv'⟩,he⟩),fun g => hn (.inr g)⟩
  obtain ⟨g,wS⟩ := found w hw (by omega) hw'
  obtain ⟨f,uS⟩ := found u (by omega) hu' hu''
  have wn : w ∉ insert u S := by simp [hu.ne,wS]
  apply twoRep (S:=insert w (insert u S)) (i:=i) (m:=j) (x:=x) (y:=y)
  · have hsub : insert w (insert u S) ⊆ Core c b a M :=
      insert_subset g (insert_subset f hs)
    intro v hv
    obtain ⟨h₀,_,h₃⟩ := coreMem.mp (hsub hv)
    exact ⟨by omega,h₃⟩
  · simp [hx]
  · simp [hy]
  · rw [card_insert_of_notMem wn,card_insert_of_notMem uS]; omega
  · omega
  · unfold total at *
    rw [sum_insert wn,sum_insert uS]; omega

theorem slide {g : ℕ → Prop}
    (hs : ∀ i, x ≤ i → i < y → g i → g (i+1)) (hle : x ≤ y) (hg : g x) : g y := by
  induction y with
  | zero => simpa [show x=0 by omega] using hg
  | succ y ih =>
    by_cases hx : x = y+1
    · rwa [← hx]
    · exact hs _ (by omega) (by omega) (ih (fun i a b => hs i a (by omega)) (by omega))

def Small (a r t z : ℕ) := z+(2*a+2*r+3) ≤ t

structure Room (c : ℕ → Bool) (b : Bool) (a M h p m t : ℕ) : Prop where
  size : (Core c b a M).card + h = M
  space : 4*(h+p)+5+h ≤ 2*M
  no : ¬ Rep c b (p+2+m) (p+2) t

theorem Room.move (R : Room c b a M h p m t) (hs : S ⊆ Core c b a M)
    (hp : S.card = p) (hx : x ∈ S) (hy : y ∈ S)
    (hm : i+j=m) (hz : z=total S+i*x+j*y)
    (hz' : Small a (h+p) t z) (hv : v ≤ z+h+2) :
    Small a (h+p) t v := by
  by_contra hn
  unfold Small at *
  have := R.space
  exact R.no (denseSum R.size hs hp hx hy (by omega) rfl rfl hz hz' (by omega))

theorem Room.transfer (R : Room c b a M h p m t) (hs : S ⊆ Core c b a M)
    (hp : S.card = p) (hx : x ∈ S) (hy : y ∈ S) (hd : y ≤ x+h+2)
    (hz : Small a (h+p) t (total S+m*x)) : Small a (h+p) t (total S+m*y) := by
  have seq : ∀ j ≤ m, Small a (h+p) t (total S+(m-j)*x+j*y) := by
    intro j hj
    induction j with
    | zero => simpa
    | succ j ih =>
      apply R.move hs hp hx hy (i:=m-j) (j:=j) (by omega) rfl (ih (by omega))
      have e : m-j = (m-(j+1))+1 := by omega
      rw [e,add_mul,one_mul,Nat.succ_mul]; omega
  simpa using seq m le_rfl

theorem localMove (R : Room c b a M h p m t) (hs : S ⊆ Core c b a M)
    (hp : S.card = p+1) (hx : x ∈ S) (hy : y ∈ S) (hw : z ∈ S)
    (hne : z ≠ x) (hd : x ≤ y+h+2)
    (hz : Small a (h+p) t (total (S.erase x)+m*z)) :
    Small a (h+p) t (total (S.erase y)+m*z) := by
  have hz' := mem_erase.mpr ⟨hne,hw⟩
  have he : total (S.erase x)+x = total S := sum_erase_add S id hx
  have hf : total (S.erase y)+y = total S := sum_erase_add S id hy
  exact R.move ((erase_subset _ _).trans hs) (by rw [card_erase_of_mem hx]; omega)
    hz' hz' (i:=m) (j:=0) (by omega) (by simp) hz (by omega)

theorem classify (R : Room c b a M h p m t) (hp : 2 ≤ p)
    (hs : S ⊆ Core c b a M) (hc : S.card = p+1)
    (f : ℕ → ℕ) (hf : ∀ i ≤ p, f i ∈ S)
    (hi : ∀ i ≤ p, ∀ j ≤ p, i < j → f i < f j)
    (hd : ∀ i ≤ p, ∀ j ≤ p, j ≤ i+2 → f j ≤ f i+h+2)
    (hz : Small a (h+p) t (total (S.erase (f p))+m*f 0)) :
    Small a (h+p) t (total (S.erase (f 0))+m*f 1) := by
  have seq : ∀ i, 1 ≤ i → i ≤ p → Small a (h+p) t (total (S.erase (f i))+m*f 0) := by
    intro i hi' hi''
    induction hi'' using Nat.decreasingInduction with
    | self => exact hz
    | of_succ i ht ih =>
      exact localMove R hs hc (hf (i+1) ht) (hf i (by omega)) (hf 0 (by omega))
        (hi _ (by omega) _ ht (by omega)).ne (hd _ (by omega) _ ht (by omega)) (ih (by omega))
  have er : ∀ i ≤ p, (S.erase (f i)).card = p := fun i h => by
    rw [card_erase_of_mem (hf i h)]; omega
  have h0 := hf 0 (by omega)
  have h1 := hf 1 (by omega)
  have h2 := hf 2 hp
  have a02 := hi 0 (by omega) 2 hp (by omega)
  have a12 := hi 1 (by omega) 2 hp (by omega)
  have a01 := hi 0 (by omega) 1 (by omega) (by omega)
  have w := R.transfer ((erase_subset _ _).trans hs) (er 1 (by omega))
    (mem_erase.mpr ⟨a01.ne,h0⟩) (mem_erase.mpr ⟨a12.ne',h2⟩)
    (hd 0 (by omega) 2 hp (by omega)) (seq 1 (by omega) (by omega))
  have v := localMove R hs hc h1 h0 h2 a12.ne' (hd 0 (by omega) 1 (by omega) (by omega)) w
  exact R.transfer ((erase_subset _ _).trans hs) (er 0 (by omega))
    (mem_erase.mpr ⟨a02.ne',h2⟩) (mem_erase.mpr ⟨a01.ne',h1⟩) (by omega) v

theorem enumerate (hc : (Core c b a M).card = n) (he : n+h=M) :
    ∃ f : ℕ → ℕ, (∀ i < n, f i ∈ Core c b a M) ∧
      (∀ i j, i < j → j < n → f i < f j) ∧
      ∀ i < n, a+i+1 ≤ f i ∧ f i ≤ a+i+1+h := by
  let f := fun i => if h : i < n then (Core c b a M).orderEmbOfFin hc ⟨i,h⟩ else 0
  have inS : ∀ i < n, f i ∈ Core c b a M := by
    intro i hi
    dsimp [f]; rw [dif_pos hi]; exact orderEmbOfFin_mem _ _ _
  have strict : ∀ i j, i < j → j < n → f i < f j := by
    intro i j h1 h2
    dsimp [f]; rw [dif_pos h2,dif_pos (h1.trans h2)]
    exact (orderEmbOfFin _ hc).strictMono h1
  refine ⟨f,inS,strict,fun i hi => ⟨?_,?_⟩⟩
  · induction i with
    | zero => have := coreMem.mp (inS 0 hi); omega
    | succ i ih => have := strict i _ (by omega) hi; have := ih (by omega); omega
  · have hi' : i ≤ n-1 := by omega
    induction hi' using Nat.decreasingInduction with
    | self => have := coreMem.mp (inS _ hi); omega
    | of_succ j hj ih =>
      have := strict j (j+1) (by omega) (by omega)
      have := ih (by omega)
      omega

def window (f : ℕ → ℕ) (i p : ℕ) := (Ico i (i+p)).image f

theorem wmem {f : ℕ → ℕ} (h1 : i ≤ j) (h2 : j < i+p) : f j ∈ window f i p :=
  mem_image.mpr ⟨j,mem_Ico.mpr ⟨h1,h2⟩,rfl⟩

theorem win {f : ℕ → ℕ} (hm : ∀ i < n, f i ∈ T)
    (hi : ∀ i j, i < j → j < n → f i < f j) (hle : i+p ≤ n) :
    window f i p ⊆ T ∧ (window f i p).card = p := by
  constructor
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact hm _ ((mem_Ico.mp hj).2.trans_le hle)
  · unfold window
    rw [card_image_of_injOn,Nat.card_Ico]
    · omega
    · intro x hx y hy hxy
      have := mem_Ico.mp hx
      have := mem_Ico.mp hy
      rcases lt_trichotomy x y with h|h|h
      · exact ((hi x y h (by omega)).ne hxy).elim
      · exact h
      · exact ((hi y x h (by omega)).ne' hxy).elim

theorem wstep (R : Room c b a M h p m t) (hp : 2 ≤ p) {f : ℕ → ℕ}
    (hm : ∀ i < n, f i ∈ Core c b a M)
    (hi : ∀ i j, i < j → j < n → f i < f j)
    (hd : ∀ i < n, a+i+1 ≤ f i ∧ f i ≤ a+i+1+h)
    (hle : i+p < n)
    (hz : Small a (h+p) t (total (window f i p)+m*f i)) :
    Small a (h+p) t (total (window f (i+1) p)+m*f (i+1)) := by
  let W := window f i (p+1)
  obtain ⟨hs,hc⟩ := win (i:=i) (p:=p+1) hm hi (by omega)
  have eq : W.erase (f (i+p)) = window f i p := by
    apply (eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨a₁,a₂⟩ := mem_Ico.mp hj
      exact mem_erase.mpr ⟨(hi _ _ a₂ hle).ne,wmem a₁ (by omega)⟩
    · rw [card_erase_of_mem (wmem (by omega) (by omega)),hc,(win (i:=i) (p:=p) hm hi (by omega)).2]; omega
  have eq' : W.erase (f i) = window f (i+1) p := by
    apply (eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨a₁,a₂⟩ := mem_Ico.mp hj
      exact mem_erase.mpr ⟨(hi i j (by omega) (by omega)).ne',wmem (by omega) (by omega)⟩
    · rw [card_erase_of_mem (wmem (by omega) (by omega)),hc,(win (i:=i+1) (p:=p) hm hi (by omega)).2]; omega
  rw [← eq] at hz
  rw [← eq']
  apply classify R hp hs hc (fun j => f (i+j)) _ _ _ hz
  · intro j hj; exact wmem (by omega) (by omega)
  · intro x hx y hy hxy; exact hi _ _ (by omega) (by omega)
  · intro x hx y hy hxy
    have := hd (i+x) (by omega)
    have := hd (i+y) (by omega)
    omega

theorem sumTop (hc : S.card = p) (hx : ∀ x ∈ S, x ≤ a) :
    total S + C p ≤ p*a := by
  have h := maxsum (xs:=S.toList) (l:=p) (a:=a) (by simp [hc])
    (fun x h => hx x (mem_toList.mp h))
  simpa [total,hc] using h

theorem sumBottom (hc : S.card = p) (hx : ∀ x ∈ S, a ≤ x) :
    p*a + C p ≤ total S := by
  have h := minsum (xs:=S.toList) (l:=p) (a:=a) (by simp [hc])
    (fun x h => hx x (mem_toList.mp h))
  simpa [total,hc] using h

theorem dense (hp : 2 ≤ p) (hc : (Core c b a M).card + h = M)
    (hw : 4*(h+p)+5+h ≤ 2*M)
    (ht : (p+2+m)*(a+h+1)+C (p+2) ≤ t)
    (hu : t+C (p+2) ≤ (p+2+m)*(a+(M-h))) :
    Rep c b (p+2+m) (p+2) t := by
  by_contra no
  have R : Room c b a M h p m t := ⟨hc,hw,no⟩
  let n := M-h
  have he : n+h = M := by unfold n; omega
  obtain ⟨f,hm,hi,hd⟩ := enumerate (by omega : (Core c b a M).card = n) he
  have all : ∀ i, i+p ≤ n → window f i p ⊆ Core c b a M ∧ (window f i p).card = p :=
    fun i e => win hm hi e
  have hz : Small a (h+p) t (total (window f 0 p)+m*f 0) := by
    have hb : total (window f 0 p)+C p ≤ p*(a+p+h) := by
      apply sumTop (all 0 (by omega)).2
      intro x hx
      obtain ⟨i,he,rfl⟩ := mem_image.mp hx
      have := mem_Ico.mp he
      have := hd i (by omega)
      omega
    have h0 : m*f 0 ≤ m*(a+h+1) :=
      Nat.mul_le_mul_left _ (by have := hd 0 (by omega); omega)
    unfold Small
    rw [Cs,Cs] at ht
    nlinarith only [ht,hb,h0,twice p]
  let u := n-p
  have eu : u+p=n := by unfold u; omega
  have hz' : Small a (h+p) t (total (window f u p)+m*f u) :=
    slide (g:=fun i => Small a (h+p) t (total (window f i p)+m*f i))
      (fun i _ h => wstep R hp hm hi hd (by omega)) (by omega) hz
  obtain ⟨hs,hs'⟩ := all u eu.le
  have ht' : Small a (h+p) t (total (window f u p)+m*f (n-1)) := by
    apply slide (g:=fun i => Small a (h+p) t (total (window f u p)+m*f i)) _ (by omega) hz'
    intro i hx hy
    apply R.transfer hs hs' (wmem hx (by omega)) (wmem (by omega) (by omega))
    have := hd i (by omega)
    have := hd (i+1) (by omega)
    omega
  have hl : p*(a+u+1)+C p ≤ total (window f u p) := by
    apply sumBottom hs'
    intro x hx
    obtain ⟨j,he,rfl⟩ := mem_image.mp hx
    have := mem_Ico.mp he
    have := hd j (by omega); omega
  have hm' : m*(a+n) ≤ m*f (n-1) :=
    Nat.mul_le_mul_left _ (by have := hd (n-1) (by omega); omega)
  have hx : f (n-1) ∈ window f u p := wmem (by omega) (by omega)
  apply no
  apply denseSum (i:=m) (j:=0) hc hs hs' hx hx (by omega) rfl rfl (by simp) ht'
  change t + C (p+2) ≤ (p+2+m)*(a+n) at hu
  rw [Cs,Cs] at hu
  have hm1 := congrArg (fun z => p*z) eu
  nlinarith only [hu,hl,hm',he,hm1,twice p]
#print axioms dense
end Schur
