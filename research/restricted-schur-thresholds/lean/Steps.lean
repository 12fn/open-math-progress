import Prefix
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace Schur
open Finset
variable {a p m l s k d t X r u n i j H : ℕ} {b : Bool} {c : ℕ → Bool}
variable {S : Finset ℕ}

def Adj (S : Finset ℕ) := ∃ x ∈ S, x+1 ∈ S

theorem consecutive (h : ¬ Hit false k l n c) (hl : 3 ≤ l)
    (hk : k=l+m) (hm : 1 ≤ m) (hc : Mono c b S)
    (ha : a ∈ S) (hmin : ∀ x ∈ S, a ≤ x) (hs : S.card=l)
    (hup : ∀ x ∈ S, x < u) (hadj : Adj S) :
    ∃ d, d < total S+m*a ∧ Step c b n u d ∧ Step c b n u (d+1) := by
  obtain ⟨x,hx,hy⟩ := hadj
  have hp := (hc x hx).1
  have size : ∀ y ∈ S, (S.erase y).card+1=l := by
    intro y hy; rw [card_erase_of_mem hy]; omega
  have hu : ∀ y z, z ∈ S.erase y → z < u := fun _ _ hz => hup _ (mem_of_mem_erase hz)
  by_cases he : x=a
  · subst x
    have ex : ∃ y ∈ S, y ≠ a ∧ y ≠ a+1 := by
      by_contra no
      have sub : S ⊆ {a,a+1} := by
        intro y h
        simp only [mem_insert,mem_singleton]
        by_contra! g
        exact no ⟨y,h,g⟩
      have := card_le_card sub
      simp at this
      omega
    obtain ⟨y,hY,hne,hne'⟩ := ex
    have hv := mem_erase.mpr ⟨hne.symm,ha⟩
    have := eraseTotal hY
    have := (hc _ hY).1
    exact ⟨_,by omega,mkStep h (eraseMono hc y) hv (size y hY) hk (hu _) rfl,
      oneMore h (eraseMono hc y) hv (mem_erase.mpr ⟨hne'.symm,hy⟩) (size _ hY) hk hm (hu _)⟩
  · have := hmin x hx
    have := eraseTotal hx
    have := eraseTotal hy
    refine ⟨total (S.erase (x+1))+m*a,by omega,?_,?_⟩
    · exact mkStep h (eraseMono hc _) (mem_erase.mpr ⟨by omega,ha⟩) (size _ hy) hk (hu _) rfl
    · exact mkStep h (eraseMono hc _) (mem_erase.mpr ⟨Ne.symm he,ha⟩) (size _ hx) hk (hu _) (by omega)

theorem alternate (_hl : 3 ≤ l) (hr : r=l+s) (hs : s < l) (hc : (pool c b r).card=l)
    (hn : ¬ Adj (pool c b r)) :
    s+1=l ∧ ∀ i, 1 ≤ i → i ≤ r → (c i=b ↔ ¬2 ∣ i) := by
  let S := pool c b r
  let T := S.image (fun i => i+1)
  have size : S.card=l := hc
  have card : T.card=l := by
    unfold T; rw [card_image_of_injective _ (by intro x y he; dsimp at he; omega),size]
  have hd : Disjoint S T := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨y,hY,rfl⟩ := mem_image.mp hy
    exact hn ⟨y,hY,hx⟩
  have sub : S ∪ T ⊆ Icc 1 (r+1) := by
    intro x hx; rw [mem_Icc]
    rcases mem_union.mp hx with h|h
    · have := inPool.mp h; omega
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      have := inPool.mp hy; omega
  have g := card_le_card sub
  rw [card_union_of_disjoint hd,size,card,Nat.card_Icc] at g
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_union_of_disjoint hd,size,card,Nat.card_Icc]; omega)
  refine ⟨by omega,?_⟩
  intro i hi hu
  induction i with
  | zero => omega
  | succ i ih =>
    have cover : i+1 ∈ S ∪ T := by rw [eq,mem_Icc]; omega
    have hiff : c (i+1)=b ↔ i+1 ∈ S := by simp [S,hu]
    have other : i+1 ∈ T ↔ i ∈ S := by simp [T]
    rw [hiff]
    by_cases a : i=0
    · have hh : i ∉ S := by simp [a,S]
      have h := (mem_union.mp cover).resolve_right (mt other.mp hh)
      exact iff_of_true h (by omega)
    · have e' : i ∈ S ↔ ¬2 ∣ i := by
        unfold S; rw [inPool,ih (by omega) (by omega)]; omega
      constructor
      · intro h
        have : i ∉ S := fun e => hn ⟨i,e,h⟩
        rw [e'] at this; omega
      · intro h
        exact (mem_union.mp cover).resolve_right (by rw [other,e']; omega)

theorem loneCase (h : ¬ Hit false k l (N k l) c) (hl : 3 ≤ l) (hm : 1 ≤ m)
    (hk : k=l+m) (hr : 7 ≤ l ∨ 4 ≤ m)
    (hR : (pool c b r).card=l) (he : r=l+s) (hs : s+1=l)
    (ha : a ∈ pool c b r) (hmin : ∀ x ∈ pool c b r, a ≤ x)
    (hX : total (pool c b r)+m*a ≤ A k l+k*s)
    (hz : i ∈ pool c (!b) r) (_hi : i ≤ l)
    (hB : (pool c (!b) r).card=s)
    (hbs : 2*(total (pool c (!b) r)+m*i)+s ≤ s*(2*l+s)+2*m*l) : False := by
  let H := A k l+k*s-1
  have hH : H+1=A k l+k*s := by unfold H A; omega
  obtain ⟨leH,lim⟩ := lone hl hm hs hk hr hH hbs
  have bound : ∀ x ∈ pool c b r, x < 2*l := by
    intro x hx; have := inPool.mp hx; omega
  have g := mkStep h poolMono hz (by omega) hk (u:=2*l)
    (fun _ hx => by have := inPool.mp hx; omega) rfl
  by_cases hadj : Adj (pool c b r)
  · obtain ⟨d,hd,h1,h2⟩ := consecutive h hl hk hm poolMono ha hmin hR bound hadj
    have := pOne h1 h2 g
    omega
  obtain ⟨_,pat⟩ := alternate hl he (by omega) hR hadj
  have odd : ∀ x, 1 ≤ x → x ≤ 5 → ¬2 ∣ x → x ∈ pool c b r :=
    fun x h1 h2 h3 => inPool.mpr ⟨h1,by omega,(pat x h1 (by omega)).mpr h3⟩
  have h₁ := odd 1 (by decide) (by decide) (by decide)
  have h₃ := odd 3 (by decide) (by decide) (by decide)
  have h₅ := odd 5 (by decide) (by decide) (by decide)
  have a1 : a=1 := by have := hmin 1 h₁; have := inPool.mp ha; omega
  subst a
  have even : ∀ x ∈ pool c (!b) r, 2 ∣ x := by
    intro x hx
    obtain ⟨h1,h2,h3⟩ := inPool.mp hx
    by_contra e
    have := (pat x h1 h2).mpr e
    rw [this] at h3
    cases b <;> contradiction
  have hdiv : 2 ∣ total (pool c (!b) r)+m*i :=
    Nat.dvd_add (dvd_sum (fun x hx => even x hx)) (dvd_mul_of_dvd_right (even i hz) _)
  let d := total ((pool c b r).erase 5)+m*1
  have h₁' : Step c b (N k l) (2*l) d := by
    apply mkStep h (eraseMono poolMono 5) (mem_erase.mpr ⟨by decide,h₁⟩) _ hk _ rfl
    · rw [card_erase_of_mem h₅]; omega
    · exact fun x hx => bound x (mem_of_mem_erase hx)
  have := eraseTotal h₅
  have := eraseTotal h₃
  have h₂' : Step c b (N k l) (2*l) (d+2) := by
    apply mkStep h (eraseMono poolMono 3) (mem_erase.mpr ⟨by decide,h₁⟩) _ hk _ (by unfold d; omega)
    · rw [card_erase_of_mem h₃]; omega
    · exact fun x hx => bound x (mem_of_mem_erase hx)
  have := pTwo h₁' h₂' g hdiv
  unfold d at *
  omega
end Schur
