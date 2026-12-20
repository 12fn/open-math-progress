import Weights
open Finset
namespace Quipu

abbrev Point := ℕ × ℕ × ℕ
def spine (i : ℕ) : Point := (i,0,0)
def dist (x y : Point) : ℤ :=
  if x.1 = y.1 ∧ x.2.1 = y.2.1 then |(x.2.2:ℤ) - y.2.2|
  else |(x.1:ℤ) - y.1| + x.2.2 + y.2.2
theorem dsym (x y : Point) : dist x y = dist y x := by
  simp only [dist, eq_comm (a:=y.1) (b:=x.1), eq_comm (a:=y.2.1) (b:=x.2.1)]
  split <;> rw [abs_sub_comm]; ring
theorem d0 (x : Point) : dist x x = 0 := by simp [dist]
@[simp] theorem dsp (i : ℕ) (x : Point) :
    dist (spine i) x = |(i:ℤ)-x.1| + x.2.2 := by
  by_cases h : i = x.1 ∧ 0 = x.2.1
  · simp [dist,spine,h.1,h.2.symm]
  · simp [dist,spine,h]
theorem dpos_arm (i j h b c k : ℕ) (e : (i,j,h+1) ≠ (b,c,k)) :
    0 < dist (i,j,h+1) (b,c,k) := by
  simp only [Prod.mk.injEq,ne_eq] at e
  unfold dist; simp only; split <;> (first | omega | simp only [abs_eq_max_neg]; omega)

structure Shape where
  n : ℕ
  m : ℕ
  site : ℕ → ℕ
  inside : ∀ j < m, 1 ≤ site j ∧ site j ≤ n

namespace Shape
variable (S : Shape) (L : ℕ → ℕ)
def ray (j h : ℕ) : Point := (S.site j,j,h+1)
def string (n : ℕ) := (range (n+2)).image spine
def vertices := string S.n ∪ (range S.m).biUnion fun j => (range (L j)).image (S.ray j)

theorem mem (x : Point) : x ∈ S.vertices L ↔
    (∃ i < S.n+2, x = spine i) ∨ ∃ j < S.m, ∃ h < L j, x = S.ray j h := by
  simp [vertices,string,eq_comm]
@[simp] theorem root (i) : spine i ∈ S.vertices L ↔ i < S.n+2 := by
  simp [mem,spine,ray]
@[simp] theorem arm (j h) : S.ray j h ∈ S.vertices L ↔ j < S.m ∧ h < L j := by
  simp [mem,spine,ray]
theorem loc {x} (hx : x ∈ S.vertices L) : x.1 < S.n+2 := by
  rcases (S.mem L x).mp hx with ⟨i,hi,rfl⟩|⟨j,hj,h,_,rfl⟩
  · exact hi
  · have := S.inside j hj; simp [ray]; omega

def predRay (j h : ℕ) := if h = 0 then spine (S.site j) else S.ray j (h-1)
theorem predOk (j h : ℕ) (hj : j < S.m) (hh : h < L j) :
    S.predRay j h ∈ S.vertices L ∧ dist (S.ray j h) (S.predRay j h) = 1 := by
  have := S.inside j hj
  unfold predRay; split
  · rw [dsym]; simp [ray]; omega
  · rw [S.arm]; simp [ray,dist]; (first | omega | simp only [abs_eq_max_neg]; omega)

theorem neighRay (j h) (z : Point) (hz : z ∈ S.vertices L) :
    dist (S.ray j h) z = 1 ↔ z = S.predRay j h ∨ z = S.ray j (h+1) := by
  rcases (S.mem L z).mp hz with ⟨i,hi,rfl⟩|⟨k,hk,t,ht,rfl⟩
  · rw [dsym,dsp]; unfold predRay; split <;> simp [ray,spine] <;> (first | omega | simp only [abs_eq_max_neg]; omega)
  · unfold predRay; split <;> simp [ray,spine,dist] <;> split_ifs <;> (first | omega | simp only [abs_eq_max_neg]; omega)

theorem neighSp (i) (z : Point) (hz : z ∈ S.vertices L) :
    dist (spine i) z = 1 ↔
      (∃ a, z = spine a ∧ |(i:ℤ)-a| = 1) ∨ ∃ j < S.m, S.site j = i ∧ z = S.ray j 0 := by
  rcases (S.mem L z).mp hz with ⟨a,ha,rfl⟩|⟨j,hj,h,hh,rfl⟩
  · simp [spine,ray,dist]; split_ifs <;> (first | omega | simp only [abs_eq_max_neg]; omega)
  · rw [dsp]; simp [ray,spine,hj]; (first | omega | simp only [abs_eq_max_neg]; omega)

theorem rise (j h : ℕ) (x : Point) :
    dist (S.ray j (h+1)) x =
      if x.1 = S.site j ∧ x.2.1 = j ∧ h+1 < x.2.2 then
        dist (S.ray j h) x - 1 else dist (S.ray j h) x + 1 := by
  simp only [ray,dist]; split_ifs <;> (first | omega | simp only [abs_eq_max_neg]; omega)
theorem fall (j h : ℕ) (x : Point) (ne : S.ray j h ≠ x) :
    dist (S.predRay j h) x =
      if x.1 = S.site j ∧ x.2.1 = j ∧ h+1 < x.2.2 then
        dist (S.ray j h) x + 1 else dist (S.ray j h) x - 1 := by
  rcases x with ⟨a,b,c⟩
  simp only [ray, ne_eq, Prod.mk.injEq] at ne
  unfold predRay; split
  · rw [dsp]; simp only [ray,dist]; split_ifs <;> (first | omega | simp only [abs_eq_max_neg]; omega)
  · simp only [ray,dist]; split_ifs <;> (first | omega | simp only [abs_eq_max_neg]; omega)
theorem start (j : ℕ) (x : Point) :
    dist (S.ray j 0) x =
    if x.1 = S.site j ∧ x.2.1 = j ∧ 0 < x.2.2 then dist (spine (S.site j)) x - 1
    else dist (spine (S.site j)) x + 1 := by
  simp only [dsp]; simp only [ray,dist]; split_ifs <;> (first | omega | simp only [abs_eq_max_neg]; omega)

theorem stepRay (j h) (hj : j < S.m) (hh : h < L j)
    (y) (hy : y ∈ S.vertices L) (ne : S.ray j h ≠ y) :
    ∃ z ∈ ns (S.vertices L) dist (S.ray j h), dist z y = dist (S.ray j h) y - 1 ∧
      ∀ w ∈ ns (S.vertices L) dist (S.ray j h), w ≠ z → dist w y = dist (S.ray j h) y + 1 := by
  by_cases g : y.1 = S.site j ∧ y.2.1 = j ∧ h+1 < y.2.2
  · have k : h+1 < L j := by
      rcases (S.mem L y).mp hy with ⟨i,_,rfl⟩|⟨a,_,t,ht,rfl⟩
      · simp [spine] at g
      · simp only [ray] at g; rw [← g.2.1]; omega
    have a := (S.arm L j (h+1)).mpr ⟨hj,k⟩
    refine ⟨_, mem_filter.mpr ⟨a,(S.neighRay L j h _ a).mpr (.inr rfl)⟩,?_,?_⟩
    · rw [S.rise,if_pos g]
    intro w hw n
    obtain ⟨kw,ew⟩ := mem_filter.mp hw
    rw [((S.neighRay L j h _ kw).mp ew).resolve_right n,S.fall j h y ne,if_pos g]
  refine ⟨_,mem_filter.mpr (S.predOk L j h hj hh),?_,?_⟩
  · rw [S.fall j h y ne,if_neg g]
  intro w hw n
  obtain ⟨kw,ew⟩ := mem_filter.mp hw
  rw [((S.neighRay L j h _ kw).mp ew).resolve_left n,S.rise,if_neg g]

theorem stepSp (i) (hi : i < S.n+2)
    (y) (hy : y ∈ S.vertices L) (ne : spine i ≠ y) :
    ∃ z ∈ ns (S.vertices L) dist (spine i), dist z y = dist (spine i) y - 1 ∧
      ∀ w ∈ ns (S.vertices L) dist (spine i), w ≠ z → dist w y = dist (spine i) y + 1 := by
  have hl := S.loc L hy
  by_cases e : y.1 = i
  · rcases (S.mem L y).mp hy with ⟨a,_,rfl⟩|⟨j,hj,t,ht,rfl⟩
    · change a = i at e; subst a; contradiction
    change S.site j = i at e
    subst i
    have ok := (S.arm L j 0).mpr ⟨hj,by omega⟩
    refine ⟨_,mem_filter.mpr ⟨ok,(S.neighSp L _ _ ok).mpr (.inr ⟨j,hj,rfl,rfl⟩)⟩,?_,?_⟩
    · rw [S.start,if_pos (by simp [ray])]
    intro w hw hn
    obtain ⟨kw,ew⟩ := mem_filter.mp hw
    rcases (S.neighSp L _ _ kw).mp ew with ⟨a,rfl,ea⟩|⟨b,_,eb,rfl⟩
    · rw [dsp,dsp]; simp only [ray,abs_eq_max_neg] at *; omega
    · have bne : j ≠ b := by rintro rfl; contradiction
      rw [S.start,if_neg (by simp [ray,bne]),eb]
  obtain ⟨a,ha,da,dy⟩ : ∃ a : ℕ, a < S.n+2 ∧ |(i:ℤ)-a| = 1 ∧
      |(a:ℤ)-y.1| = |(i:ℤ)-y.1| - 1 := by
    by_cases c : i < y.1
    · exact ⟨i+1,by simp only [abs_eq_max_neg]; omega⟩
    exact ⟨i-1,by simp only [abs_eq_max_neg]; omega⟩
  refine ⟨spine a,mem_filter.mpr ⟨(S.root L a).mpr ha,by rw [dsp]; simpa [spine]⟩,?_,?_⟩
  · rw [dsp,dsp,dy]; ring
  intro w hw hn
  obtain ⟨kw,ew⟩ := mem_filter.mp hw
  rcases (S.neighSp L _ _ kw).mp ew with ⟨b,rfl,eb⟩|⟨b,_,eb,rfl⟩
  · have bn : b ≠ a := by rintro rfl; contradiction
    rw [dsp,dsp]; simp only [abs_eq_max_neg] at *; omega
  · rw [S.start,if_neg (by simp [eb,e]),eb]

def tree : Tree Point where
  s := S.vertices L
  d := dist
  sym := dsym
  zero := d0
  pos := by
    intro x hx y hy ne
    rcases (S.mem L x).mp hx with ⟨a,_,rfl⟩|⟨j,_,h,_,rfl⟩
    · rcases (S.mem L y).mp hy with ⟨b,_,rfl⟩|⟨k,_,t,_,rfl⟩
      · have ab : a ≠ b := by rintro rfl; contradiction
        rw [dsp]; simp only [spine,abs_eq_max_neg]; omega
      rw [dsym]; exact dpos_arm _ _ _ _ _ _ (Ne.symm ne)
    exact dpos_arm _ _ _ _ _ _ ne
  step := by
    intro x hx y hy ne
    rcases (S.mem L x).mp hx with ⟨a,ha,rfl⟩|⟨j,hj,h,hh,rfl⟩
    · exact S.stepSp L a ha _ hy ne
    exact S.stepRay L j h hj hh _ hy ne


def fiber (i : ℕ) := (range S.m).filter (fun j => S.site j = i)
def wt (i : ℕ) : ℤ := (#(S.fiber i)+1).choose 2
def total := ∑ i ∈ range (S.n+2), S.wt i
def tr (j : ℕ) := ∑ i ∈ range (S.n+2), S.wt i * |(i:ℤ) - S.site j|
def good := ∀ j < S.m, 0 < L j

theorem hasN (x) (hx : x ∈ (S.tree L).s) : ((S.tree L).N x).Nonempty := by
  by_cases h : x = spine 0
  · subst x; exact ⟨spine 1, (S.tree L).memN.mpr ⟨(S.root L _).mpr (by omega),by
      change dist (spine 0) (spine 1) = 1; decide⟩⟩
  obtain ⟨z,hz,_⟩ := (S.tree L).step _ hx _ ((S.root L 0).mpr (by omega)) h
  exact ⟨z,hz⟩

theorem smallArm (j h) : #((S.tree L).N (S.ray j h)) ≤ 2 := by
  have sub : (S.tree L).N (S.ray j h) ⊆ {S.predRay j h,S.ray j (h+1)} := by
    intro z hz
    obtain ⟨k,e⟩ := (S.tree L).memN.mp hz
    simpa using (S.neighRay L j h z k).mp e
  exact le_trans (card_le_card sub) (card_le_two)
theorem smallEnd (i) (e : ¬ (1 ≤ i ∧ i ≤ S.n)) (hi : i < S.n+2) :
    #((S.tree L).N (spine i)) ≤ 1 ∧ S.fiber i = ∅ := by
  constructor
  · have sub : (S.tree L).N (spine i) ⊆ {spine (if i = 0 then 1 else S.n)} := by
      intro z hz
      obtain ⟨k,f⟩ := (S.tree L).memN.mp hz
      have hl := S.loc L k
      rcases (S.neighSp L _ _ k).mp f with ⟨a,rfl,ea⟩|⟨b,hb,eb,rfl⟩
      · change a < S.n+2 at hl
        rw [mem_singleton]; congr 1; simp only [abs_eq_max_neg] at ea; split <;> omega
      have := S.inside b hb; omega
    simpa using card_le_card sub
  · ext j; simp [fiber]; intro hj; have := S.inside j hj; omega

theorem degree (ok : S.good L) (i) (lo : 1 ≤ i) (hi : i ≤ S.n) :
    #((S.tree L).N (spine i)) = #(S.fiber i) + 2 := by
  let F := (S.fiber i).image (fun j => S.ray j 0)
  have me (z) : z ∈ F ↔ ∃ j < S.m, S.site j = i ∧ z = S.ray j 0 := by
    simp [F,fiber,and_assoc,eq_comm]
  have eq : (S.tree L).N (spine i) = insert (spine (i-1)) (insert (spine (i+1)) F) := by
    ext z; rw [(S.tree L).memN,mem_insert,mem_insert,me]
    constructor
    · rintro ⟨k,f⟩
      rcases (S.neighSp L _ _ k).mp f with ⟨a,rfl,ea⟩|h
      · simp only [abs_eq_max_neg] at ea
        rcases show a = i-1 ∨ a = i+1 by omega with g|g
        · left; rw [g]
        · right; left; rw [g]
      exact .inr (.inr h)
    rintro (rfl|rfl|⟨j,hj,ej,rfl⟩)
    · exact ⟨(S.root L _).mpr (by omega),by
        change dist _ _ = 1; rw [dsp]; simp only [spine,abs_eq_max_neg]; omega⟩
    · exact ⟨(S.root L _).mpr (by omega),by
        change dist _ _ = 1; rw [dsp]; simp only [spine,abs_eq_max_neg]; omega⟩
    · exact ⟨(S.arm L _ _).mpr ⟨hj,ok _ hj⟩,by
        change dist _ _ = 1; rw [dsp]; simp [ray,ej]⟩
  have k (a) : spine a ∉ F := by simp [me,spine,ray]
  have ne : spine (i-1) ≠ spine (i+1) := by simp [spine]
  have cf : #F = #(S.fiber i) :=
    card_image_of_injective _ (by intro a b h; simpa [ray] using (congrArg (fun p : Point => p.2.1) h))
  rw [eq,card_insert_of_notMem (by simp [k,ne]),card_insert_of_notMem (k _),cf]

theorem weight (ok : S.good L) (i) (hi : i < S.n+2) :
    (S.tree L).r (spine i) = S.wt i := by
  unfold Tree.r wt
  by_cases e : 1 ≤ i ∧ i ≤ S.n
  · rw [S.degree L ok i e.1 e.2]; rfl
  obtain ⟨h,f⟩ := S.smallEnd L i e hi
  rw [f,card_empty,Nat.choose_eq_zero_of_lt (by omega :
      #((S.tree L).N (spine i)) - 1 < 2)]
  decide

theorem splitSum (f : Point → ℤ) :
    (∑ x ∈ (S.tree L).s, f x) = (∑ i ∈ range (S.n+2), f (spine i)) +
    ∑ j ∈ range S.m, ∑ h ∈ range (L j), f (S.ray j h) := by
  change (∑ x ∈ S.vertices L, f x) = _
  unfold vertices string
  rw [sum_union (by
      rw [disjoint_left]
      intro x hx k
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      simp [ray,spine] at k),
    sum_image (by intro i _ k _ h; simpa [spine] using h),
    sum_biUnion (by
      intro i _ j _ n; apply disjoint_left.mpr; intro x hx k
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      obtain ⟨b,_,e⟩ := mem_image.mp k
      exact n (congrArg (fun p : Point => p.2.1) e.symm))]
  congr 1
  apply sum_congr rfl; intro j hj
  exact sum_image (by intro i _ k _ h; simpa [ray] using h)

theorem collapse (ok : S.good L) (f : Point → ℤ) :
    (∑ x ∈ (S.tree L).s, (S.tree L).r x * f x) =
    ∑ i ∈ range (S.n+2), S.wt i * f (spine i) := by
  rw [S.splitSum]
  have h (j t) : (S.tree L).r (S.ray j t) = 0 := by
    have := S.smallArm L j t
    unfold Tree.r
    rw [Nat.choose_eq_zero_of_lt (by omega :
      #((S.tree L).N (S.ray j t)) - 1 < 2)]; rfl
  simp only [h,zero_mul,sum_const_zero,add_zero]
  exact sum_congr rfl fun i hi => by rw [S.weight L ok i (mem_range.mp hi)]

end Shape
end Quipu
