import Prefix
namespace Schur
open Finset
variable {a p m l k t r n i : ℕ} {b : Bool} {c : ℕ → Bool}

theorem largeA (hl : 3 ≤ l) (hk : l < k) : 2*l < A k l := by
  have : l ≤ C l := by nlinarith only [hl,twice l]
  unfold A; omega

theorem largeN (hl : 3 ≤ l) (hk : l < k) : k*A k l + (A k l-l) ≤ N k l ∧
    A k l+2*l ≤ k*A k l ∧ A k l+k*(l-1)+l ≤ N k l := by
  have ha := largeA hl hk
  have h₁ := Nat.mul_le_mul_right (A k l) (by omega : 3 ≤ k)
  have h₂ := Nat.mul_le_mul_left k (show 2*l ≤ A k l by omega)
  have h₃ := Nat.mul_le_mul_left k (show l-1 ≤ l by omega)
  have hf : A k l + l ≤ k*l := by
    have := Nat.mul_le_mul_right (l-1) hk
    have := congrArg (fun z => k*z) (Nat.sub_add_cancel (by omega : 1 ≤ l))
    have := congrArg (fun z => l*z) (Nat.sub_add_cancel (by omega : 1 ≤ l))
    unfold A
    nlinarith only [hl,twice l,
      Nat.mul_le_mul_right (l-1) hk,
      congrArg (fun z => k*z) (Nat.sub_add_cancel (by omega : 1 ≤ l)),
      congrArg (fun z => l*z) (Nat.sub_add_cancel (by omega : 1 ≤ l))]
  unfold N
  constructor
  · omega
  constructor
  · omega
  · linarith only [hf,h₂,h₃,Nat.zero_le (A k l-l),Nat.zero_le (C l)]

theorem offsets (hl : 3 ≤ l) (a : ℕ) :
    ∃ S : Finset ℕ, S.card=l ∧ a+1 ∈ S ∧ total S=l*a+2*C l ∧
      ∀ x ∈ S, a ≤ x ∧ x+2 ≤ a+2*l := by
  induction l,hl using Nat.le_induction with
  | base =>
    have hz : a+1 ∉ ({a+2,a+3} : Finset ℕ) := by simp
    have hy : a+2 ∉ ({a+3} : Finset ℕ) := by simp
    refine ⟨{a+1,a+2,a+3},?_,by simp,?_,?_⟩
    · rw [card_insert_of_notMem hz,card_insert_of_notMem hy,card_singleton]
    · unfold total
      rw [sum_insert hz,sum_insert hy,sum_singleton,show C 3=3 from rfl]; omega
    · intro x hx; simp only [mem_insert,mem_singleton] at hx; omega
  | succ l hl ih =>
    obtain ⟨S,hc,ha,ht,hb⟩ := ih
    have hn : a+2*l ∉ S := fun h => by have := hb _ h; omega
    refine ⟨insert (a+2*l) S,by rw [card_insert_of_notMem hn,hc],mem_insert_of_mem ha,?_,?_⟩
    · unfold total at *
      rw [sum_insert hn,ht,Cs,add_mul,one_mul]; omega
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · omega
      · have := hb x hx; omega

theorem pure (h : ¬ Hit false k l (N k l) c) (hl : 3 ≤ l)
    (hk : k=l+m) (hm : 1 ≤ m) (hp : ∀ i, 1 ≤ i → i ≤ l → c i=b) : False := by
  have ha := largeA hl (show l < k by omega)
  obtain ⟨h₀,hN,_⟩ := largeN hl (show l < k by omega)
  let D := A k l-l
  have hD : D+l=A k l := by unfold D; omega
  let S := block 1 (l-1)
  have hs : S.card+1=l := by unfold S; rw [bcard]; omega
  have mono : Mono c b S := by
    intro x hx
    rw [inside] at hx
    exact ⟨by omega,hp _ (by omega) (by omega)⟩
  have he : D=total S+m*1 := by
    unfold S D A
    rw [btotal]
    have g := Cs (l-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ l)] at g
    omega
  have one : 1 ∈ S := by rw [inside]; omega
  have two : 2 ∈ S := by rw [inside]; omega
  have hup : ∀ x ∈ S, x < l := by intro x hx; rw [inside] at hx; omega
  have d : Step c b (N k l) l D := mkStep h mono one hs hk hup he
  have d' : Step c b (N k l) l (D+1) := by rw [he]; exact oneMore h mono one two hs hk hm hup
  have small : ∀ i, i < l → c (A k l+i)= !b := by
    intro i hi
    have g : Mono c b (block 1 l) := by
      intro x hx; rw [inside] at hx
      exact ⟨by omega,hp _ (by omega) (by omega)⟩
    apply opposite h _ (by omega)
    apply twoRep (S:=block 1 l) (i:=m-1) (m:=1) (x:=1) (y:=1+i) g
      (inside.mpr (by omega)) (inside.mpr (by omega)) bcard (by omega)
    rw [btotal]; unfold A; omega
  by_cases ex : ∃ z, 1 ≤ z ∧ z ≤ 2*l ∧ c z = !b
  · obtain ⟨z,hz,hz',hcol⟩ := ex
    let V := block (A k l) (l-1)
    let t := A k l+l-2
    have zn : z ∉ V := by rw [inside]; omega
    have v : Mono c (!b) (insert z V) := by
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact ⟨hz,hcol⟩
      · rw [inside] at hx
        exact ⟨by omega,by simpa [Nat.add_sub_of_le hx.1] using small (x-A k l) (by omega)⟩
    have up : ∀ x ∈ insert z V, x ≤ t := by
      intro x hx
      rw [mem_insert,inside] at hx
      unfold t; omega
    have tg : t ∈ V := by rw [inside]; unfold t; omega
    have ts : l ≤ t ∧ z < t := by unfold t; omega
    have g := yPeriod h v (mem_insert_self _ _) (mem_insert_of_mem tg) ts.2 up
      (by rw [card_insert_of_notMem zn,bcard]; omega) hk (d:=D)
      (fun i hi => d i (by omega)) (fun i hi => d' i (by omega))
    have e : total (insert z V) = z+((l-1)*A k l+C (l-1)) := by
      rw [← btotal]; unfold total; rw [sum_insert zn]
    rw [e] at g
    have := pureBound hl hm hk
    unfold D at *
    linarith only [g,this,Nat.mul_le_mul_left (m+1) hz']
  have more : ∀ x, 1 ≤ x → x ≤ 2*l → c x=b := by
    intro x hp ht
    have : c x ≠ !b := fun g => ex ⟨x,hp,ht,g⟩
    cases b <;> simpa using this
  have wide : ∀ x, A k l ≤ x → x+2 ≤ A k l+2*l → c x = !b := by
    intro x hx ht
    let v := min l (x-A k l)
    let w := x-A k l-v+1
    have vw : l ≤ l+v ∧ l+v ≤ 2*l ∧ 1 ≤ w ∧ w < l ∧ x=A k l+v+(w-1) := by
      unfold w v; omega
    have hn : l+v ∉ S := fun he => by have := hup _ he; omega
    have g : Mono c b (insert (l+v) S) := by
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact ⟨by omega,more _ (by omega) vw.2.1⟩
      · exact mono _ hy
    have hw : w ∈ S := inside.mpr (by omega)
    apply opposite h _ (by omega)
    apply twoRep (i:=m-1) (m:=1) g (mem_insert_of_mem one) (mem_insert_of_mem hw)
      (by rw [card_insert_of_notMem hn]; omega) (by omega)
    unfold total at *
    rw [sum_insert hn]
    omega
  have base : c (k*A k l+C l)=b := by
    have g : Mono c (!b) (block (A k l) l) := by
      intro x hx; rw [inside] at hx
      exact ⟨by omega,wide x hx.1 (by omega)⟩
    rw [← Bool.not_not b]
    apply opposite h _ (by unfold N; omega)
    apply oneRep g (x:=A k l) (inside.mpr (by omega)) bcard hk
    rw [btotal,hk,add_mul]; omega
  obtain ⟨U,hc,hu,ht,hb⟩ := offsets hl (A k l)
  have g : Mono c (!b) U := by
    intro x hx
    obtain ⟨h1,h2⟩ := hb _ hx
    exact ⟨by omega,wide x h1 h2⟩
  have endc : c (N k l)=b := by
    rw [← Bool.not_not b]
    apply opposite h _ le_rfl
    apply oneRep g hu hc hk
    rw [ht]
    unfold N
    have := congrArg (fun z => z*A k l) hk
    have e : A k l-l=C l+m := by unfold A; omega
    rw [e]; linarith
  have := d _ (by omega) (by unfold N D; omega) base
  change c (N k l) = !b at this
  rw [endc] at this
  cases b <;> contradiction
end Schur
