import QDiff4
namespace FourSquareRefinement.QuarticEdge
variable {p q l n m : ℕ} {x y a b c d Q L B J f g h : ℤ}

def near (Q x y : ℤ) := ∃ c d : ℤ, (c*x+d*y)^2=Q^2

structure Sample (q : ℕ) (x y : ℤ) : Prop where
  witness : near q x y
  pos : 0<form x y
  divides : (q:ℤ) ∣ form x y
  lim : form x y<7*(q:ℤ)^2
  alt : form x y<(q:ℤ)^2 ∨ (form x y:ZMod 8)=7

def available (q : ℕ) := ∃ x y : ℤ, Sample q x y

lemma near_pos (hQ : 0<Q) (hn : near Q x y) : 0<form x y := by
  obtain ⟨a,b,he⟩ := hn
  apply f_pos
  unfold len
  by_contra! h
  have hx : x=0 := by nlinarith
  have hy : y=0 := by nlinarith
  rw [hx,hy] at he
  nlinarith

lemma short (hq : 0<q) (hn : near q x y) (hd : (q:ℤ) ∣ form x y)
    (hs : form x y<(q:ℤ)^2) : available q :=
  ⟨x,y,hn,near_pos (by exact_mod_cast hq) hn,hd,by nlinarith,.inl hs⟩

lemma half (hq : q.Prime) (h₇ : q%8=7) (hn : near q x y) (hd : (q:ℤ) ∣ form x y)
    (he : 2 ∣ x) (hs : form x y<4*(q:ℤ)^2) : available q := by
  obtain ⟨a,rfl⟩ := he
  rw [halve] at hd hs
  have h : ¬(q:ℤ) ∣ 4 := by
    intro h'
    have := Int.le_of_dvd (by decide : (0:ℤ)<4) h'
    omega
  obtain ⟨c,d,hc⟩ := hn
  apply short hq.pos (x:=y) (y:=a)
  · exact ⟨d,2*c,by rw [← hc];ring⟩
  · exact ((Nat.prime_iff_prime_int.mp hq).dvd_mul.mp hd).resolve_left h
  linarith

lemma odd_square (hx : ¬(2:ℤ) ∣ x) : (x:ZMod 8)^2=1 := by
  obtain ⟨a,rfl⟩ : ∃ a : ℤ, x=2*a+1 := ⟨x/2,by omega⟩
  push_cast
  exact (by decide : ∀ a : ZMod 8, (2*a+1)^2=1) _

lemma both (hq : 0<q) (hn : near q x y) (hd : (q:ℤ) ∣ form x y)
    (hx : ¬(2:ℤ) ∣ x) (hy : ¬(2:ℤ) ∣ y) (hs : form x y<7*(q:ℤ)^2) : available q := by
  refine ⟨x,y,hn,near_pos (by exact_mod_cast hq) hn,hd,hs,.inr ?_⟩
  unfold form
  push_cast
  rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,odd_square hx,odd_square hy]
  decide


end FourSquareRefinement.QuarticEdge
