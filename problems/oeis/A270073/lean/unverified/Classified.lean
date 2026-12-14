import Translate
namespace FourSquareRefinement.Frame

def PlusOrbit (n : ℕ) (r s : ℤ) : Prop :=
  ∃ a b k : ℤ, ∃ w : List Change, a^2=r^2 ∧ b^2=s^2 ∧ (k=0 ∨ k=1) ∧
    Ready n ((posStart (2*a) (2*b) k).walk w) true

def MinusOrbit (n : ℕ) (r s : ℤ) : Prop :=
  ∃ u k i j g h : ℤ, ∃ w : List Move, u^2=r^2 ∧ (k=0 ∨ k=1) ∧
    (2*g+1)^2-6*h^2=1 ∧
    Ready n ((((negStart (2*u) (2*s) k).slide i j).boost g h).act w) false

lemma ofPlusOrbit {n : ℕ} {r s : ℤ} (hn : (n:ℤ)=r^2+6*s^2)
    (ho : PlusOrbit n r s) : Good n := by
  obtain ⟨a,b,k,w,ha,hb,_,hr⟩ := ho
  apply ofReadyPlus _ hr
  rw [walkF,hn,← ha,← hb]
  simp only [posF,posStart]
  ring

lemma ofMinusOrbit {n : ℕ} {r s : ℤ} (hn : (n:ℤ)=6*s^2-r^2)
    (ho : MinusOrbit n r s) : Good n := by
  obtain ⟨u,k,i,j,g,h,w,hu,_,he,hr⟩ := ho
  apply ofReadyMinus _ hr
  rw [actF,boostF _ he,slideF,hn,← hu]
  simp only [F,negStart]
  ring

lemma plusFromGood {n : ℕ} {r s : ℤ} (hn : (n:ℤ)=r^2+6*s^2) (hg : Good n) :
    ∃ a b k : ℤ, ∃ w : List Change, (n:ℤ)=a^2+6*b^2 ∧
      Ready n ((posStart (2*a) (2*b) k).walk w) true := by
  obtain ⟨p,hp,hr⟩ := (readyOfGood hg).1
  obtain ⟨x,y,k,w,he,hw⟩ := plusLine p
    (show p.posF=(2*r)^2+6*(2*s)^2 by rw [hp,hn]; ring)
  obtain ⟨a,b,ha,hb⟩ := evenPrim (a:=x) (b:=y) (.inl ⟨n,he.symm.trans hp⟩)
  rw [ha,hb] at he hw
  refine ⟨a,b,k,w,?_,by rwa [hw]⟩
  linarith

lemma minusFromGood {n : ℕ} {r s : ℤ} (hn : (n:ℤ)=6*s^2-r^2) (hg : Good n) :
    ∃ a b k : ℤ, ∃ w : List Move, (n:ℤ)=6*b^2-a^2 ∧
      Ready n ((negStart (2*a) (2*b) k).act w) false := by
  obtain ⟨p,hp,hr⟩ := (readyOfGood hg).2
  obtain ⟨x,y,k,w,he,hw⟩ := minusLine p
    (show p.F=6*(2*s)^2-(2*r)^2 by rw [hp,hn]; ring)
  obtain ⟨a,b,ha,hb⟩ := evenPrim (a:=x) (b:=y) (.inr ⟨n,he.symm.trans hp⟩)
  rw [ha,hb] at he hw
  refine ⟨a,b,k,w,?_,by rwa [hw]⟩
  linarith


lemma largeCoprime {n : ℕ} (hp : n.Prime) (hl : 6 < n) : n.Coprime 6 :=
  hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hl)

theorem classifyPlus {n : ℕ} (hp : n.Prime) (hl : 6 < n)
    {r s : ℤ} (hn : (n:ℤ)=r^2+6*s^2) : Good n ↔ PlusOrbit n r s := by
  refine ⟨fun hg => ?_,ofPlusOrbit hn⟩
  obtain ⟨a,b,k,w,he,hw⟩ := plusFromGood hn hg
  obtain ⟨u,g,j,hu,hg',ha,hb⟩ := primeUnit hp (e:=1) (by decide)
    (show (n:ℤ)=6*s^2+1*r^2 by linarith) (show (n:ℤ)=6*b^2+1*a^2 by linarith)
  have hj : j=0 := by
    by_contra hne
    nlinarith [sq_pos_of_ne_zero hne,sq_nonneg g]
  have hu' : u^2=r^2 := by rcases hu with h|h <;> simp [h]
  obtain ⟨d,z,hd,hz⟩ :=
    plusTranslate (primaryCoprime hp.squarefree (largeCoprime hp hl) (.inl he)) k
  rw [hj] at ha hb hg'
  have hgsq : g^2=1 := by linarith
  refine ⟨a,b,d,z ++ w,?_,?_,hd,by rwa [walkAppend,hz]⟩
  · simp only [ha,mul_zero,zero_mul,sub_zero,mul_pow,hgsq,one_mul,hu']
  · simp only [hb,mul_zero,zero_mul,add_zero,mul_pow,hgsq,one_mul]

lemma unitOdd {g h : ℤ} (he : g^2-6*h^2=1) : ∃ z : ℤ, g=2*z+1 := by
  have hh := congrArg (fun x : ℤ => (x:ZMod 2)) he
  push_cast at hh
  have ho : ∀ a b : ZMod 2, a^2-6*b^2=1 → a=1 := by decide
  have hd : 2 ∣ g-1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (by push_cast; rw [ho _ _ hh,sub_self])
  obtain ⟨z,hz⟩ := hd
  exact ⟨z,by omega⟩

theorem classifyMinus {n : ℕ} (hp : n.Prime) (hl : 6 < n)
    {r s : ℤ} (hn : (n:ℤ)=6*s^2-r^2) : Good n ↔ MinusOrbit n r s := by
  refine ⟨fun hg => ?_,ofMinusOrbit hn⟩
  obtain ⟨a,b,k,w,he,hw⟩ := minusFromGood hn hg
  obtain ⟨u,g,h,hu,hg',ha,hb⟩ := primeUnit hp (e:= -1) (by decide)
    (show (n:ℤ)=6*s^2+(-1)*r^2 by linarith) (show (n:ℤ)=6*b^2+(-1)*a^2 by linarith)
  have hu' : u^2=r^2 := by rcases hu with h|h <;> simp [h]
  have hg0 : g^2-6*h^2=1 := by linarith
  obtain ⟨z,hz⟩ := unitOdd hg0
  have hb' : g*s-h*u = b := by linarith
  have hn' : (n:ℤ) = 6*s^2-u^2 := by rw [hu',hn]
  obtain ⟨d,i,j,hd,hij⟩ :=
    minusTranslate (primaryCoprime hp.squarefree (largeCoprime hp hl) (.inr hn')) (k-u+a)
  refine ⟨u,d,i,j,z,h,w,hu',hd,by rwa [← hz],?_⟩
  rw [hij,boostStart,← hz,← ha,hb',show k-u+a+u-a=k by ring]
  exact hw

end FourSquareRefinement.Frame
