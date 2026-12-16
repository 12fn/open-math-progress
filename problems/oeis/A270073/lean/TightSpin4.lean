import ExchangeOdd4
namespace FourSquareRefinement.Spin
variable {p : Point} {f g : Spin} {n : ℕ}

structure Tight (n : ℕ) (f : Spin) : Prop where
  pos : 0 < f.H
  height : f.H^2 ≤ 8*(n:ℤ)
  bound : f.K ≤ 9*(n:ℤ)
  unit : ¬3 ∣ f.K
  odd : ¬paired f
  res : n%4=3 → f.K%8=2 ∨ f.K%8=3 ∨ f.K%8=6

lemma Tight.small (ht : Tight n f) : Cornacchia.Small n f :=
  ⟨ht.pos,by linarith [ht.height],Kpos ht.pos,by linarith [ht.bound],ht.unit⟩

lemma Tight.det {u v : Point} (ht : Tight n f) (hf : f.Fixed u v) :
    u.N*v.N-(u.dot v)^2=f.K := fixedDet hf ht.odd

lemma Tight.left {u v : Point} (ht : Tight n f) (hf : f.Fixed u v) :
    u.N^2 ≤ 12*(n:ℤ) := by linarith [hf.bound,ht.det hf,ht.bound]

lemma tightOfGood (hn : 0<n) (hg : Good n) :
    ∃ f : Spin, Tight n f ∧ ∃ p : Point, f.Contains p ∧ 0≤p.x*p.y ∧ p.N=n := by
  obtain ⟨p,hq,hs,hpn⟩ := pointOfGood hg
  obtain ⟨q,hqq,f,g,hp,hl⟩ := lowPair hq (by omega)
  have hh : q.N=n ∧ 0≤q.x*q.y := by
    rcases hqq with rfl|rfl
    · exact ⟨hpn,hs⟩
    rw [exchangeSign,exchangeNorm]; exact ⟨hpn,hs⟩
  have hq' := hh.1
  have hpos : 0<q.N := by omega
  have he := hl.odd hp hpos
  have hu := (hl.height hp hpos).trans (gramBound hp)
  rw [hq'] at hu
  exact ⟨f,⟨Hpos hp hpos,hu,by linarith [Kbound f],hl.three hp hpos,he,
    fun h => residue hp he (by omega)⟩,q,⟨g,hp⟩,hh.2,hh.1⟩


end FourSquareRefinement.Spin
