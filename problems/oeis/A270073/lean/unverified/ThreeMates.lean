import ThreeHeight
namespace FourSquareRefinement.Spin

def Separate (p q : Point) := p.polar q ≠ 0 ∧ |p.polar q| ≤ 4

lemma separated {p q : Point} {f g h j : Spin}
    (hp : f.Produces h p) (hq : g.Produces j q) (ho : f.omegaPair g=0)
    (h₁ : g.omegaPair h ≠ 0) (h₂ : |g.omegaPair h| ≤ 2)
    (h₃ : f.omegaPair j ≠ 0) (h₄ : |f.omegaPair j| ≤ 2) : Separate p q := by
  unfold Separate
  rw [crossPolar hp hq ho,abs_mul,abs_neg]
  exact ⟨mul_ne_zero (neg_ne_zero.mpr h₁) h₃,
    (mul_le_mul h₂ h₄ (abs_nonneg _) (by decide)).trans (by decide)⟩

structure Triple (v p q r : Point) : Prop where
  nullP : p.Q=0
  nullQ : q.Q=0
  nullR : r.Q=0
  normP : p.N ≤ 3000
  normQ : q.N ≤ 3000
  normR : r.N ≤ 3000
  polarP : p.polar v=0
  polarQ : q.polar v=0
  polarR : r.polar v=0
  pq : Separate p q
  pr : Separate p r
  qr : Separate q r

lemma matesTriple {v p q r : Point} {f g a b c : Spin} (hv : g.Produces f v)
    (hp : Mate v p f (g.addMul g (-1) 0) a) (hq : Mate v q g f b)
    (hr : Mate v r (f.addMul g 1 1) f c) : Triple v p q r := by
  have ha : (g.addMul g (-1) 0).omegaPair a= -(g.omegaPair a) := by
    simp only [omegaPair,addMul]; ring
  have h₁ := hp.trans
  have h₂ := hp.pairing
  rw [ha,neg_ne_zero] at h₁
  rw [ha,abs_neg] at h₂
  have hfg := (negative hv).1
  have hfg' : f.omegaPair g=0 := by simp only [omegaPair,addMul] at *; linarith only [hfg]
  refine ⟨cone hp.produces,cone hq.produces,cone hr.produces,hp.small,hq.small,hr.small,
    hp.polar,hq.polar,hr.polar,separated hp.produces hq.produces hfg' h₁ h₂ hq.trans hq.pairing,
    ?_,?_⟩
  · have ht : (f.addMul g 1 1).omegaPair a=g.omegaPair a := by
      have h := hp.produces.1
      simp only [omegaPair,addMul] at h ⊢
      linear_combination h
    apply separated hp.produces hr.produces _ (by rwa [ht]) (by rwa [ht]) hr.trans hr.pairing
    simp only [omegaPair,addMul] at hfg' ⊢
    linear_combination hfg'
  · have ht : (f.addMul g 1 1).omegaPair b=f.omegaPair b := by
      have h := hq.produces.1
      simp only [omegaPair,addMul] at h ⊢
      linear_combination h
    have hu : g.omegaPair c= -(f.omegaPair c) := by
      have h := hr.produces.1
      simp only [omegaPair,addMul] at h ⊢
      linear_combination h
    apply separated hq.produces hr.produces _ (by rw [ht]; exact hq.trans)
      (by rw [ht]; exact hq.pairing) (by rw [hu,neg_ne_zero]; exact hr.trans)
      (by rw [hu,abs_neg]; exact hr.pairing)
    simp only [omegaPair,addMul] at hfg' ⊢
    linear_combination -hfg'

theorem threeMates {v : Point} (hq : v.Q=0)
    (hn : 10000<v.N) (h : ¬Split v) :
    ∃ p q r : Point, Triple v p q r := by
  obtain ⟨f,g,hv,hf,hfg⟩ := twoDirections hq (by omega)
  obtain ⟨hb,p,a,hp⟩ := smallMate (negative hv) hn (by linarith [Kbound f]) h
  obtain ⟨hg,ht⟩ := twoBound hv (by omega) hf hfg hb
  obtain ⟨_,q,b,hq'⟩ := smallMate hv hn hg h
  obtain ⟨_,r,c,hr⟩ := smallMate (shifted hv) hn ht h
  exact ⟨p,q,r,matesTriple hv hp hq' hr⟩

end FourSquareRefinement.Spin
