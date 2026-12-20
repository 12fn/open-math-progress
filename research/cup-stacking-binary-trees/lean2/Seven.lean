import Cargo

namespace Cup.Rows
open Large

def Cap (m : ℕ) (d : Vec) : Prop :=
  ∃ p, Source (2*(m+1)) d p ∧ ∀ A, St 3 m A → St 6 m (A+supply (2*(m+1)) p)

def checkCap (c : ShCert) (v : V4) :=
  c.K == 2 && decide (4 ≤ c.h) && decide (2 ≤ c.Lmax) &&
    match shaveRun c with
    | some al => eqPop al (stateAL c.h v)
    | none => false

lemma capAux {m v w l} (hl : 2 ≤ l) (he : l ≤ m) (hw : 4 ≤ w) (ew : w=m+(m+6))
    (a : St 2 l (statePop w v)) :
    Cap (m+4) (mul (2^(m-l)) (described w v)) := by
  rw [← packetPop hw] at a
  have hv := (asStock v hw).smul (2^(m-l))
  let p := 2^(m-l) • packets w v
  have g : St 2 m (supply w p) := by
    unfold p;rw [supply_mul];simpa [Nat.add_sub_of_le he] using a.lift hl (m-l)
  obtain ⟨z,rz,tz,pz⟩ := g
  have eq : w+4 = 2*(m+4+1) := by omega
  refine ⟨p,eq ▸ hv.up,?_⟩
  rintro A ⟨b,rb,tb,pb⟩
  have rs : b = init m + cut (m+4) b := by simpa using cut_split (by omega) tb
  have ap : Apart (init m) (cut (m+4) b) := by
    intro q hq;simp [init] at hq;simp [cut,show q.length+3 < m+4 by omega]
  have bd : Bounded m z := by intro q hq;exact rz.zero_stays _ (by simp [init,not_le.mpr hq])
  refine ⟨z+cut (m+4) b,?_,?_,?_⟩
  · rw [rs] at rb
    exact rb.trans' ((rz.frame ap).mono (by omega))
  · intro q hq
    simp [cut,show q.length+3 < m+4 by omega,tz q (by omega)]
  · rw [overlay bd 2,pb,pz,raise_supply (fun x hx => (hv.2 x hx).2),eq]

lemma capCert (c : ShCert) (v : V4) (m : ℕ)
    (h : checkCap c v && decide (c.Lmax ≤ m) && c.h == m+(m+6)) :
    Cap (m+4) (mul (2^(m-c.Lmax)) (described c.h v)) := by
  simp only [checkCap,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hk,hw⟩,hl⟩,ha⟩,he⟩,ew⟩ := h
  apply capAux hl he hw ew
  split at ha
  · rename_i al hal
    have st := shaveRun_sound hal
    rw [hk,eqPop_sound ha] at st
    exact st
  · contradiction

theorem sRow {w m s z i j d e a} (cap : Cap m a)
    (f : Donors (2*(m+1)) s i d) (g : Donors (2*(m+1)-1) s j e)
    (r : Record) (h : valid w m s z i j d e a r && decide (6 ≤ m)) :
    Band w 6 (m+1) := by
  obtain ⟨p,hp,ho⟩ := cap
  simp only [Bool.and_eq_true] at h
  obtain ⟨ha,hm⟩ := h
  have hs := geometry ha
  have base := valid_sound f g hp ha
  obtain ⟨A,B,S,T,hA,hB,hc,hS,hT⟩ := combine hs.1 hs.2 base base
  have height := of_decide_eq_true hm
  exact ⟨by omega,_,St.level height (ho A hA) (ho B hB) hc,fun t ht => ((hS.add hT) t ht).1⟩

end Cup.Rows
