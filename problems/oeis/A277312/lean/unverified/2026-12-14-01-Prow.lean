import Onormal
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def layers (k : ℕ) := k.totient / carmichael k
def keySlope (u D : ℕ) := D*u - u.totient
def divKey (u D g : ℕ) := keySlope u D * g + u.totient

lemma layer_identity (k : ℕ) : layers k * carmichael k = k.totient :=
  Nat.div_mul_cancel (carmichael_dvd_totient k)

lemma layers_two {k : ℕ} (hk : 2 < k) (ho : Odd k) (hs : Squarefree k) (hn : ¬ k.Prime) :
    2 ≤ layers k := by
  apply Nat.le_of_mul_le_mul_right _ (lam_pos (by omega : 0 < k))
  rw [layer_identity]
  obtain ⟨m,q,hm,hq,hq2,rfl⟩ := factor_composite hk ho hn
  have hc := Nat.coprime_of_squarefree_mul hs
  obtain ⟨h,_,hb,he⟩ := cofactor hm hq hq2 hc
  have hl := Nat.le_of_dvd (Nat.totient_pos.mpr (show 0 < m by omega))
    (carmichael_dvd_totient m)
  rw [he,← mul_assoc,Nat.totient_mul hc,Nat.totient_prime hq]
  exact Nat.mul_le_mul_right _ (hb.trans hl)

lemma keySlope_add {u D : ℕ} (hd : 2 ≤ D) : keySlope u D + u.totient = D*u := by
  apply Nat.sub_add_cancel
  exact (Nat.totient_le u).trans (Nat.le_mul_of_pos_left _ (by omega))

lemma keySlope_pos {u D : ℕ} (hu : 0 < u) (hd : 2 ≤ D) : 0 < keySlope u D := by
  unfold keySlope
  have := Nat.mul_le_mul_right u hd
  have := Nat.totient_le u
  omega

lemma key_eq {p k g m : ℕ} (hg : g.Prime) (hk : k = g*m) (hs : Squarefree k)
    (he : k - carmichael k = p) :
    layers k * p + (g-1)*m.totient = layers k * k := by
  have hk0 := Nat.pos_of_ne_zero hs.ne_zero
  have hle := lam_le_self hk0
  have ht : k.totient = (g-1)*m.totient := by
    subst k
    rw [Nat.totient_mul (Nat.coprime_of_squarefree_mul hs),Nat.totient_prime hg]
  rw [← ht,← layer_identity,← mul_add,← he,Nat.sub_add_cancel hle]

lemma key_two {p l g u v : ℕ} (hg : g.Prime) (hv : v.Prime)
    (hl : l = g*(u*v)) (hs : Squarefree l) (he : l - carmichael l = p)
    (hd : 2 ≤ layers l) :
    divKey u (layers l) g * v + u.totient * (g-1) = layers l * p := by
  have hh := key_eq hg hl hs he
  have hs' : Squarefree (u*v) := hs.squarefree_of_dvd (hl ▸ dvd_mul_left .. : u*v ∣ l)
  rw [Nat.totient_mul (Nat.coprime_of_squarefree_mul hs'),Nat.totient_prime hv] at hh
  have hc := keySlope_add (u:=u) hd
  unfold divKey
  have h1 := Nat.sub_add_cancel hg.one_lt.le
  have h2 := Nat.sub_add_cancel hv.one_lt.le
  have hh' : layers l * p + (g-1)*(u.totient*(v-1)) = layers l * (g*(u*v)) :=
    hh.trans (congrArg (layers l * ·) hl)
  nlinarith only [hh',congrArg (fun x => x*g*v) hc,
    congrArg (fun x => (g-1)*u.totient*x) h2,
    congrArg (fun x => x*u.totient*v) h1]
#print axioms key_two
end OMA.A277312
