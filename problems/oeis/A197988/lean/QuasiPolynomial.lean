import Arithmetic

namespace OMA.S_oeis_a197988

def residueCount (r k : ℕ) : ℕ := match r with
  | 0 => if k=0 then 0 else 24*k^3+8*k-1
  | 1 => 24*k^3+12*k^2+7*k+1
  | 2 => 24*k^3+24*k^2+16*k+3
  | 3 => 24*k^3+36*k^2+23*k+5
  | 4 => 24*k^3+48*k^2+40*k+12
  | _ => 24*k^3+60*k^2+55*k+18

lemma residue_count_identity (r k : ℕ) (hr : r<6) :
    6*residueCount r k = markedCount (6*k+r)+3*reflectionCount (6*k+r)+2*(6*k+r) := by
  interval_cases r
  all_goals by_cases hk : k=0
  all_goals try (subst k; norm_num [residueCount,markedCount,reflectionCount]; done)
  all_goals
    have hn : 6*k>0 := by omega
    simp [residueCount,markedCount,reflectionCount,hk,show 6*k≠0 by omega,
      Nat.add_mod,Nat.mul_mod,show (6*k)%2=0 by omega,show (6*k)%3=0 by omega]
    ring_nf
    omega

lemma integer_counts_iff_residue_counts :
    (∀ n : ℕ, 0<n → 6*Nat.card (Classes (boundary n)) =
      markedCount n+3*reflectionCount n+2*n) ↔
    (∀ r k : ℕ, r<6 → 0<6*k+r →
      Nat.card (Classes (boundary (6*k+r))) = residueCount r k) := by
  constructor
  · intro h r k hr hn
    have hh := h (6*k+r) hn
    have he := residue_count_identity r k hr
    omega
  · intro h n hn
    have he : n=6*(n/6)+n%6 := by omega
    have hh := h (n%6) (n/6) (by omega) (by omega)
    have hid := residue_count_identity (n%6) (n/6) (by omega)
    rw [← he] at hh hid
    omega

end OMA.S_oeis_a197988
