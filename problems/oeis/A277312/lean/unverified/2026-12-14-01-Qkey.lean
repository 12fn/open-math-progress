import Qlayers
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def keyNumber (p u D : ℕ) := D * (keySlope u D * p + u.totient*u)
def readKey (u D e : ℕ) := (e-u.totient)/keySlope u D
def joinKeys (p u D e : ℕ) :=
  u * (readKey u D e * readKey u D (keyNumber p u D / e))
def twoTests (p u D : ℕ) := (keyNumber p u D).divisors.image (joinKeys p u D)
def allTests (p u : ℕ) :=
  ((p-u)*carmichael u).divisors.biUnion fun w => twoTests p u (layers u * w)
noncomputable def trial (p u : ℕ) := insert (u * partner p u) (allTests p u)
noncomputable def candidates (p : ℕ) := (shortlist p).biUnion (trial p)

lemma decode_key {u D : ℕ} (hu : 0 < u) (hd : 2 ≤ D) (g : ℕ) :
    readKey u D (divKey u D g) = g := by
  rw [readKey,divKey,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (keySlope_pos hu hd)]

lemma in_twoTests {p u D g v : ℕ} (hu : 0 < u) (hd : 2 ≤ D) (hp : 0 < p)
    (h : divKey u D g * divKey u D v = keyNumber p u D) :
    u*(g*v) ∈ twoTests p u D := by
  have hc := keySlope_pos hu hd
  have he : 0 < divKey u D g := Nat.add_pos_right _ (Nat.totient_pos.mpr hu)
  have hn : 0 < keyNumber p u D := by unfold keyNumber; positivity
  refine mem_image.mpr ⟨divKey u D g,Nat.mem_divisors.mpr
    ⟨dvd_of_mul_right_eq _ h,hn.ne'⟩,?_⟩
  rw [joinKeys,← h,Nat.mul_div_cancel_left _ he,decode_key hu hd,decode_key hu hd]

lemma in_two_case {p k g v : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hk : k < p^2) (he : k - carmichael k = p)
    (hg : g.Prime) (hv : v.Prime) (hd : g*v ∣ k) (hb : k^2 ≤ (g*v)^5) :
    k ∈ candidates p := by
  obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hp hp2.ne' hk he
  have ht := two_lam_lt (by omega) ho hs hn
  have hk0 : 0 < k := by omega
  obtain ⟨u,hu⟩ := hd
  have hud : u ∣ k := by rw [hu]; exact dvd_mul_left ..
  have hu0 := Nat.pos_of_dvd_of_pos hud hk0
  have hup : u < p := by
    have h2 : 2 ≤ g*v := hg.two_le.trans (Nat.le_mul_of_pos_right _ hv.pos)
    have := Nat.mul_le_mul_right u h2
    omega
  have hD := layers_two (by omega) ho hs hn
  have hut := short_of_fifth (by omega : k ≤ 2*p) hud hk0 (other_fifth hk0 hu hb)
  have hv' : k = g*(u*v) := by rw [hu]; ring
  have hkey := split_product hg.one_lt.le hD (key_two hg hv hv' hs he hD)
  apply mem_biUnion.mpr
  refine ⟨u,hut,mem_insert_of_mem (mem_biUnion.mpr ?_)⟩
  rw [mul_comm] at hu
  subst k
  obtain ⟨w,hw,hl⟩ := layer_index hg hv hs ho hup he
  refine ⟨w,hw,?_⟩
  rw [← hl]
  exact in_twoTests hu0 hD hp.pos hkey

theorem candidates_complete {p k : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hk : k < p^2) (he : k - carmichael k = p) : k ∈ candidates p := by
  obtain ⟨hpk,_,hs,hn⟩ := witness_shape hp hp2.ne' hk he
  rcases two_or_middle (by omega) hs hn with ⟨g,v,hg,hv,h,hh⟩ | ⟨d,hd,hl,hu⟩
  · exact in_two_case hp hp2 hk he hg hv h hh
  · obtain ⟨u,h,hh⟩ := in_middle hp hp2 hk he hd hl hu
    exact mem_biUnion.mpr ⟨u,h,mem_insert.mpr (Or.inl hh.symm)⟩
#print axioms candidates_complete
end OMA.A277312
