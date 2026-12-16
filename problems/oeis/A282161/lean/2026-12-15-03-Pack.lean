import Criterion
namespace A282161.Pack
open OMA.S_oeis_a282161

def witness (m p t q y z w : ℕ) : Bool :=
  decide (0<t ∧ t<p ∧ 0<w ∧ (12*((t*t:ℕ):ℤ))^2+(5*(y:ℤ)-10*z)^2=(q:ℤ)*q ∧
    (t*t)^2+y^2+z^2+w^2=p^4*m)

def ok (m p r : ℕ) : Bool :=
  if r<65536 then decide (1<r ∧ r<p ∧ r ∣ p)
  else if r<2^127 then decide (p ∣ (r >>> 16)^2+5)
  else witness m p (r%256) ((r >>> 8)%2^22) ((r >>> 30)%2^28) ((r >>> 58)%2^28) ((r >>> 86)%2^28)

def batch (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | i+1, r => ok m (i+11) ((r >>> (128*i))%2^128) && batch m i r

lemma sound {m p r : ℕ} (hm : m ∈ seeds) (hp : Inert p) (hh : Hard (p^4*m))
    (h : ok m p r=true) : 1 < a (p^4*m) := by
  unfold ok at h
  split at h
  · obtain ⟨ha,hb,hd⟩ := of_decide_eq_true h
    rcases (Nat.dvd_prime hp.1).mp hd with h|h <;> omega
  split at h
  · have he := of_decide_eq_true h
    exact (no_inert_root (m:=p) ⟨↑(r >>> 16),by exact_mod_cast he⟩ hp (dvd_refl _)).elim
  suffices aux : ∀ t q y z w, witness m p t q y z w=true → 1 < a (p^4*m) from
    aux _ _ _ _ _ h
  intro t q y z w h
  unfold witness at h
  obtain ⟨ht,hl,hw,hq,he⟩ := of_decide_eq_true h
  have hv : (t*t,y,z,w) ∈ reps (p^4*m) := ⟨hw,⟨t,rfl⟩,⟨q,hq⟩,he⟩
  obtain ⟨c,hc,hd⟩ := Sum.seed_code hm hp.1.pos hh
  rw [count_codes hh]
  apply (Set.one_lt_ncard (finite_codes hh)).mpr
  refine ⟨encode _,encode_mem hh hv,c,hc,?_⟩
  intro e
  rw [← e] at hd
  simp only [encode,Nat.sqrt_eq] at hd
  exact hl.not_ge (Nat.le_of_dvd ht hd)

lemma batch_ok {m r p N : ℕ} (hb : batch m N r=true)
    (hp : 11 ≤ p) (hu : p < N+11) : ∃ c, ok m p c=true := by
  induction N with
  | zero => omega
  | succ i ih =>
    rw [batch,Bool.and_eq_true] at hb
    by_cases h : p=i+11
    · subst p; exact ⟨_,hb.1⟩
    exact ih hb.2 (by omega)
end A282161.Pack
