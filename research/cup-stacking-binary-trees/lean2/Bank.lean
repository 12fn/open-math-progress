import Packed
namespace Cup.Fast

def scan (P : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → CT → Bool
  | _, _, _, .nil => false
  | 0, i, d, .node n _ _ => P i d n
  | k+1, i, d, .node n l r =>
    P i d n && scan P k (2*i) (d+1) l && scan P k (2*i+1) (d+1) r

theorem scan_ok {P H i d a} (h : scan P H i d a = true) (p q : V)
    (hi : idx q = i) (hd : q.length = d) (hp : p.length ≤ H) :
    P (idx (q++p)) (q++p).length (a.get p) = true := by
  induction H generalizing p q i d a with
  | zero =>
    obtain rfl : p = [] := List.length_eq_zero_iff.mp (by omega)
    cases a <;> simp [scan,hi,hd,CT.get] at h ⊢
    exact h
  | succ H ih =>
    cases a with
    | nil => contradiction
    | node n l r =>
      simp only [scan,Bool.and_eq_true] at h
      match p with
      | [] => simpa [hi,hd,CT.get] using h.1.1
      | false :: p =>
        simpa [CT.get] using ih h.1.2 p (q++[false]) (by simp [hi]) (by simp [hd]) (by simpa using hp)
      | true :: p =>
        simpa [CT.get] using ih h.2 p (q++[true]) (by simp [hi]) (by simp [hd]) (by simpa using hp)

def verify (H : ℕ) (a : CT) (test : ℕ → ℕ → Bool) (src dst : ℕ) (moves : List ℕ) : Bool :=
  dst != 0 && via (2^(H+1)) moves src == dst &&
    scan (fun i d n => digit src i == n && test d (digit dst i)) H 1 0 a

theorem verify_ok {H a test src dst moves} (h : verify H a test src dst moves = true) :
    ∃ b, Reach H a.get b ∧ ∀ p, p.length ≤ H → test p.length (b p) = true := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  obtain ⟨⟨hd,hv⟩,hs⟩ := h
  have hh (p : V) (hp : p.length ≤ H) :
      digit src (idx p) = a.get p ∧ test p.length (digit dst (idx p)) = true := by
    simpa only [List.nil_append,Bool.and_eq_true,beq_iff_eq] using scan_ok hs p [] rfl rfl hp
  obtain ⟨b,rb,fb⟩ := via_ok (c := a.get) (n := src) (H := H) (l := moves)
    (fun p hp => (hh p hp).1.symm) (by rwa [hv])
  rw [hv] at fb
  exact ⟨b,rb,fun p hp => by rw [fb p hp]; exact (hh p hp).2⟩

def fastZ (m l c src dst : ℕ) (moves : List ℕ) : Bool :=
  decide (l < c) && verify (m+l) (CT.host m l)
    (fun d n => n == 0 || n == c-l+d) src dst moves

theorem fastZ_sound (m l c src dst : ℕ) (moves : List ℕ)
    (h : fastZ m l c src dst moves = true) : Z m l c := by
  simp only [fastZ,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨b,rb,hb⟩ := verify_ok h.2
  rw [(CT.host_ok m l).2] at rb
  refine ⟨h.1,_,rb,?_⟩
  intro p hp
  have hl : p.length ≤ m+l := by
    by_contra hn
    apply hp
    apply rb.zero_stays
    rw [← (CT.host_ok m l).2]
    exact (CT.host_ok m l).1.get_eq_zero p (by omega)
  simpa [hp] using hb p hl

def fastBand (w K L src dst : ℕ) (moves : List ℕ) : Bool :=
  decide (K ≤ L) && verify L (CT.full L)
    (fun d n => if d+K < L then n == 1 else n == 0 || n+(L-d) == w) src dst moves

theorem fastBand_sound (w K L src dst : ℕ) (moves : List ℕ)
    (h : fastBand w K L src dst moves = true) : Band w K L := by
  simp only [fastBand,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨b,rb,hb⟩ := verify_ok h.2
  rw [CT.full_get] at rb
  refine ⟨h.1,_,⟨b,rb,?_,rfl⟩,?_⟩
  · intro p hp
    simpa [hp] using hb p (by omega)
  · rintro ⟨a,j⟩ ht
    obtain ⟨p,he,hj,ha,hn⟩ := pop_exists K L b a j ht
    simpa [show ¬p.length+K < L by omega,show L-p.length=j by omega,ha,hn] using hb p (by omega)

end Cup.Fast
