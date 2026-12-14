import Cluster
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {N U V W A B q r k : ℕ}

lemma Companions.lower (h : Companions N W q r) (ha : A ≤ N) (hb : W ≤ B) :
    Companions A B q r := by
  obtain ⟨p,hp,hd0,hle⟩ := h.joined
  obtain ⟨i,hi,hbq⟩ := h.start
  obtain ⟨j,hj,hbr⟩ := h.start'
  obtain ⟨x,hx,hd,hd',hm,hu,hfr⟩ := h.hook
  exact ⟨ha.trans_lt h.qlarge,ha.trans_lt h.rlarge,h.prime,h.prime',h.odd,h.odd',h.ne,
    ⟨p,hp,hd0,hle.trans hb⟩,⟨i,hi,(Nat.mul_le_mul_left _ ha).trans_lt hbq⟩,
    ⟨j,hj,(Nat.mul_le_mul_left _ ha).trans_lt hbr⟩,x,hx,hd,hd',hm.trans hb,hu.trans hb,
    fun ⟨b,hp,hba,hbd⟩ => hfr ⟨b,hp,hba.trans ha,hbd⟩⟩

lemma Companions.small (h : Companions N W q r) : q ≤ W ∧ r ≤ W := by
  obtain ⟨p,hp,hd,hle⟩ := h.joined
  exact ⟨(Nat.le_of_dvd (by omega) (dvd_of_mul_right_dvd hd)).trans hle,
    (Nat.le_of_dvd (by omega) (dvd_of_mul_left_dvd hd)).trans hle⟩

def Cluster (A V B k : ℕ) : Prop :=
  (∃ q r, Companions V B q r ∧ ¬ Hit A q ∧ ¬ Hit A r) ∨
  ∃ r S, Hit A r ∧ k ≤ Finset.card S ∧ ∀ q ∈ S, Companions V B q r ∧ ¬ Hit A q

lemma crowd {α : Type} [Fintype α] (ha : 35 ≤ A) (hau : A ≤ U) (huv : U ≤ V)
    (hctrl : Control A U) (f g : α → ℕ) (hf : Function.Injective f)
    (hgood : ∀ x, Companions V B (f x) (g x))
    (hn : Nat.card (Records A U V) * k < Fintype.card α) : Cluster A V B k := by
  classical
  by_cases h : ∃ q r, Companions V B q r ∧ ¬ Hit A q ∧ ¬ Hit A r
  · exact Or.inl h
  have hh (x : α) (hx : ¬ Hit A (f x)) : Hit A (g x) :=
    of_not_not fun hn => h ⟨_,_,hgood x,hx,hn⟩
  have hchoose (x : α) : ∃ u : Records A U V,
      u.val = f x ∨ (u.val = g x ∧ ¬Hit A (f x)) := by
    by_cases hx : Hit A (f x)
    · exact ⟨⟨f x,launch_record ha hau huv hctrl (hau.trans huv)
        (hgood x).qlarge (hgood x).start hx⟩,Or.inl rfl⟩
    exact ⟨⟨g x,launch_record ha hau huv hctrl (hau.trans huv)
        (hgood x).rlarge (hgood x).start' (hh x hx)⟩,Or.inr ⟨rfl,hx⟩⟩
  choose u hu using hchoose
  let _ : Finite (Records A U V) := finite_records (hau.trans huv)
  let _ := Fintype.ofFinite (Records A U V)
  rw [Nat.card_eq_fintype_card] at hn
  obtain ⟨y,hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card u hn
  let S := Finset.univ.filter fun x => u x = y
  change k < S.card at hy
  have him : (S.image f).card = S.card := Finset.card_image_of_injOn hf.injOn
  have hcard : k ≤ ((S.image f).erase y.val).card := by
    by_cases hm : y.val ∈ S.image f
    · rw [Finset.card_erase_of_mem hm,him]; omega
    rw [Finset.erase_eq_of_notMem hm,him]
    exact hy.le
  have hhit : Hit A y.val := by
    obtain ⟨j,hj,_,_,_,c,hc,hc',he⟩ := y.property.2.2
    obtain ⟨p,hp,he'⟩ := a_prime_sub_32 (by omega : 1 ≤ j+1)
    exact ⟨c,hc,hc',p,hp,he.symm.trans he'⟩
  refine Or.inr ⟨y.val,_,hhit,hcard,?_⟩
  intro q hq
  obtain ⟨hne,him'⟩ := Finset.mem_erase.mp hq
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp him'
  have hx' : (u x).val = y.val := congrArg Subtype.val (Finset.mem_filter.mp hx).2
  rcases hu x with he|⟨he,hx''⟩
  · exact (hne (he.symm.trans hx')).elim
  rw [← hx',he]
  exact ⟨hgood x,hx''⟩

lemma sample_band (h : Scale N U V W) {α : Type} [Fintype α]
    (hα : Fintype.card α ≤ Nat.card (Records N U V) + 1) :
    ∃ f g : α → ℕ, Function.Injective f ∧ ∀ x, Companions N W (f x) (g x) := by
  classical
  let _ : Finite (Records N U V) := finite_records (h.nu.trans h.uv)
  let _ := Fintype.ofFinite (Records N U V)
  obtain ⟨f,g,hf,hfg⟩ := choice_centers h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := α) (β := Option (Records N U V))
    (by rw [Fintype.card_option]; rwa [Nat.card_eq_fintype_card] at hα)
  exact ⟨f ∘ e,g ∘ e,hf.comp e.injective,fun x => hfg (e x)⟩


lemma collect_bands {x : ℕ → ℕ} (ha : 35 ≤ A) (hau : A ≤ U) (huv : U ≤ V)
    (hctrl : Control A U) (hx : x 0 = V) (hm : Monotone x) (hk : 1 ≤ k)
    (hs : ∀ i : ℕ, ∃ u v, Scale (x i) u v (x (i+1)) ∧
      Nat.card (Records A U V) ≤ Nat.card (Records (x i) u v)) :
    Cluster A V (x k) k := by
  let m := Nat.card (Records A U V)
  have hb (i : Fin k) : ∃ f g : Fin (m+1) → ℕ, Function.Injective f ∧
      ∀ z, Companions (x i) (x (i.val+1)) (f z) (g z) := by
    obtain ⟨u,v,sc,hle⟩ := hs i
    exact sample_band sc (by rw [Fintype.card_fin]; exact Nat.add_le_add_right hle 1)
  choose f g hf hg using hb
  let F (p : Fin k × Fin (m+1)) := f p.1 p.2
  let G (p : Fin k × Fin (m+1)) := g p.1 p.2
  have hsep (p p' : Fin k × Fin (m+1)) (hlt : p.1 < p'.1) : F p < F p' :=
    ((hg p.1 p.2).small.1.trans (hm (show p.1.val+1 ≤ p'.1.val from hlt))).trans_lt
      (hg p'.1 p'.2).qlarge
  have hinj : Function.Injective F := by
    rintro ⟨i,z⟩ ⟨i',z'⟩ he
    rcases lt_trichotomy i i' with hl | rfl | hg'
    · exact ((hsep (i,z) (i',z') hl).ne he).elim
    · exact Prod.ext rfl (hf _ he)
    exact ((hsep (i',z') (i,z) hg').ne he.symm).elim
  apply crowd ha hau huv hctrl F G hinj
  · intro p
    exact (hg p.1 p.2).lower (hx ▸ hm (Nat.zero_le _)) (hm p.1.isLt)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  change m*k < k*(m+1)
  rw [mul_comm m]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hk


theorem frequent_clusters (hk : 1 ≤ k) :
    ∃ e : ℕ, 0 < e ∧ (¬Perm → ∀ D : ℕ, ∃ A ≥ D, ∃ V ≥ A, Cluster A V (A^e) k) := by
  classical
  obtain ⟨l,hl,hpow⟩ := polynomial_escape
  refine ⟨l^(2+3*k),pow_pos hl _,?_⟩
  intro h D
  obtain ⟨C,hC⟩ := hpow h
  let S (n : ℕ) := Nat.card (Records n (n^l) ((n^l)^l))
  let P (m : ℕ) := ∃ n ≥ max C (max D 35), S n = m
  have hex : ∃ m, P m := ⟨_,_,le_rfl,rfl⟩
  obtain ⟨a,ha,he⟩ := Nat.find_spec hex
  have hmin (n : ℕ) (hn : a ≤ n) : S a ≤ S n := by
    rw [he]
    exact Nat.find_min' hex ⟨n,ha.trans hn,rfl⟩
  let x (i : ℕ) := a^(l^(2+3*i))
  have hx : x 0 = (a^l)^l := by simp [x,pow_two,pow_mul]
  have hm : Monotone x := by
    intro i j hij
    exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right hl (by omega))
  obtain ⟨hau,hctrl⟩ := hC a (by omega)
  have huv := (hC (a^l) (by omega)).1
  refine ⟨a,by omega,(a^l)^l,hau.trans huv,?_⟩
  apply collect_bands (x := x) (by omega) hau huv hctrl hx hm hk
  intro i
  have han := (hau.trans huv).trans (hx ▸ hm (Nat.zero_le i) : (a^l)^l ≤ x i)
  have hs : x (i+1) = ((x i ^ l)^l)^l := by
    unfold x
    rw [show 2+3*(i+1) = 2+3*i+1+1+1 by omega,pow_succ l,pow_succ l,pow_succ l,
      pow_mul,pow_mul,pow_mul]
  rw [hs]
  obtain ⟨hnu,hc1⟩ := hC (x i) (by omega)
  obtain ⟨huv',hc2⟩ := hC (x i^l) (by omega)
  obtain ⟨hvw,hc3⟩ := hC ((x i^l)^l) (by omega)
  exact ⟨_,_,⟨by omega,hnu,huv',hvw,hc1,hc2,hc3⟩,hmin _ han⟩

#print axioms frequent_clusters

