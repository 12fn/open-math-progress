import Arithmetic

namespace OMA.S_oeis_a197988
set_option maxHeartbeats 2000000

def reflectionPairs (n h : ℕ) : Finset ℕ :=
  (Finset.range (n+h+1)).filter fun y =>
    2*y+1≤n+h ∧ y+(n-h)≤n+h ∧ n+h+1≤2*y+2*(n-h)

lemma reflectionPairs_early {n h : ℕ} (hh : h<n) (he : 3*h<n) :
    (reflectionPairs n h).card=2*h+1 := by
  have hs : reflectionPairs n h=Finset.range (2*h+1) := by
    ext y
    simp only [reflectionPairs,Finset.mem_filter,Finset.mem_range]
    omega
  rw [hs,Finset.card_range]

lemma reflectionPairs_late {n h : ℕ} (hh : h<n) (he : n≤3*h) :
    (reflectionPairs n h).card=n-h-(if (n+h)%2=0 then 1 else 0) := by
  have hs : reflectionPairs n h=Finset.Icc ((3*h-n+2)/2) ((n+h-1)/2) := by
    ext y
    simp only [reflectionPairs,Finset.mem_filter,Finset.mem_range,Finset.mem_Icc]
    omega
  rw [hs,Nat.card_Icc]
  split_ifs <;> omega

def firstReflectionCount (n h : ℕ) : ℕ := (reflectionPairs n h).card+
  if (n+h)%2=0 then
    2*min ((n+h)/2) (n-h-1)+(if n-h≤(n+h)/2 then 1 else 0)
  else 0

lemma firstReflectionCount_early {n h : ℕ} (hh : h<n) (he : 3*h<n) :
    firstReflectionCount n h=2*h+1+(if (n+h)%2=0 then n+h else 0) := by
  unfold firstReflectionCount
  rw [reflectionPairs_early hh he]
  split_ifs with hp hbound <;> (try simp_all only [min_def]) <;> (try split_ifs) <;> omega

lemma firstReflectionCount_late {n h : ℕ} (hh : h<n) (he : n≤3*h) :
    firstReflectionCount n h=n-h+(if (n+h)%2=0 then 2*(n-h-1) else 0) := by
  unfold firstReflectionCount
  rw [reflectionPairs_late hh he]
  split_ifs with hp hbound <;> (try simp_all only [min_def]) <;> (try split_ifs) <;> omega

def allReflectionStrips (n : ℕ) : ℕ := ∑ h ∈ Finset.range n, firstReflectionCount n h

lemma sum_odds_range (k : ℕ) : (∑ h ∈ Finset.range k, (2*h+1))=k^2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ,ih]; ring

lemma even_prefix_sum (m : ℕ) :
    (∑ i ∈ Finset.range m, if i%2=0 then i else 0)=((m-1)/2)*((m-1)/2+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih]
    by_cases hm : m=0
    · subst m; simp
    · split_ifs with hp
      · have he : m=2*(m/2) := by omega
        have ho : (m-1)/2=m/2-1 := by omega
        have hb : 1 ≤ m/2 := by omega
        simp only [Nat.add_sub_cancel]
        rw [ho]
        nlinarith [Nat.sub_add_cancel hb]
      · have ho : (m-1)/2=m/2 := by omega
        simp only [Nat.add_sub_cancel,ho,Nat.add_zero]

lemma descending_sum (m : ℕ) : 2*(∑ h ∈ Finset.range m, (m-h))=m*(m+1) := by
  have he : (∑ h ∈ Finset.range m, (m-h))=(∑ h ∈ Finset.range m, (h+1)) := by
    rw [← Finset.sum_range_reflect (fun h => h+1)]
    apply Finset.sum_congr rfl
    intro h hh
    have ht := Finset.mem_range.mp hh
    omega
  rw [he]
  clear he
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ]; nlinarith

lemma even_descending_sum (m : ℕ) :
    (∑ h ∈ Finset.range m, if (m-h)%2=0 then 2*(m-h-1) else 0)=2*(m/2)^2 := by
  have he : (∑ h ∈ Finset.range m, if (m-h)%2=0 then 2*(m-h-1) else 0)=
      (∑ h ∈ Finset.range m, if (h+1)%2=0 then 2*h else 0) := by
    rw [← Finset.sum_range_reflect (fun h => if (h+1)%2=0 then 2*h else 0)]
    apply Finset.sum_congr rfl
    intro h hh
    have ht := Finset.mem_range.mp hh
    have h1 : m-1-h+1=m-h := by omega
    have h2 : m-1-h=m-h-1 := by omega
    rw [h1,h2]
  rw [he]
  clear he
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih]
    split_ifs with hp
    · have he : (m+1)/2=m/2+1 := by omega
      have hm : m=2*(m/2)+1 := by omega
      rw [he]
      nlinarith [hm]
    · have he : (m+1)/2=m/2 := by omega
      simp [he]

lemma allReflectionStrips_sum {n : ℕ} (hn : 0<n) :
    let k := (n+2)/3
    let L := n-k
    let A := (n+k-1)/2
    let B := (n-1)/2
    2*allReflectionStrips n+2*B*(B+1)=
      2*k^2+2*A*(A+1)+L*(L+1)+4*(L/2)^2 := by
  dsimp only
  let k := (n+2)/3
  let L := n-k
  have hk : k≤n := by dsimp [k]; omega
  have hn3 : n≤3*k := by dsimp [k]; omega
  have hsplit := Finset.sum_range_add (f:=firstReflectionCount n) k L
  rw [show k+L=n by dsimp [L]; omega] at hsplit
  have hearly : (∑ h ∈ Finset.range k, firstReflectionCount n h)=
      k^2+(∑ h ∈ Finset.range k, if (n+h)%2=0 then n+h else 0) := by
    have he (h) (hh : h ∈ Finset.range k) : firstReflectionCount n h=
        (2*h+1)+(if (n+h)%2=0 then n+h else 0) := by
      have hlt := Finset.mem_range.mp hh
      apply firstReflectionCount_early (by omega)
      dsimp [k] at hlt
      omega
    rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,sum_odds_range]
  have hlate : (∑ h ∈ Finset.range L, firstReflectionCount n (k+h))=
      (∑ h ∈ Finset.range L, (L-h))+2*(L/2)^2 := by
    have he (h) (hh : h ∈ Finset.range L) : firstReflectionCount n (k+h)=
        (L-h)+(if (L-h)%2=0 then 2*(L-h-1) else 0) := by
      have hlt := Finset.mem_range.mp hh
      have hkh : k+h<n := by dsimp [L] at hlt; omega
      rw [firstReflectionCount_late hkh (by omega)]
      have ht : n-(k+h)=L-h := by dsimp [L]; omega
      have hp : (n+(k+h))%2=(L-h)%2 := by dsimp [L]; omega
      rw [ht,hp]
    rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,even_descending_sum]
  have hprefix := Finset.sum_range_add (f:=fun i => if i%2=0 then i else 0) n k
  rw [even_prefix_sum,even_prefix_sum] at hprefix
  rw [hearly,hlate] at hsplit
  have hdesc := descending_sum L
  change allReflectionStrips n=_ at hsplit
  dsimp [L,k] at hsplit hprefix hdesc ⊢
  nlinarith

lemma allReflectionStrips_closed (n : ℕ) :
    2*allReflectionStrips n+2*(n/3)=n*(n+1)+2*(n/2)^2 := by
  by_cases hn : n=0
  · subst n; simp [allReflectionStrips]
  have hs := allReflectionStrips_sum (show 0<n by omega)
  dsimp only at hs
  let q := n/6
  have hcases : n=6*q ∨ n=6*q+1 ∨ n=6*q+2 ∨ n=6*q+3 ∨ n=6*q+4 ∨ n=6*q+5 := by
    dsimp [q]
    omega
  rcases hcases with hn0|hn1|hn2|hn3|hn4|hn5
  · have hk : (n+2)/3=2*q+0 := by omega
    have hl : n-(n+2)/3=4*q+0 := by omega
    have ha : (n+(n+2)/3-1)/2+1=4*q+0 := by omega
    have hb : (n-1)/2+1=3*q+0 := by omega
    have hc : (n-(n+2)/3)/2=2*q+0 := by omega
    have hd : n/2=3*q+0 := by omega
    have he : n/3=2*q+0 := by omega
    nlinarith
  · have hk : (n+2)/3=2*q+1 := by omega
    have hl : n-(n+2)/3=4*q+0 := by omega
    have ha : (n+(n+2)/3-1)/2+1=4*q+1 := by omega
    have hb : (n-1)/2+1=3*q+1 := by omega
    have hc : (n-(n+2)/3)/2=2*q+0 := by omega
    have hd : n/2=3*q+0 := by omega
    have he : n/3=2*q+0 := by omega
    nlinarith
  · have hk : (n+2)/3=2*q+1 := by omega
    have hl : n-(n+2)/3=4*q+1 := by omega
    have ha : (n+(n+2)/3-1)/2+1=4*q+2 := by omega
    have hb : (n-1)/2+1=3*q+1 := by omega
    have hc : (n-(n+2)/3)/2=2*q+0 := by omega
    have hd : n/2=3*q+1 := by omega
    have he : n/3=2*q+0 := by omega
    nlinarith
  · have hk : (n+2)/3=2*q+1 := by omega
    have hl : n-(n+2)/3=4*q+2 := by omega
    have ha : (n+(n+2)/3-1)/2+1=4*q+2 := by omega
    have hb : (n-1)/2+1=3*q+2 := by omega
    have hc : (n-(n+2)/3)/2=2*q+1 := by omega
    have hd : n/2=3*q+1 := by omega
    have he : n/3=2*q+1 := by omega
    nlinarith
  · have hk : (n+2)/3=2*q+2 := by omega
    have hl : n-(n+2)/3=4*q+2 := by omega
    have ha : (n+(n+2)/3-1)/2+1=4*q+3 := by omega
    have hb : (n-1)/2+1=3*q+2 := by omega
    have hc : (n-(n+2)/3)/2=2*q+1 := by omega
    have hd : n/2=3*q+2 := by omega
    have he : n/3=2*q+1 := by omega
    nlinarith
  · have hk : (n+2)/3=2*q+2 := by omega
    have hl : n-(n+2)/3=4*q+3 := by omega
    have ha : (n+(n+2)/3-1)/2+1=4*q+4 := by omega
    have hb : (n-1)/2+1=3*q+3 := by omega
    have hc : (n-(n+2)/3)/2=2*q+1 := by omega
    have hd : n/2=3*q+2 := by omega
    have he : n/3=2*q+1 := by omega
    nlinarith

lemma allReflectionStrips_step (n : ℕ) :
    allReflectionStrips (n+1)=allReflectionStrips n+reflectionCount (n+1) := by
  have ha := allReflectionStrips_closed n
  have hb := allReflectionStrips_closed (n+1)
  have h3 : (n+1)/3=n/3+(if (n+1)%3=0 then 1 else 0) := by split_ifs <;> omega
  have hr : reflectionCount (n+1)+(if (n+1)%3=0 then 1 else 0)=
      n+1+(if (n+1)%2=0 then n else 0) := by
    clear ha hb h3
    by_cases h3 : (n+1)%3=0 <;> by_cases h2 : (n+1)%2=0 <;>
      simp [reflectionCount,h3,h2] <;> omega
  by_cases he : (n+1)%2=0
  · have h2 : (n+1)/2=n/2+1 := by omega
    have hn : n=2*(n/2)+1 := by omega
    rw [if_pos he] at hr
    rw [h2] at hb
    nlinarith only [ha,hb,h3,hr,hn]
  · have h2 : (n+1)/2=n/2 := by omega
    rw [if_neg he] at hr
    rw [h2] at hb
    nlinarith only [ha,hb,h3,hr]

lemma reflectionCount_from_strip_rules {n : ℕ} (hn : 0<n) :
    allReflectionStrips n-allReflectionStrips (n-1)=reflectionCount n := by
  have hs := allReflectionStrips_step (n-1)
  rw [Nat.sub_add_cancel hn] at hs
  omega

end OMA.S_oeis_a197988
