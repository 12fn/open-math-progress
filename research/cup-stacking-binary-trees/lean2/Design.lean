import Extra
namespace Cup
namespace Large

/-- H is the nominal mass of a half and U its incoming upper supply.
Q is 15 times the number of blocks in a donor group. -/
def number (H w : ℕ) := (2*H+w)/(2*w-1)
def reserved (H w G : ℕ) := 3 * number H w / (4*G) + 1

lemma rounding {H w Q U T : ℕ} (hw : 2500 ≤ w)
    (hh : 30*w*w ≤ H) (hq : 30*w*Q ≤ H)
    (ha : H ≤ T+U+w) (hb : T+U ≤ H+w) :
    let k := number H w
    20*w ≤ k ∧ 10*Q ≤ k ∧
    ∃ n m, n+m=k ∧ 2*k ≤ 5*n ∧ 2*k ≤ 5*m ∧ n*w+m*(w-1)=T+U := by
  intro k
  have v : 0 < 2*w-1 := by omega
  have lo : (2*w-1)*k ≤ 2*H+w := Nat.mul_div_le _ _
  have hi : 2*H+w < (2*w-1)*(k+1) := by
    have := Nat.mod_lt (2*H+w) v
    have e : (2*w-1)*k + (2*H+w)%(2*w-1) = 2*H+w := Nat.div_add_mod _ _
    rw [mul_add,mul_one]; omega
  have lb : 2*k*w ≤ 2*H+w+k := by
    rw [Nat.sub_mul,one_mul] at lo
    rw [show 2*k*w=2*w*k by ring]; omega
  have ub : 2*H+k ≤ 2*k*w+w := by
    rw [Nat.sub_mul,one_mul, mul_add,mul_one] at hi
    rw [show 2*k*w=2*w*k by ring]; omega
  have kw : 20*w ≤ k := by
    by_contra! hn
    nlinarith only [hh,ub,Nat.mul_le_mul_right w (show k+1 ≤ 20*w by omega),hw]
  have kq : 10*Q ≤ k := by
    by_contra! hn
    nlinarith only [hq,ub,Nat.mul_le_mul_right w (show k+1 ≤ 10*Q by omega),hw]
  rw [mul_assoc] at ub lb
  let m := k*w-(T+U)
  let n := k-m
  have em : m+(T+U)=k*w := by unfold m; omega
  have en : n+m=k := by unfold n; omega
  refine ⟨kw,kq,n,m,en,by omega,by omega,?_⟩
  rw [Nat.mul_sub,mul_one]
  have e := congrArg (· * w) en
  rw [add_mul] at e
  have f := Nat.mul_le_mul_left m (show 1 ≤ w by omega)
  rw [mul_one] at f
  omega

lemma reserve_bounds {H w G k : ℕ} (ek : k = number H w)
    (hk : 10*(15*G) ≤ k) (hg : 0 < G) :
    let q := reserved H w G * G
    3*k ≤ 4*q ∧ 5*q ≤ 4*k := by
  have e := Nat.div_add_mod (3*k) (4*G)
  have f := Nat.mod_lt (3*k) (show 4*G>0 by omega)
  intro q
  have b : 4*q = (4*G) * (3*k/(4*G)) + 4*G := by
    unfold q reserved; rw [← ek]; ring
  omega

/-- A specification of the initial loads and of the two equal-weight donor pools. -/
def Layout (w H s N U bonus : ℕ) (r t : Multiset ℕ) (i j : ℕ) : Prop :=
  let G := 2^(s-3)
  let Q := 15*G
  let k := number H w
  let z := reserved H w G
  Groups s z (loads 0 r + loads 1 t + obj bonus 0) ∧ z+i+j=N ∧
  r.card+t.card=k ∧ 2*k ≤ 5*r.card ∧ 2*k ≤ 5*t.card ∧
  (∀ x ∈ r, x ≤ 15) ∧ (∀ x ∈ t, x ≤ 15) ∧
  i*Q + U + (r.sum+bonus) = r.card*w ∧ j*Q + t.sum = t.card*(w-1) ∧
  2*(r.card*w) ≤ 3*(i*Q) ∧ 2*(t.card*w) ≤ 3*(j*Q)

set_option maxHeartbeats 2000000 in
theorem layout {w H s N U bonus : ℕ} (allow : Allowed bonus) (hs : 3 ≤ s) (hw : 2500 ≤ w)
    (hh : 30*w*w ≤ H) (hg : 30*w*(15*2^(s-3)) ≤ H)
    (ha : H ≤ N*(15*2^(s-3))+U+w) (hb : N*(15*2^(s-3))+U ≤ H+w) (hu : 10*U ≤ H) :
    ∃ r t i j, Layout w H s N U bonus r t i j := by
  let G := 2^(s-3)
  let Q := 15*G
  let k := number H w
  let z := reserved H w G
  let q := z*G
  have hG : 0 < G := by unfold G; positivity
  have hQ : 0 < Q := by unfold Q; omega
  change H ≤ N*Q+U+w at ha
  change N*Q+U ≤ H+w at hb
  obtain ⟨kw,kq,n,m,en,hn,hm,total⟩ := rounding hw hh hg ha hb
  change 20*w ≤ k at kw
  change 10*Q ≤ k at kq
  change n+m=k at en
  change 2*k ≤ 5*n at hn
  change 2*k ≤ 5*m at hm
  have hres : 3*k ≤ 4*q ∧ 5*q ≤ 4*k := reserve_bounds rfl kq hG
  let d := k-q
  have ed : d+q=k := by unfold d; omega
  let a := n-d
  let b := m-d
  have ea : a+d=n := by unfold a; omega
  have eb : b+d=m := by unfold b; omega
  have tw : m*(w-1)+m=m*w := by
    simpa [mul_add] using congrArg (m * ·) (show (w-1)+1 = w by omega)
  have mw : 1000*k ≤ m*w := by
    have h := Nat.mul_le_mul_left m hw
    rw [mul_comm m 2500] at h; omega
  have nw : 1000*k ≤ n*w := by
    have h := Nat.mul_le_mul_left n hw
    rw [mul_comm n 2500] at h; omega
  have big : 3*(U+15*k) ≤ n*w := by
    have e := Nat.mul_le_mul_right w hn
    rw [mul_assoc,mul_assoc 5] at e
    have eq : k*w = n*w+m*w := by rw [← en,add_mul]
    omega
  let D := m*(w-1)-(b*15+d*8)
  let x := D%Q
  let y := d-x
  let j := D/Q
  have hx : x < Q := Nat.mod_lt _ hQ
  have ey : x+y=d := by unfold y; omega
  have Dsum : Q*j+x=D := Nat.div_add_mod _ _
  have ej : j*Q+b*15+x*9+y*8 = m*(w-1) := by
    rw [mul_comm j]; unfold D at Dsum; omega
  have eq : z*Q=15*q := by unfold q Q; ring
  have ez : (z+j)*Q ≤ N*Q := by rw [add_mul];omega
  have ez' : z+j ≤ N := Nat.le_of_mul_le_mul_right ez hQ
  let i := N-(z+j)
  have ei : z+i+j=N := by unfold i; omega
  have comb := congrArg (· * Q) ei
  simp only [add_mul] at comb
  have ei' : i*Q+U+(a*15+x*6+y*7) = n*w := by omega
  have count : a+b+x+y=z*G := by change a+b+x+y=q; omega
  obtain ⟨r,mix,r0,r1,r2⟩ := reservedBlock (a := a) allow (by omega) b x y
  rw [count] at mix
  obtain ⟨t0,t1,t2⟩ := recv1_stats b x y
  refine ⟨_,_,i,j,Groups.batch hs mix,ei,?_,?_,?_,r2,t2,?_,?_,?_,?_⟩
  all_goals simp only [r0,r1,t0,t1,add_assoc a x y,add_assoc b x y,ey,ea,eb]
  · exact en
  · exact hn
  · exact hm
  · exact ei'
  · change j*Q + _ = _; omega
  · change 2*(n*w) ≤ 3*(i*Q); omega
  · change 2*(m*w) ≤ 3*(j*Q); omega

end Large
end Cup
