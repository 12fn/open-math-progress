namespace A126326Powers
open A126326Squares (State scale scale_scale baseStep tail tailSeed)

def dStep (v : State ℤ) : State ℤ :=
  (-v.1+2*v.2.1+v.2.2,-2*v.1+3*v.2.1+4*v.2.2,-8*v.1+14*v.2.1+11*v.2.2)

def block5 (v : State ℤ) : State ℤ :=
  (-36337*v.1+60902*v.2.1+56065*v.2.2,-112130*v.1+187923*v.2.1+173032*v.2.2,
    -346064*v.1+579998*v.2.1+533987*v.2.2)

theorem base_three (v : State ℤ) : baseStep^[3] v = scale 2 (dStep v) := by
  rcases v with ⟨a,b,c⟩
  simp [Function.iterate_succ_apply,baseStep,scale,dStep]
  ring_nf
  simp

theorem d_scale (a : ℤ) (v : State ℤ) : dStep (scale a v) = scale a (dStep v) := by
  rcases v with ⟨x,y,z⟩
  simp only [dStep,scale,Prod.mk.injEq]
  ring_nf
  simp

theorem blocks (f g : State ℤ → State ℤ) (s : ℕ) (c : ℤ)
    (hbase : ∀ v, f^[s] v = scale c (g v))
    (hscale : ∀ a v, g (scale a v) = scale a (g v)) (k : ℕ) (v : State ℤ) :
    f^[s*k] v = scale (c^k) (g^[k] v) := by
  induction k with
  | zero => simp [scale]
  | succ k ih =>
    rw [show s*(k+1)=s+s*k by ring,Function.iterate_add_apply,ih,hbase,hscale,
      scale_scale,Function.iterate_succ_apply',pow_succ']

theorem d_five (v : State ℤ) : dStep^[5] v = block5 v := by
  rcases v with ⟨a,b,c⟩
  simp [Function.iterate_succ_apply,dStep,block5]
  ring_nf
  simp

def observe (b : State ℤ → State ℤ) (v : State ℤ) : State ℤ := (v.1,(b v).1,(b (b v)).1)

theorem first_blocks (b : State ℤ → State ℤ) (c : State ℤ) (s : ℕ) (a : ℤ)
    (hbase : ∀ v, baseStep^[s] v = scale a (b v))
    (hscale : ∀ a v, b (scale a v) = scale a (b v))
    (hobs : Function.Semiconj (observe b) b (step c)) (k : ℕ) (v : State ℤ) :
    (baseStep^[s*k] v).1 = a^k*value c (observe b v) k := by
  rw [blocks baseStep b s a hbase hscale]
  have h := congrArg (fun v : State ℤ => v.1) (hobs.iterate_right k v)
  change (b^[k] v).1 = value c (observe b v) k at h
  exact congrArg (fun x => a^k*x) h

theorem pow_comm (q k : ℕ) : ((2:ℤ)^q)^k = ((2:ℤ)^k)^q := by
  rw [← pow_mul,← pow_mul,Nat.mul_comm]
end A126326Powers
