import NNI

namespace NNI.Witness66
open Tree

def t0 : Tree := (fork (fork (fork (fork (fork (fork (tip 1) (tip 2)) (tip 3)) (tip 4)) (tip 5)) (tip 6)) (fork (fork (fork (fork (fork (tip 7) (tip 8)) (tip 9)) (tip 10)) (tip 11)) (tip 12)))
def t1 : Tree := (fork (fork (fork (fork (fork (tip 7) (tip 8)) (fork (tip 9) (tip 10))) (tip 11)) (tip 12)) (fork (fork (fork (fork (fork (tip 1) (tip 2)) (tip 3)) (tip 4)) (tip 5)) (tip 6)))
def t2 : Tree := (fork (fork (fork (fork (tip 7) (fork (tip 8) (fork (tip 9) (tip 10)))) (tip 11)) (tip 12)) (fork (fork (fork (fork (fork (tip 1) (tip 2)) (tip 3)) (tip 4)) (tip 5)) (tip 6)))
def t3 : Tree := (fork (fork (fork (fork (tip 8) (fork (tip 9) (tip 10))) (fork (tip 7) (tip 11))) (tip 12)) (fork (fork (fork (fork (fork (tip 1) (tip 2)) (tip 3)) (tip 4)) (tip 5)) (tip 6)))
def t4 : Tree := (fork (fork (fork (tip 7) (tip 11)) (fork (fork (tip 8) (fork (tip 9) (tip 10))) (tip 12))) (fork (fork (fork (fork (fork (tip 1) (tip 2)) (tip 3)) (tip 4)) (tip 5)) (tip 6)))
def t5 : Tree := (fork (fork (fork (tip 8) (fork (tip 9) (tip 10))) (tip 12)) (fork (fork (tip 7) (tip 11)) (fork (fork (fork (fork (fork (tip 1) (tip 2)) (tip 3)) (tip 4)) (tip 5)) (tip 6))))
def t6 : Tree := (fork (fork (fork (fork (fork (fork (tip 1) (tip 2)) (tip 3)) (tip 4)) (tip 5)) (fork (tip 6) (fork (tip 7) (tip 11)))) (fork (fork (tip 8) (fork (tip 9) (tip 10))) (tip 12)))
def t7 : Tree := (fork (fork (fork (fork (fork (tip 1) (tip 2)) (fork (tip 3) (tip 4))) (tip 5)) (fork (tip 6) (fork (tip 7) (tip 11)))) (fork (fork (tip 8) (fork (tip 9) (tip 10))) (tip 12)))
def t8 : Tree := (fork (fork (fork (fork (tip 1) (fork (tip 2) (fork (tip 3) (tip 4)))) (tip 5)) (fork (tip 6) (fork (tip 7) (tip 11)))) (fork (fork (tip 8) (fork (tip 9) (tip 10))) (tip 12)))
def t9 : Tree := (fork (fork (fork (fork (tip 2) (fork (tip 3) (tip 4))) (fork (tip 1) (tip 5))) (fork (tip 6) (fork (tip 7) (tip 11)))) (fork (fork (tip 8) (fork (tip 9) (tip 10))) (tip 12)))
def t10 : Tree := (fork (fork (fork (tip 1) (tip 5)) (fork (fork (tip 2) (fork (tip 3) (tip 4))) (fork (tip 6) (fork (tip 7) (tip 11))))) (fork (fork (tip 8) (fork (tip 9) (tip 10))) (tip 12)))
def t11 : Tree := (fork (fork (fork (tip 2) (fork (tip 3) (tip 4))) (fork (tip 6) (fork (tip 7) (tip 11)))) (fork (fork (tip 1) (tip 5)) (fork (fork (tip 8) (fork (tip 9) (tip 10))) (tip 12))))
def t12 : Tree := (fork (fork (fork (tip 3) (tip 4)) (fork (tip 2) (fork (tip 6) (fork (tip 7) (tip 11))))) (fork (fork (tip 1) (tip 5)) (fork (fork (tip 8) (fork (tip 9) (tip 10))) (tip 12))))
def t13 : Tree := (fork (fork (tip 3) (fork (tip 4) (fork (tip 2) (fork (tip 6) (fork (tip 7) (tip 11)))))) (fork (fork (tip 1) (tip 5)) (fork (fork (tip 8) (fork (tip 9) (tip 10))) (tip 12))))
def t14 : Tree := (fork (tip 3) (fork (fork (tip 4) (fork (tip 2) (fork (tip 6) (fork (tip 7) (tip 11))))) (fork (fork (tip 1) (tip 5)) (fork (fork (tip 8) (fork (tip 9) (tip 10))) (tip 12)))))
def t15 : Tree := (fork (fork (fork (fork (fork (tip 9) (tip 10)) (fork (tip 8) (tip 12))) (fork (tip 1) (tip 5))) (fork (tip 4) (fork (tip 2) (fork (tip 6) (fork (tip 7) (tip 11)))))) (tip 3))
def t16 : Tree := (fork (fork (fork (fork (tip 9) (tip 10)) (fork (fork (tip 8) (tip 12)) (fork (tip 1) (tip 5)))) (fork (tip 4) (fork (tip 2) (fork (tip 6) (fork (tip 7) (tip 11)))))) (tip 3))
def t17 : Tree := (fork (fork (fork (tip 9) (fork (tip 10) (fork (fork (tip 8) (tip 12)) (fork (tip 1) (tip 5))))) (fork (tip 4) (fork (tip 2) (fork (tip 6) (fork (tip 7) (tip 11)))))) (tip 3))
def t18 : Tree := (fork (fork (tip 9) (fork (fork (tip 10) (fork (fork (tip 8) (tip 12)) (fork (tip 1) (tip 5)))) (fork (tip 4) (fork (tip 2) (fork (tip 6) (fork (tip 7) (tip 11))))))) (tip 3))
def t19 : Tree := (fork (fork (fork (fork (fork (tip 5) (fork (tip 1) (fork (tip 8) (tip 12)))) (tip 10)) (fork (tip 4) (fork (tip 2) (fork (tip 6) (fork (tip 7) (tip 11)))))) (tip 9)) (tip 3))
def t20 : Tree := (fork (fork (fork (fork (fork (fork (tip 12) (fork (tip 8) (tip 1))) (tip 5)) (tip 10)) (fork (tip 4) (fork (tip 2) (fork (tip 6) (fork (tip 7) (tip 11)))))) (tip 9)) (tip 3))
def t21 : Tree := (fork (fork (fork (fork (fork (fork (tip 11) (fork (tip 7) (tip 6))) (tip 2)) (tip 4)) (fork (fork (fork (tip 12) (fork (tip 8) (tip 1))) (tip 5)) (tip 10))) (tip 9)) (tip 3))
def t22 : Tree := (fork (fork (fork (fork (fork (tip 11) (fork (fork (tip 7) (tip 6)) (tip 2))) (tip 4)) (fork (fork (fork (tip 12) (fork (tip 8) (tip 1))) (tip 5)) (tip 10))) (tip 9)) (tip 3))
def t23 : Tree := (fork (fork (fork (fork (fork (fork (tip 6) (fork (tip 7) (tip 2))) (tip 11)) (tip 4)) (fork (fork (fork (tip 12) (fork (tip 8) (tip 1))) (tip 5)) (tip 10))) (tip 9)) (tip 3))
def t24 : Tree := (fork (fork (fork (fork (fork (tip 6) (fork (tip 7) (tip 2))) (tip 11)) (tip 4)) (fork (fork (fork (tip 12) (fork (tip 8) (tip 1))) (tip 5)) (tip 10))) (fork (tip 9) (tip 3)))

theorem step0 : Walk t0 t1 1 := other (inside (inside (twist)))
theorem step1 : Walk t1 t2 1 := inside (inside (inside (twist)))
theorem step2 : Walk t2 t3 1 := inside (inside (cross))
theorem step3 : Walk t3 t4 1 := inside (cross)
theorem step4 : Walk t4 t5 1 := cross
theorem step5 : Walk t5 t6 1 := other (flip twist)
theorem step6 : Walk t6 t7 1 := inside (inside (inside (twist)))
theorem step7 : Walk t7 t8 1 := inside (inside (inside (twist)))
theorem step8 : Walk t8 t9 1 := inside (inside (cross))
theorem step9 : Walk t9 t10 1 := inside (cross)
theorem step10 : Walk t10 t11 1 := cross
theorem step11 : Walk t11 t12 1 := inside (cross)
theorem step12 : Walk t12 t13 1 := inside (twist)
theorem step13 : Walk t13 t14 1 := twist
theorem step14 : Walk t14 t15 1 := other (other (other (cross)))
theorem step15 : Walk t15 t16 1 := inside (inside (twist))
theorem step16 : Walk t16 t17 1 := inside (inside (twist))
theorem step17 : Walk t17 t18 1 := inside (twist)
theorem step18 : Walk t18 t19 1 := inside (other (inside (other (flip cross))))
theorem step19 : Walk t19 t20 1 := inside (inside (inside (inside (other (flip cross)))))
theorem step20 : Walk t20 t21 1 := inside (inside (other (other (other (flip cross)))))
theorem step21 : Walk t21 t22 1 := inside (inside (inside (inside (twist))))
theorem step22 : Walk t22 t23 1 := inside (inside (inside (inside (other (cross)))))
theorem step23 : Walk t23 t24 1 := twist

theorem upper : Walk t0 t24 24 :=
  step0.append (step1.append (step2.append (step3.append (step4.append (step5.append (step6.append (step7.append (step8.append (step9.append (step10.append (step11.append (step12.append (step13.append (step14.append (step15.append (step16.append (step17.append (step18.append (step19.append (step20.append (step21.append (step22.append (step23)))))))))))))))))))))))

theorem labelled : leaves t0 = [1,2,3,4,5,6,7,8,9,10,11,12] := by
  decide +kernel

theorem sameLeaves : (leaves t0).Perm (leaves t24) := conserved upper

def colour : Nat → Nat
  | 1 => 1
  | 2 => 1
  | 3 => 7
  | 4 => 8
  | 5 => 9
  | 6 => 10
  | 7 => 2
  | 8 => 2
  | 9 => 11
  | 10 => 12
  | 11 => 13
  | 12 => 14
  | _ => 0

theorem safe : Safe colour t0 := by
  unfold t0
  repeat' first | rfl | apply Safe.cherry | apply Safe.single | apply Safe.join
  all_goals
    intro i h
    simp [colour] at h
    split at h <;> simp_all

theorem projection (k) :
    Walk (paint colour t0) (paint colour t24) k ↔ Walk t0 t24 k := by
  apply safe.exact
  apply sameLeaves.nodup_iff.mp
  rw [labelled]
  decide +kernel

#print axioms projection

-- The potential and its three properties are supplied as hypotheses.
theorem exact_if (f : Tree → Nat) (lip : Potential f)
    (hs : f (paint colour t0) = 0) (ht : f (paint colour t24) = 24) :
    Walk t0 t24 24 ∧ ∀ k, Walk t0 t24 k → 24 ≤ k := by
  refine ⟨upper, ?_⟩
  intro k p
  have h := bound lip (p.map colour)
  simpa [hs, ht] using h

#print axioms upper
#print axioms labelled
#print axioms sameLeaves
#print axioms exact_if
end NNI.Witness66
