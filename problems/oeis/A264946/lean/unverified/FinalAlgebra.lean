namespace A264946Proof
noncomputable section
variable {K : Type*} [CommRing K]
def finalMultiplier (t : K) : K := 15*t^3*(1-2*t)^2*(1+2*t)^3*(1+2*t+4*t^2)^2
def finalR (t : K) : K := -15*t^3*(1-2*t)*(1+2*t)^2*(1+2*t+4*t^2)^2*(44*t^2-48*t+37)
def finalFA (t : K) : K := 6*t^2*(1+2*t)^3*(1+2*t+4*t^2)^2*(10*t^3-114*t^2+120*t+1)
def finalTA (t : K) : K := (8*t-1)*(1+2*t)^3*(1+2*t+4*t^2)^2*(46*t^4-374*t^3+330*t^2+22*t+1)
def finalFB (t : K) : K := 18*t^2*(1-2*t)^3*(1+2*t)^2*(4*t+1)^2*(10*t^3-6*t^2+12*t+1)
def betaPolynomial (t : K) : K := 96*t^8-1088*t^7-704*t^6-984*t^5-1090*t^4-406*t^3-54*t^2-2*t+1
def finalTB (t : K) : K := -3*(1-2*t)^3*(4*t+1)^2*betaPolynomial t

section Field
variable {F : Type*} [Field F]
def compactH1 (q f h : F) : F := 9*f+27*h-q*h
def compactH2 (q f h : F) : F := q*(3*f+9/2*h-2)-q^2*h/6
def compactH3 (q f h : F) : F := (108/5+q/5)*f+(729/10-9*q/5-q^2/30)*h

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
lemma final_algebra (t f h g k : F) (ht : t ≠ 0) (hd : 1-2*t ≠ 0)
    (he : 1+2*t ≠ 0) (hA : 1+2*t+4*t^2 ≠ 0) (hp : 1+t ≠ 0)
    [CharZero F] :
  let a := (1-2*t)^3/t^2
  let b := (1+2*t+4*t^2)^3/(t^2*(1+2*t)^2)
  finalMultiplier t *
    ((partialQ t+partialA0 t*f+partialA1 t*compactH1 a f h+
      partialA2 t*compactH2 a f h+partialA3 t*compactH3 a f h+
      partialB0 t*g+partialB1 t*compactH1 b g k+
      partialB2 t*compactH2 b g k+partialB3 t*compactH3 b g k)/partialE t) =
    finalR t+finalFA t*f+finalTA t*h+finalFB t*g+finalTB t*k := by
  dsimp [compactH1,compactH2,compactH3,partialQ,partialE,partialA0,partialA1,partialA2,partialA3,
    partialB0,partialB1,partialB2,partialB3,finalMultiplier,finalR,finalFA,finalTA,finalFB,finalTB,betaPolynomial]
  have hp' : t+1 ≠ 0 := by simpa [add_comm] using hp
  have he' : 2*t+1 ≠ 0 := by simpa [add_comm] using he
  have hA' : 4*t^2+2*t+1 ≠ 0 := by convert hA using 1 <;> ring
  have hdn : 1-t*2 ≠ 0 := by convert hd using 1 <;> ring
  have hen : 1+t*2 ≠ 0 := by convert he using 1 <;> ring
  have hen' : t*2+1 ≠ 0 := by convert he using 1 <;> ring
  have hAn : t*(t*4+2)+1 ≠ 0 := by convert hA using 1 <;> ring
  field_simp [ht,hd,he,hA,hp,hp',he',hA',hdn,hen,hen',hAn]
  ring
end Field
end
end A264946Proof
