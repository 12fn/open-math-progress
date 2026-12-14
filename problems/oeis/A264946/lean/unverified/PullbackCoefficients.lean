namespace A264946Proof
variable {K : Type*} [Field K]
def pullJ0 (t : K) : K := -2*(t + 1)/(2*t - 1)
def pullJ1 (t : K) : K := -2*(t + 1)*(2*t - 1)*(4*t + 1)/((2*t + 1)*(4*t^2 + 2*t + 1))
def pullK0 (t : K) : K := -27*t^2/((t + 1)^2*(8*t - 1))
def pullK1 (t : K) : K := 27*t^2*(2*t + 1)^2/((t + 1)^2*(2*t - 1)^2*(4*t + 1)^2)
end A264946Proof
