import RScan
import RapidConfig
namespace HeightSwitch.Rapid.Fast
attribute [local instance] High.config High.quality
section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
lemma far : 4*(10^200)^50 < cut 19295 := by decide +kernel
lemma pass1000 : UpTo 1000 := more (i := 0) (len := 1000) start (by decide +kernel)
lemma pass2000 : UpTo 2000 := more (i := 1000) (len := 1000) pass1000 (by decide +kernel)
lemma pass3000 : UpTo 3000 := more (i := 2000) (len := 1000) pass2000 (by decide +kernel)
lemma pass4000 : UpTo 4000 := more (i := 3000) (len := 1000) pass3000 (by decide +kernel)
lemma pass5000 : UpTo 5000 := more (i := 4000) (len := 1000) pass4000 (by decide +kernel)
lemma pass6000 : UpTo 6000 := more (i := 5000) (len := 1000) pass5000 (by decide +kernel)
lemma pass7000 : UpTo 7000 := more (i := 6000) (len := 1000) pass6000 (by decide +kernel)
lemma pass8000 : UpTo 8000 := more (i := 7000) (len := 1000) pass7000 (by decide +kernel)
lemma pass9000 : UpTo 9000 := more (i := 8000) (len := 1000) pass8000 (by decide +kernel)
lemma pass10000 : UpTo 10000 := more (i := 9000) (len := 1000) pass9000 (by decide +kernel)
lemma pass11000 : UpTo 11000 := more (i := 10000) (len := 1000) pass10000 (by decide +kernel)
lemma pass12000 : UpTo 12000 := more (i := 11000) (len := 1000) pass11000 (by decide +kernel)
lemma pass13000 : UpTo 13000 := more (i := 12000) (len := 1000) pass12000 (by decide +kernel)
lemma pass14000 : UpTo 14000 := more (i := 13000) (len := 1000) pass13000 (by decide +kernel)
lemma pass15000 : UpTo 15000 := more (i := 14000) (len := 1000) pass14000 (by decide +kernel)
lemma pass16000 : UpTo 16000 := more (i := 15000) (len := 1000) pass15000 (by decide +kernel)
lemma pass17000 : UpTo 17000 := more (i := 16000) (len := 1000) pass16000 (by decide +kernel)
lemma pass18000 : UpTo 18000 := more (i := 17000) (len := 1000) pass17000 (by decide +kernel)
lemma pass19295 : UpTo 19295 := more (i := 18000) (len := 1295) pass18000 (by decide +kernel)
end
end HeightSwitch.Rapid.Fast
#print axioms HeightSwitch.Rapid.Fast.pass19295
