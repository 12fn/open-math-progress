import FastProof
import FastChecks
namespace BaseCert
theorem good_all (s : Code) : good s := good_from_blocks primary_all secondary_all s
end BaseCert
#print axioms BaseCert.good_all
