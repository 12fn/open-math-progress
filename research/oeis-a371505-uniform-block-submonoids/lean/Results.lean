import Order15
import Order16
import Specification
import Names15
import Names16

namespace UBP

theorem order15 : (census 15).card = 296674841799 := by
  rw [census_eq 15 labels15 unique15 perm15, rows15, result15]

theorem order16 : (census 16).card = 160648537149776 := by
  rw [census_eq 16 labels16 unique16 perm16, rows16, result16]

#print axioms census_spec
#print axioms order15
#print axioms order16

end UBP
