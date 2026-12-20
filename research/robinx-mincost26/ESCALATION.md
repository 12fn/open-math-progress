# Assessment

**DONE** for shortlist item 4. The problem asks for an improvement or an optimality proof. A schedule at 11,712 settles the improvement question. The lower and upper certificates also put this witness within 8% of the true optimum for the compact priced-round problem.

**How close to exact optimization?** I would not describe the remaining gap of 862 as close to a proof. The new lower certificate already has 12,955 leaves, and the witness search can return to the same schedules many times. Neither phenomenon indicates how many steps remain.

**Best lead.** Strengthen the relaxation at individual branch nodes. The current proof reuses a small collection of odd-set supports obtained near the root. Re-separating odd sets using fractional solutions in difficult children may raise the weakest leaf bounds and reduce the required branching. An extended checker would need to read and validate local supports as well as prices. The same counting proof would apply. Simply asking the current generator for a much higher cutoff could be expensive.

**Harder follow-up.** Determine the exact minimum for the same 26 teams, 25 priced rounds and directed costs, with a matching schedule and lower certificate.
