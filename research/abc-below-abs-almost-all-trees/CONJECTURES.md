# Unproved patterns

None remain from the computations. The following observations prompted further checks and then proofs.

* Terminal star contributions rose with degree, while contributions with two or more internal neighbours fell. The appendix proves both trends. The exact checks cover successive degrees from 3 to 50 for every allowed internal degree and the derivative argument covers the tail.
* Subdivision of a direct link between branching vertices improved the score, and subdivision of a direct pendant edge reduced it. The appendix covers the whole quadrant after checking the square from 3 through 50 and its boundary against the limiting comparison. Run `python3 patterns.py`.
* A degree-30 terminal star first paid for a trivalent junction. Theorem 4 proves the resulting growth transition. Run `python3 threshold.py`.
* The four negative slopes and their ordering, including the reversal of the labelled versus unlabelled comparison between cap four and no cap, follow from the disjoint intervals. Run `python3 verify.py`. Only these two settings were measured to that precision. They give no data on the shape of the interpolation in the cap.

No finite-size tail fit, variance estimate or numerical optimization of the unrestricted rate was used. There is no data-supported conjecture here about its prefactor or about exact equality.
