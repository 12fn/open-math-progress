# oeis-a198014

A198014: Number of isomorphism classes of nanocones with 3 pentagons and a nearsymmetric boundary of length n.

[Left to Solve](https://lefttosolve.com/p/oeis-a198014) · [OEIS A198014](https://oeis.org/A198014)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T09:22:31Z
- Time spent · 148 min
- Outcome · released (gap)

**Approach.** Reduce the generating-function identity to a six-residue cubic coefficient formula. Separate orientation-preserving classes from mirror identification, prove the involution count, and derive the proposed oriented count from shell recurrences and the reflection count from finite axis parameters. Develop direct permutation geometry and corner deletion to justify the missing shell classification.

**Where it broke.** The identities Nat.card (OrientedClasses (boundary n)) = markedCount n and Nat.card {c : OrientedClasses (boundary n) // reflectClass (boundary n) c = c} = reflectedCount n are not proved for n > 0. In particular, no bijection between all IsPatch maps and the recursively generated shell codes has been established. The deletion construction preserves edge pairing, looplessness, simplicity, vertex-cycle relations, and unaffected face lengths. For a pentagonal corner, the new exterior has 6*n+6 darts and visits distinct vertices. However, the required smaller-boundary patch theorem and its biconnectivity proof are missing. Intermediate two-pentagon and one-pentagon patches require a generalized predicate and treatment of zero-side degeneracies. Deleting the pentagonal corner at dart 2 in the 40-dart n=1 example produces a boundary beginning 222, so the original no-three-consecutive-degree-two hypothesis cannot be reused after deletion. The interior reflection-axis classification is also missing. The proved hexagon inequalities are lower bounds, so they do not establish finiteness. Recursive children must count all fillings and therefore cannot retain the original requirement that some pentagon meet the rim.

**Salvage.** `OMA.A198014Work.pentWays_zero`, `OMA.A198014Work.pentWays_shell`, `OMA.A198014Work.pentWays_count`, `OMA.A198014Work.QuadRecurrence.peel1`, `OMA.A198014Work.QuadRecurrence.peel2`, `OMA.A198014Work.QuadRecurrence.peel3`, `OMA.A198014Work.QuadRecurrence.shell`, `OMA.A198014Work.QuadRecurrence.shrink_long_of_pos`, `OMA.A198014Work.QuadRecurrence.shrink_long`, `OMA.A198014Work.QuadRecurrence.long_eq_max`, `OMA.A198014Work.QuadRecurrence.edge_step`, `OMA.A198014Work.QuadRecurrence.edge_one`, `OMA.A198014Work.QuadRecurrence.edge_two`, `OMA.A198014Work.QuadRecurrence.edge_formula`, `OMA.A198014Work.QuadRecurrence.unit_square`, `OMA.A198014Work.QuadRecurrence.equal_long_formula_le`, `OMA.A198014Work.QuadRecurrence.equal_long_formula`, `OMA.A198014Work.QuadRecurrence.first_side_formula`, `OMA.A198014Work.QuadRecurrence.second_corner_formula`, `OMA.A198014Work.QuadRecurrence.third_corner_formula`, `OMA.A198014Work.quadValue_symm`, `OMA.A198014Work.quadValue_succ`, `OMA.A198014Work.rowSum_step`, `OMA.A198014Work.predictedRow_step`, `OMA.A198014Work.rowSum_formula`, `OMA.A198014Work.marked_arithmetic`, `OMA.A198014Work.edge_difference`, `OMA.A198014Work.quadValue_zero`, `OMA.A198014Work.QuadRecurrence.second_corner_quad`, `OMA.A198014Work.QuadRecurrence.third_corner_quad`, `OMA.A198014Work.QuadRecurrence.first_shell_row`, `OMA.A198014Work.QuadRecurrence.second_shell_row`, `OMA.A198014Work.QuadRecurrence.third_shell_row`, `OMA.A198014Work.QuadRecurrence.shellCount_formula`, `OMA.A198014Work.sixValid_insert`, `OMA.A198014Work.sixValid_end`, `OMA.A198014Work.fiveWays_formula`, `OMA.A198014Work.fiveValid_rotate`, `OMA.A198014Work.fiveValid_peel`, `OMA.A198014Work.fiveValid_stalled`, `OMA.A198014Work.FiveRecurrence.formula`, `OMA.A198014Work.outside_card`, `OMA.A198014Work.outside_card_boundary`, `OMA.A198014Work.orbit_eq_iff`, `OMA.A198014Work.orbit_mem_orbits`, `OMA.A198014Work.orbits_disjoint`, `OMA.A198014Work.orbits_cover`, `OMA.A198014Work.sum_orbits_card`, `OMA.A198014Work.inside_card_and_sum`, `OMA.A198014Work.face_card`, `OMA.A198014Work.size_from_hexagons`, `OMA.A198014Work.vertices_from_hexagons`, `OMA.A198014Work.boundary_vertices_le`, `OMA.A198014Work.hexagons_lower_bound`, `OMA.A198014Work.isomorphic_size`, `OMA.A198014Work.finite_classes_of_size_bound`, `OMA.A198014Work.finite_classes_iff_size_bound`, `OMA.A198014Work.finite_classes_iff_hexagon_bound`, `OMA.A198014Work.orbit_isCycleOn`, `OMA.A198014Work.pow_orbit_card`, `OMA.A198014Work.pow_eq_self_iff_degree_dvd`, `OMA.A198014Work.turn_sq_of_degree_two`, `OMA.A198014Work.turn_inverse_of_degree_two`, `OMA.A198014Work.inner_face_step_at_degree_two`, `OMA.A198014Work.inner_face_sameCycle_at_degree_two`, `OMA.A198014Work.orbit_pow_injective`, `OMA.A198014Work.reverse_boundary_chain`, `OMA.A198014Work.same_inner_face_along_boundary_chain`, `OMA.A198014Work.degree_one_of_turn_fixed`, `OMA.A198014Work.turn_ne_self`, `OMA.A198014Work.edge_faces_distinct`, `OMA.A198014Work.opposite_exterior_face_inside`, `OMA.A198014Work.outer_chain_inner_face_bound`, `OMA.A198014Work.outer_degree_two_chain_le_five`, `OMA.A198014Work.degree_three_turn_cube`, `OMA.A198014Work.degree_three_inverse`, `OMA.A198014Work.degree_two_of_turn_square`, `OMA.A198014Work.turn_outside_not_outside`, `OMA.A198014Work.outside_apply`, `OMA.A198014Work.outside_symm_apply`, `OMA.A198014Work.outside_vertex_unique`, `OMA.A198014Work.flip_before_face`, `OMA.A198014Work.flip_before_inverse`, `OMA.A198014Work.chord_step`, `OMA.A198014Work.no_chord_of_odd_boundary`, `OMA.A198014Work.alternating_get`, `OMA.A198014Work.side_get`, `OMA.A198014Work.boundary_get`, `OMA.A198014Work.boundary_mod_step`, `OMA.A198014Work.boundaryThree_no_adjacent`, `OMA.A198014Work.boundaryThree_no_three_twos`, `OMA.A198014Work.boundaryThree_reverse_no_adjacent`, `OMA.A198014Work.boundaryThree_reverse_no_three_twos`, `OMA.A198014Work.boundaryWord_get_degree`, `OMA.A198014Work.outside_pow_mod`, `OMA.A198014Work.patch_boundary_coordinate`, `OMA.A198014Work.local_pattern_of_coordinates`, `OMA.A198014Work.patch_boundary_pattern`, `OMA.A198014Work.patch_no_chord`, `OMA.A198014Work.spoke_endpoint_on_boundary`, `OMA.A198014Work.patch_spoke_ends_interior`, `OMA.A198014Work.corner_face_shape`, `OMA.A198014Work.patch_corner_exists`, `OMA.A198014Work.commuting_nat_pow`, `OMA.A198014Work.commuting_sameCycle`, `OMA.A198014Work.map_ext_of_connected`, `OMA.A198014Work.oriented_map_ext`, `OMA.A198014Work.commuting_inverse`, `OMA.A198014Work.inverse_commuting`, `OMA.A198014Work.face_cycle_preserving`, `OMA.A198014Work.face_cycle_reversing`, `OMA.A198014Work.isomorphic_refl`, `OMA.A198014Work.isomorphic_trans`, `OMA.A198014Work.isomorphic_symm`, `OMA.A198014Work.patch_isomorphic_equivalence`, `OMA.A198014Work.boundary_breaks`, `OMA.A198014Work.boundary_short_corner`, `OMA.A198014Work.boundary_reflection`, `OMA.A198014Work.degree_from_boundaryWord`, `OMA.A198014Work.canonical_start_unique`, `OMA.A198014Work.boundaryWord_of_coordinates`, `OMA.A198014Work.canonical_start_exists`, `OMA.A198014Work.orbit_image_of_commuting`, `OMA.A198014Work.degree_preserved`, `OMA.A198014Work.boundaryWord_preserved`, `OMA.A198014Work.oriented_automorphism_trivial`, `OMA.A198014Work.orbit_inverse`, `OMA.A198014Work.orbits_inverse`, `OMA.A198014Work.orbits_image_of_commuting`, `OMA.A198014Work.mirror_face_commute`, `OMA.A198014Work.mirror_face_cycle`, `OMA.A198014Work.mirror_orbits`, `OMA.A198014Work.mirror_outside_mem`, `OMA.A198014Work.mirror_outside`, `OMA.A198014Work.mirror_inside`, `OMA.A198014Work.mirror_degree`, `OMA.A198014Work.degree_sameCycle`, `OMA.A198014Work.mirror_boundaryWord`, `OMA.A198014Work.orbit_family_closed`, `OMA.A198014Work.mirror_isPatch`, `OMA.A198014Work.mirror_mirror`, `OMA.A198014Work.mirror_isomorphic`, `OMA.A198014Work.OrientedIso.toIso`, `OMA.A198014Work.OrientedIso.refl`, `OMA.A198014Work.OrientedIso.symm`, `OMA.A198014Work.OrientedIso.trans`, `OMA.A198014Work.negative_face_iff`, `OMA.A198014Work.isomorphic_iff_oriented_or_mirror`, `OMA.A198014Work.OrientedIso.mirror`, `OMA.A198014Work.patchMirror_involutive`, `OMA.A198014Work.reflectClass_involutive`, `OMA.A198014Work.forgetOrientation_reflect`, `OMA.A198014Work.connected_of_descent`, `OMA.A198014Work.adjacent_symm`, `OMA.A198014Work.avoiding_symm`, `OMA.A198014Work.patchOne_flip`, `OMA.A198014Work.patchOne_no_loops`, `OMA.A198014Work.patchOne_simple`, `OMA.A198014Work.sameCycle_iff_color`, `OMA.A198014Work.orbit_eq_color_fiber`, `OMA.A198014Work.orbits_eq_color_image`, `OMA.A198014Work.card_orbits_eq_of_color`, `OMA.A198014Work.cycleOne`, `OMA.A198014Work.faceCycleOne`, `OMA.A198014Work.descentOne`, `OMA.A198014Work.connectedOne`, `OMA.A198014Work.biconnectedOne`, `OMA.A198014Work.vertexOne_surj`, `OMA.A198014Work.faceOne_surj`, `OMA.A198014Work.patchOne_vertex_count`, `OMA.A198014Work.patchOne_face_count`, `OMA.A198014Work.patchOne_orbits`, `OMA.A198014Work.orbitOne`, `OMA.A198014Work.faceOrbitOne`, `OMA.A198014Work.outsideOne`, `OMA.A198014Work.degreeOne`, `OMA.A198014Work.insideOne`, `OMA.A198014Work.patchOne_vertices`, `OMA.A198014Work.patchOne_euler`, `OMA.A198014Work.patchOne_face_simple`, `OMA.A198014Work.patchOne_degrees`, `OMA.A198014Work.patchOne_face_sizes`, `OMA.A198014Work.patchOne_pentagons`, `OMA.A198014Work.patchOne_rim`, `OMA.A198014Work.patchOne_boundary`, `OMA.A198014Work.isPatchOne`, `OMA.A198014Work.patchTwo_flip`, `OMA.A198014Work.patchTwo_no_loops`, `OMA.A198014Work.patchTwo_simple`, `OMA.A198014Work.cycleTwo`, `OMA.A198014Work.faceCycleTwo`, `OMA.A198014Work.descentTwo`, `OMA.A198014Work.connectedTwo`, `OMA.A198014Work.biconnectedTwo`, `OMA.A198014Work.vertexTwo_surj`, `OMA.A198014Work.faceTwo_surj`, `OMA.A198014Work.patchTwo_vertex_count`, `OMA.A198014Work.patchTwo_face_count`, `OMA.A198014Work.patchTwo_orbits`, `OMA.A198014Work.orbitTwo`, `OMA.A198014Work.faceOrbitTwo`, `OMA.A198014Work.outsideTwo`, `OMA.A198014Work.degreeTwo`, `OMA.A198014Work.insideTwo`, `OMA.A198014Work.patchTwo_vertices`, `OMA.A198014Work.patchTwo_euler`, `OMA.A198014Work.patchTwo_face_simple`, `OMA.A198014Work.patchTwo_degrees`, `OMA.A198014Work.patchTwo_face_sizes`, `OMA.A198014Work.patchTwo_pentagons`, `OMA.A198014Work.patchTwo_rim`, `OMA.A198014Work.patchTwo_boundary`, `OMA.A198014Work.isPatchTwo`, `OMA.A198014Work.firstClass_ne_secondClass`, `OMA.A198014Work.first_count_lower_bound`, `OMA.A198014Work.canonical_start_preserved`, `OMA.A198014Work.mirror_face_card`, `OMA.A198014Work.patchOne_start`, `OMA.A198014Work.mirrorOne_start`, `OMA.A198014Work.patchOne_chiral`, `OMA.A198014Work.patchTwo_symmetric`, `OMA.A198014Work.flipGroup_cases`, `OMA.A198014Work.involution_orbitRel`, `OMA.A198014Work.involution_quotient_count`, `OMA.A198014Work.predicted_pos`, `OMA.A198014Work.predicted_rec`, `OMA.A198014Work.predicted_series_identity`, `OMA.A198014Work.series_eq_predicted_iff`, `OMA.A198014Work.finite_of_count_formula`, `OMA.A198014Work.identity_iff_count_formula`, `OMA.A198014Work.target_iff_count_formula`, `OMA.A198014Work.reflectedCount_even`, `OMA.A198014Work.reflectedCount_odd`, `OMA.A198014Work.card_ReflectionCode`, `OMA.A198014Work.predicted_double`, `OMA.A198014Work.forgetOrientation_surjective`, `OMA.A198014Work.classes_finite_of_oriented`, `OMA.A198014Work.count_by_reflection`, `OMA.A198014Work.markedCount_pos`, `OMA.A198014Work.target_of_oriented_and_reflection_counts`, `OMA.A198014Work.firstOriented_chiral`, `OMA.A198014Work.firstOriented_ne_second`, `OMA.A198014Work.reflectedFirst_ne_second`, `OMA.A198014Work.secondOriented_fixed`, `OMA.A198014Work.first_oriented_count_lower_bound`, `OMA.A198014Work.first_reflection_count_lower_bound`, `OMA.A198014Work.boundary_vertex_dart`, `OMA.A198014Work.flip_turn_inverse`, `OMA.A198014Work.edge_between_boundary_vertices`, `OMA.A198014Work.onBoundary_of_outside`, `OMA.A198014Work.onBoundary_sameCycle`, `OMA.A198014Work.inside_face_not_outside`, `OMA.A198014Work.boundary_face_edge_at_vertex`, `OMA.A198014Work.rim_onBoundary`, `OMA.A198014Work.rim_no_single_gap`, `OMA.A198014Work.rim_no_single_edge`, `OMA.A198014Work.consecutive_rim_edges`, `OMA.A198014Work.rim_no_four`, `OMA.A198014Work.binary_rim_five`, `OMA.A198014Work.binary_rim_six`, `OMA.A198014Work.fin56_one_add_one`, `OMA.A198014Work.fin56_two_add_one`, `OMA.A198014Work.orbit_pow_mod`, `OMA.A198014Work.cycle_coordinate_step`, `OMA.A198014Work.rim_arc_coordinates`, `OMA.A198014Work.filter_orbit_image`, `OMA.A198014Work.inner_face_rim_arc`, `OMA.A198014Work.fin56_arc_card`, `OMA.A198014Work.inner_face_rim_card`, `OMA.A198014Work.ite_three_two_eq_two`, `OMA.A198014Work.boundary_corners_card`, `OMA.A198014Work.inner_face_eq_of_mem`, `OMA.A198014Work.inner_face_rim_card_cases`, `OMA.A198014Work.rim_union`, `OMA.A198014Work.sum_rim_card`, `OMA.A198014Work.exists_corner_of_three_rim`, `OMA.A198014Work.three_rim_faces_le_three`, `OMA.A198014Work.hexagons_rim_lower_bound`, `OMA.A198014Work.outside_pow_ne`, `OMA.A198014Work.corner_face_edges`, `OMA.A198014Work.corner_face_unique`, `OMA.A198014Work.corner_face_three`, `OMA.A198014Work.three_rim_faces_card`, `OMA.A198014Work.rim_faces_card`, `OMA.A198014Work.rim_faces_hexagon_bound`, `OMA.A198014Work.finite_of_finite_involution_quotient`, `OMA.A198014Work.oriented_finite_iff`, `OMA.A198014Work.reversing_automorphism_involutive`, `OMA.A198014Work.reversing_automorphism_unique`, `OMA.A198014Work.reverse_index_sum`, `OMA.A198014Work.mirror_canonical_start`, `OMA.A198014Work.reversing_canonical_image`, `OMA.A198014Work.reversing_boundary_step`, `OMA.A198014Work.reversing_fixed_boundary_vertex`, `OMA.A198014Work.reflection_index_unique`, `OMA.A198014Work.reversing_fixed_boundary_vertex_unique`, `OMA.A198014Work.axis_vertex_degree`, `OMA.A198014Work.reversing_fixed_boundary_edge`, `OMA.A198014Work.deleteCyclePoint_fixed`, `OMA.A198014Work.deleteCyclePoint_apply`, `OMA.A198014Work.collapsed_step_sameCycle`, `OMA.A198014Work.delete_step_sameCycle`, `OMA.A198014Work.deleteCyclePoint_sameCycle`, `OMA.A198014Work.deleteCyclePointRestrict_sameCycle`, `OMA.A198014Work.deleteCyclePoint_preserves_fixed`, `OMA.A198014Work.deleteCyclePoints_preserves_fixed`, `OMA.A198014Work.deleteCyclePoints_fixed`, `OMA.A198014Work.deleteCyclePoints_mem_iff`, `OMA.A198014Work.deleteCyclePoints_sameCycle`, `OMA.A198014Work.deleteCyclePointsRestrict_sameCycle`, `OMA.A198014Work.deleteCyclePoints_apply_of_retained`, `OMA.A198014Work.deleteCyclePoints_skip_one`, `OMA.A198014Work.trimDart_injective`, `OMA.A198014Work.trimDart_retained`, `OMA.A198014Work.trimDart_flip`, `OMA.A198014Work.conjugated_sameCycle`, `OMA.A198014Work.trimDart_turn_cycle`, `OMA.A198014Work.trimMap_flip`, `OMA.A198014Work.trimMap_no_loops`, `OMA.A198014Work.trimMap_simple`, `OMA.A198014Work.trimMap_degree_le`, `OMA.A198014Work.trimMap_adjacent`, `OMA.A198014Work.trimMap_avoiding`, `OMA.A198014Work.trimMap_orbit_image`, `OMA.A198014Work.trimMap_degree`, `OMA.A198014Work.trimMap_size`, `OMA.A198014Work.outside_flip_not_outside`, `OMA.A198014Work.corner_edges_outside`, `OMA.A198014Work.corner_deleted_flip`, `OMA.A198014Work.corner_edges_card`, `OMA.A198014Work.corner_deleted_card`, `OMA.A198014Work.corner_deleted_root_retained`, `OMA.A198014Work.deleteCornerMap_size`, `OMA.A198014Work.trimDart_turn`, `OMA.A198014Work.trimDart_face_of_retained`, `OMA.A198014Work.trimDart_face_pow`, `OMA.A198014Work.trimDart_face_cycle_of_retained`, `OMA.A198014Work.trimMap_face_orbit_image`, `OMA.A198014Work.trimMap_face_card`, `OMA.A198014Work.trimDart_face_skip_one`, `OMA.A198014Work.corner_deleted_faces`, `OMA.A198014Work.corner_other_face_retained`, `OMA.A198014Work.deleteCornerMap_other_face_card`, `OMA.A198014Work.corner_deleted_neither_outside`, `OMA.A198014Work.corner_spokes_retained`, `OMA.A198014Work.deleteCornerMap_first_junction`, `OMA.A198014Work.deleteCornerMap_second_junction`, `OMA.A198014Work.face_apply_pow`, `OMA.A198014Work.outside_powers_injective_nat`, `OMA.A198014Work.corner_outer_retained`, `OMA.A198014Work.deleteCornerMap_root_embed`, `OMA.A198014Work.deleteCornerMap_outer_walk`, `OMA.A198014Work.deleteCornerMap_pentagonal_walk`, `OMA.A198014Work.deleteCornerMap_pentagonal_period`, `OMA.A198014Work.deleteCornerMap_pentagonal_outside_card`, `OMA.A198014Work.deleteCornerMap_outside_cases`, `OMA.A198014Work.deleteCornerMap_outside_vertex_unique`, `OMA.A198014Work.patchOne_two_outside`, `OMA.A198014Work.cutOne_three_degree_twos`, `OMA.A198014Work.cutOne_not_strict_boundary_pattern`

**Closeness (self-estimate).** 0.35/100

**Recorded Lean result.** Unsolved goal after target_iff_count_formula.mpr: n : Nat, hn : 0 < n, |- Nat.card (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary n)) = OMA.A198014Work.predicted n.

**Dead-end summary.**

DEAD END: The coefficient algebra and local map geometry are proved, but the global enumeration is not.

The exact missing statements, for n>0, are

- Nat.card (OrientedClasses (boundary n)) = floor((2n(n+1)^2+1)/3);
- Nat.card of the mirror-fixed oriented classes equals reflectedCount n.

The checked theorem target_of_oriented_and_reflection_counts derives the original statement from these two equalities. The checked theorem target_iff_count_formula instead reduces the original statement directly to Nat.card (Classes (boundary n)) = predicted n. Neither missing count has been proved, and finiteness has not been established independently.

The shell recurrence gives the right numerical values. Its arithmetic is formalized through QuadRecurrence.equal_long_formula, QuadRecurrence.shellCount_formula and FiveRecurrence.formula. Those hypotheses have not been instantiated by actual patch counts. The required graph-to-shell bijection must handle zero-side intermediate boundaries and prove that deletion preserves the generalized patch conditions. Recursive children must count all fillings, so the original rim-pentagon condition must also be omitted there. ReflectionBoundary identifies the unique fixed boundary vertex and an opposite edge fixed by a reversal; the interior-axis families remain unclassified.

Verified original-map geometry includes no boundary chords; a unique canonical boundary start; trivial orientation-preserving automorphisms; at most one reversal, which is involutive; one two- or three-edge boundary arc per rim face; exactly three three-edge rim faces; and exactly 3n+2 rim faces. Thus h≥3n−1, where h counts hexagons. This is a lower bound and cannot prove finiteness. Finiteness is equivalent to a uniform upper bound on h at fixed n.

The dart-deletion construction preserves vertex-cycle relations among retained darts, edge pairing, absence of loops and multiple edges, and all unaffected face lengths. A concrete corner deletion removes six darts. For a pentagonal corner its new exterior cycle has 6n+6 darts and visits distinct vertices. The complete smaller-patch theorem, especially biconnectivity and the new boundary word, is still missing.

The two explicit n=1 maps have 40 and 46 darts. Both satisfy the original IsPatch predicate. The first is chiral and the second is reflection-symmetric, giving three distinct oriented classes and two distinct unoriented classes. The numerical cardinality lower bounds require finiteness and are not an exact classification.

salvage.lean contains the verified lemmas and definitions in one file importing the original statement. The full theorem remains unproved. No counterexample or precise known-open-problem implication was established.

**Logged details.**

- 2026-12-09T09:22:31Z · released · 148m

**Lean files.** [`Algebra.lean`](lean/Algebra.lean), [`BinaryRim.lean`](lean/BinaryRim.lean), [`BoundaryCorners.lean`](lean/BoundaryCorners.lean), [`BoundaryEdges.lean`](lean/BoundaryEdges.lean), [`BoundaryPattern.lean`](lean/BoundaryPattern.lean), [`CanonicalRoot.lean`](lean/CanonicalRoot.lean), [`CheckMod.lean`](lean/unverified/CheckMod.lean), [`CheckNames.lean`](lean/unverified/CheckNames.lean), [`Chirality.lean`](lean/Chirality.lean), [`ChordGeometry.lean`](lean/ChordGeometry.lean), [`CornerBoundary.lean`](lean/CornerBoundary.lean), [`CornerBoundarySimple.lean`](lean/CornerBoundarySimple.lean), [`CornerDeletion.lean`](lean/CornerDeletion.lean), [`CornerFaces.lean`](lean/CornerFaces.lean), [`CornerGeometry.lean`](lean/CornerGeometry.lean), [`CornerJunctions.lean`](lean/CornerJunctions.lean), [`CountReduction.lean`](lean/CountReduction.lean), [`CycleCertificate.lean`](lean/CycleCertificate.lean), [`Debug.lean`](lean/Debug.lean), [`Definitions.lean`](lean/Definitions.lean), [`DeleteDart.lean`](lean/DeleteDart.lean), [`DeleteDarts.lean`](lean/DeleteDarts.lean), [`ExampleBase.lean`](lean/ExampleBase.lean), [`ExampleBaseTwo.lean`](lean/ExampleBaseTwo.lean), [`ExampleCycleOnly.lean`](lean/ExampleCycleOnly.lean), [`ExampleCycles.lean`](lean/unverified/ExampleCycles.lean), [`ExampleDescent.lean`](lean/ExampleDescent.lean), [`ExamplePrefix0.lean`](lean/ExamplePrefix0.lean), [`ExamplePrefix1.lean`](lean/unverified/ExamplePrefix1.lean), [`ExamplePrefix2.lean`](lean/unverified/ExamplePrefix2.lean), [`ExamplePrefix3.lean`](lean/unverified/ExamplePrefix3.lean), [`ExamplePrefix4.lean`](lean/unverified/ExamplePrefix4.lean), [`ExamplePrefix5.lean`](lean/unverified/ExamplePrefix5.lean), [`ExampleProperties.lean`](lean/ExampleProperties.lean), [`ExamplePropertiesTwo.lean`](lean/ExamplePropertiesTwo.lean), [`ExampleStats.lean`](lean/unverified/ExampleStats.lean), [`Examples.lean`](lean/unverified/Examples.lean), [`FaceGeometry.lean`](lean/FaceGeometry.lean), [`FilterDebug.lean`](lean/FilterDebug.lean), [`InvolutionCount.lean`](lean/InvolutionCount.lean), [`Isomorphism.lean`](lean/Isomorphism.lean), [`LocalGeometry.lean`](lean/LocalGeometry.lean), [`Mirror.lean`](lean/Mirror.lean), [`MirrorCanonical.lean`](lean/MirrorCanonical.lean), [`NoChords.lean`](lean/NoChords.lean), [`OrientationFinite.lean`](lean/OrientationFinite.lean), [`Oriented.lean`](lean/Oriented.lean), [`Pentagonal.lean`](lean/Pentagonal.lean), [`QuadDebug.lean`](lean/unverified/QuadDebug.lean), [`Quadrilateral.lean`](lean/Quadrilateral.lean), [`ReflectionArithmetic.lean`](lean/ReflectionArithmetic.lean), [`ReflectionBoundary.lean`](lean/ReflectionBoundary.lean), [`ReflectionRigidity.lean`](lean/ReflectionRigidity.lean), [`Rigidity.lean`](lean/Rigidity.lean), [`RimArc.lean`](lean/RimArc.lean), [`RimCard.lean`](lean/RimCard.lean), [`RimCounting.lean`](lean/RimCounting.lean), [`RimExact.lean`](lean/RimExact.lean), [`RimGeometry.lean`](lean/RimGeometry.lean), [`RowArithmetic.lean`](lean/RowArithmetic.lean), [`ShellCount.lean`](lean/ShellCount.lean), [`SmallMaps.lean`](lean/SmallMaps.lean), [`SmallMapsTwo.lean`](lean/SmallMapsTwo.lean), [`Structure.lean`](lean/Structure.lean), [`ThreeOriented.lean`](lean/ThreeOriented.lean), [`TrimFaces.lean`](lean/TrimFaces.lean), [`TrimMap.lean`](lean/TrimMap.lean), [`TwoClasses.lean`](lean/TwoClasses.lean), [`ZeroSide.lean`](lean/ZeroSide.lean), [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Algebra.lean`](lean/Algebra.lean)

**verified (not standalone, imports `Definitions.lean`).**

- `OMA.A198014Work.predicted_zero` · line 16 · verified · axioms `propext`

```lean
OMA.A198014Work.predicted_zero : OMA.A198014Work.predicted 0 = 0
```

- `OMA.A198014Work.predicted_pos` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.predicted_pos {n : ℕ} (hn : 0 < n) : 0 < OMA.A198014Work.predicted n
```

- `OMA.A198014Work.predicted_rec` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.predicted_rec (n : ℕ) :
  ↑(OMA.A198014Work.predicted (n + 8)) - ↑(OMA.A198014Work.predicted (n + 7)) -
                  2 * ↑(OMA.A198014Work.predicted (n + 6)) +
                ↑(OMA.A198014Work.predicted (n + 5)) +
              2 * ↑(OMA.A198014Work.predicted (n + 4)) +
            ↑(OMA.A198014Work.predicted (n + 3)) -
          2 * ↑(OMA.A198014Work.predicted (n + 2)) -
        ↑(OMA.A198014Work.predicted (n + 1)) +
      ↑(OMA.A198014Work.predicted n) =
    0
```

- `OMA.A198014Work.predicted_series_identity` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.predicted_series_identity :
  OMA.A198014Work.predictedSeries *
      ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
    (3 * PowerSeries.X ^ 5 + 2 * PowerSeries.X ^ 4 + 5 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 2 + 6 * PowerSeries.X +
        2) *
      PowerSeries.X
```

- `OMA.A198014Work.series_eq_predicted_iff` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.series_eq_predicted_iff :
  OMA.S_oeis_a198014.series = OMA.A198014Work.predictedSeries ↔
    ∀ (n : ℕ),
      0 < n → Nat.card (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary n)) = OMA.A198014Work.predicted n
```

- `OMA.A198014Work.finite_of_count_formula` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.finite_of_count_formula
  (h :
    ∀ (n : ℕ),
      0 < n → Nat.card (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary n)) = OMA.A198014Work.predicted n)
  (n : ℕ) (hn : 0 < n) : Finite (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary n))
```

- `OMA.A198014Work.identity_iff_count_formula` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.identity_iff_count_formula :
  OMA.S_oeis_a198014.series *
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      (3 * PowerSeries.X ^ 5 + 2 * PowerSeries.X ^ 4 + 5 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 2 +
            6 * PowerSeries.X +
          2) *
        PowerSeries.X ↔
    ∀ (n : ℕ),
      0 < n → Nat.card (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary n)) = OMA.A198014Work.predicted n
```

- `OMA.A198014Work.target_iff_count_formula` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.target_iff_count_formula :
  (∀ (n : ℕ), 0 < n → Finite (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary n))) ∧
      OMA.S_oeis_a198014.series *
          ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
        (3 * PowerSeries.X ^ 5 + 2 * PowerSeries.X ^ 4 + 5 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 2 +
              6 * PowerSeries.X +
            2) *
          PowerSeries.X ↔
    ∀ (n : ℕ),
      0 < n → Nat.card (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary n)) = OMA.A198014Work.predicted n
```

### [`BinaryRim.lean`](lean/BinaryRim.lean)

**verified (not standalone, imports `RimGeometry.lean`).**

- `OMA.A198014Work.binary_rim_five` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.binary_rim_five (b : Fin 5 → Bool) :
  OMA.A198014Work.BinaryRimPattern b → (∃ i, b i = true) → OMA.A198014Work.BinaryRimArc b
```

- `OMA.A198014Work.binary_rim_six` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.binary_rim_six (b : Fin 6 → Bool) :
  OMA.A198014Work.BinaryRimPattern b → (∃ i, b i = true) → OMA.A198014Work.BinaryRimArc b
```

### [`BoundaryCorners.lean`](lean/BoundaryCorners.lean)

**verified (not standalone, imports `CanonicalRoot.lean`, `RimCard.lean`).**

- `OMA.A198014Work.ite_three_two_eq_two` · line 9 · verified · axioms `propext`

```lean
OMA.A198014Work.ite_three_two_eq_two (P : Prop) [Decidable P] : (if P then 3 else 2) = 2 ↔ ¬P
```

- `OMA.A198014Work.boundary_corners_card` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundary_corners_card {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) :
  (OMA.A198014Work.boundaryCorners M).card = 3
```

### [`BoundaryEdges.lean`](lean/BoundaryEdges.lean)

**verified (not standalone, imports `NoChords.lean`).**

- `OMA.A198014Work.boundary_vertex_dart` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundary_vertex_dart {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M)
  {d e : Fin M.size} (hv : M.turn.SameCycle e d) :
  d = e ∨ d = (Equiv.symm M.turn) e ∨ OMA.S_oeis_a198014.degree M e = 3 ∧ d = M.turn e
```

- `OMA.A198014Work.flip_turn_inverse` · line 25 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.flip_turn_inverse {M : OMA.S_oeis_a198014.MapData} (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d)
  (e : Fin M.size) : M.flip ((Equiv.symm M.turn) e) = (Equiv.symm (OMA.S_oeis_a198014.face M)) e
```

- `OMA.A198014Work.edge_between_boundary_vertices` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.edge_between_boundary_vertices {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hd : OMA.A198014Work.OnBoundary M d) (he : OMA.A198014Work.OnBoundary M (M.flip d)) :
  d ∈ OMA.S_oeis_a198014.outside M ∨ M.flip d ∈ OMA.S_oeis_a198014.outside M
```

- `OMA.A198014Work.onBoundary_of_outside` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.onBoundary_of_outside {M : OMA.S_oeis_a198014.MapData} {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) : OMA.A198014Work.OnBoundary M d
```

- `OMA.A198014Work.onBoundary_sameCycle` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.onBoundary_sameCycle {M : OMA.S_oeis_a198014.MapData} {d e : Fin M.size}
  (hd : OMA.A198014Work.OnBoundary M d) (he : M.turn.SameCycle d e) : OMA.A198014Work.OnBoundary M e
```

- `OMA.A198014Work.inside_face_not_outside` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.inside_face_not_outside {M : OMA.S_oeis_a198014.MapData} {d : Fin M.size}
  (hd : OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) d ∈ OMA.S_oeis_a198014.inside M) :
  d ∉ OMA.S_oeis_a198014.outside M
```

- `OMA.A198014Work.boundary_face_edge_at_vertex` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundary_face_edge_at_vertex {M : OMA.S_oeis_a198014.MapData} {w : List ℕ}
  (h : OMA.S_oeis_a198014.IsPatch w M) {d : Fin M.size}
  (hd : OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) d ∈ OMA.S_oeis_a198014.inside M)
  (hb : OMA.A198014Work.OnBoundary M d) :
  M.flip d ∈ OMA.S_oeis_a198014.outside M ∨
    M.flip ((Equiv.symm (OMA.S_oeis_a198014.face M)) d) ∈ OMA.S_oeis_a198014.outside M
```

### [`BoundaryPattern.lean`](lean/BoundaryPattern.lean)

**verified (not standalone, imports `LocalGeometry.lean`).**

- `OMA.A198014Work.alternating_get` · line 5 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.alternating_get (n i : ℕ) (hi : i < 2 * n) :
  (List.replicate n [2, 3]).flatten[i] = if i % 2 = 0 then 2 else 3
```

- `OMA.A198014Work.side_get` · line 19 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.side_get (n i : ℕ) (hi : i < 2 * n + 1) :
  (OMA.S_oeis_a198014.side n)[i] = if i = 0 ∨ i % 2 = 1 then 2 else 3
```

- `OMA.A198014Work.boundary_get` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundary_get (n i : ℕ) (hi : i < 6 * n + 7) :
  (OMA.S_oeis_a198014.boundary n)[i] = if OMA.A198014Work.boundaryThree n i then 3 else 2
```

- `OMA.A198014Work.boundary_mod_step` · line 60 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundary_mod_step (n i k : ℕ) (hi : i < 6 * n + 7) (hk : k ≤ 2) :
  (i + k) % (6 * n + 7) = if i + k < 6 * n + 7 then i + k else i + k - (6 * n + 7)
```

- `OMA.A198014Work.boundaryThree_no_adjacent` · line 66 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundaryThree_no_adjacent (n i : ℕ) (hi : i < 6 * n + 7) :
  OMA.A198014Work.boundaryThree n i → ¬OMA.A198014Work.boundaryThree n ((i + 1) % (6 * n + 7))
```

- `OMA.A198014Work.boundaryThree_no_three_twos` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundaryThree_no_three_twos (n i : ℕ) (hn : 0 < n) (hi : i < 6 * n + 7) :
  ¬OMA.A198014Work.boundaryThree n i →
    ¬OMA.A198014Work.boundaryThree n ((i + 1) % (6 * n + 7)) → OMA.A198014Work.boundaryThree n ((i + 2) % (6 * n + 7))
```

- `OMA.A198014Work.boundaryThree_reverse_no_adjacent` · line 79 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundaryThree_reverse_no_adjacent (n i : ℕ) (hi : i < 6 * n + 7) :
  OMA.A198014Work.boundaryThree n (6 * n + 6 - i) → ¬OMA.A198014Work.boundaryThree n (6 * n + 6 - (i + 1) % (6 * n + 7))
```

- `OMA.A198014Work.boundaryThree_reverse_no_three_twos` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundaryThree_reverse_no_three_twos (n i : ℕ) (hn : 0 < n) (hi : i < 6 * n + 7) :
  ¬OMA.A198014Work.boundaryThree n (6 * n + 6 - i) →
    ¬OMA.A198014Work.boundaryThree n (6 * n + 6 - (i + 1) % (6 * n + 7)) →
      OMA.A198014Work.boundaryThree n (6 * n + 6 - (i + 2) % (6 * n + 7))
```

- `OMA.A198014Work.boundaryWord_get_degree` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundaryWord_get_degree {M : OMA.S_oeis_a198014.MapData} (d : Fin M.size) (i : ℕ)
  (hi : i < (OMA.S_oeis_a198014.outside M).card) :
  (OMA.S_oeis_a198014.boundaryWord M d)[i]! = OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ i) d)
```

- `OMA.A198014Work.outside_pow_mod` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.outside_pow_mod {M : OMA.S_oeis_a198014.MapData} {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (i : ℕ) :
  (OMA.S_oeis_a198014.face M ^ (i % (OMA.S_oeis_a198014.outside M).card)) d = (OMA.S_oeis_a198014.face M ^ i) d
```

- `OMA.A198014Work.patch_boundary_coordinate` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patch_boundary_coordinate {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) :
  ∃ d ∈ OMA.S_oeis_a198014.outside M,
    (∀ (i : ℕ),
        OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ i) d) =
          if OMA.A198014Work.boundaryThree n (i % (6 * n + 7)) then 3 else 2) ∨
      ∀ (i : ℕ),
        OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ i) d) =
          if OMA.A198014Work.boundaryThree n (6 * n + 6 - i % (6 * n + 7)) then 3 else 2
```

- `OMA.A198014Work.local_pattern_of_coordinates` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.local_pattern_of_coordinates {M : OMA.S_oeis_a198014.MapData} (d₀ : Fin M.size)
  (hd₀ : d₀ ∈ OMA.S_oeis_a198014.outside M) (P : ℕ → Prop) [DecidablePred P]
  (hcoord : ∀ (i : ℕ), OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ i) d₀) = if P i then 3 else 2)
  (hP : ∀ (i : ℕ), P i → ¬P (i + 1)) (hQ : ∀ (i : ℕ), ¬P i → ¬P (i + 1) → P (i + 2)) :
  (∀ d ∈ OMA.S_oeis_a198014.outside M,
      OMA.S_oeis_a198014.degree M d = 3 → OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2) ∧
    ∀ d ∈ OMA.S_oeis_a198014.outside M,
      OMA.S_oeis_a198014.degree M d = 2 →
        OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2 →
          OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) ≠ 2
```

- `OMA.A198014Work.patch_boundary_pattern` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patch_boundary_pattern {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) :
  (∀ d ∈ OMA.S_oeis_a198014.outside M,
      OMA.S_oeis_a198014.degree M d = 3 → OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2) ∧
    (∀ d ∈ OMA.S_oeis_a198014.outside M,
        OMA.S_oeis_a198014.degree M d = 2 →
          OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2 →
            OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) ≠ 2) ∧
      ∃ d ∈ OMA.S_oeis_a198014.outside M, OMA.S_oeis_a198014.degree M d = 2
```

### [`CanonicalRoot.lean`](lean/CanonicalRoot.lean)

**verified (not standalone, imports `BoundaryPattern.lean`, `Isomorphism.lean`).**

- `OMA.A198014Work.boundary_breaks` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundary_breaks (n i : ℕ) (hn : 0 < n) (hi : i < 6 * n + 7) :
  ¬OMA.A198014Work.boundaryThree n i ∧ ¬OMA.A198014Work.boundaryThree n ((i + 1) % (6 * n + 7)) ↔
    i = 0 ∨ i = 2 * n + 1 ∨ i = 4 * n + 4
```

- `OMA.A198014Work.boundary_short_corner` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundary_short_corner (n i : ℕ) (hn : 0 < n) (hi : i < 6 * n + 7)
  (hi0 : ¬OMA.A198014Work.boundaryThree n i) (hi1 : ¬OMA.A198014Work.boundaryThree n ((i + 1) % (6 * n + 7)))
  (hj0 : ¬OMA.A198014Work.boundaryThree n ((i + (2 * n + 1)) % (6 * n + 7)))
  (hj1 : ¬OMA.A198014Work.boundaryThree n ((i + (2 * n + 2)) % (6 * n + 7))) : i = 0
```

- `OMA.A198014Work.boundary_reflection` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundary_reflection (n i : ℕ) (hi : i < 6 * n + 7) :
  OMA.A198014Work.boundaryThree n (6 * n + 6 - (4 * n + 4 + i) % (6 * n + 7)) ↔ OMA.A198014Work.boundaryThree n i
```

- `OMA.A198014Work.degree_from_boundaryWord` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.degree_from_boundaryWord {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (hw : OMA.S_oeis_a198014.boundaryWord M d = OMA.S_oeis_a198014.boundary n)
  (i : ℕ) :
  OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ i) d) =
    if OMA.A198014Work.boundaryThree n (i % (6 * n + 7)) then 3 else 2
```

- `OMA.A198014Work.canonical_start_unique` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.canonical_start_unique {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d e : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (he : e ∈ OMA.S_oeis_a198014.outside M)
  (hdw : OMA.S_oeis_a198014.boundaryWord M d = OMA.S_oeis_a198014.boundary n)
  (hew : OMA.S_oeis_a198014.boundaryWord M e = OMA.S_oeis_a198014.boundary n) : d = e
```

- `OMA.A198014Work.boundaryWord_of_coordinates` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundaryWord_of_coordinates {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (d : Fin M.size)
  (hc :
    ∀ i < 6 * n + 7,
      OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ i) d) =
        if OMA.A198014Work.boundaryThree n i then 3 else 2) :
  OMA.S_oeis_a198014.boundaryWord M d = OMA.S_oeis_a198014.boundary n
```

- `OMA.A198014Work.canonical_start_exists` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.canonical_start_exists {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) :
  ∃ d ∈ OMA.S_oeis_a198014.outside M, OMA.S_oeis_a198014.boundaryWord M d = OMA.S_oeis_a198014.boundary n
```

- `OMA.A198014Work.orbit_image_of_commuting` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbit_image_of_commuting {k l : ℕ} (r : Equiv.Perm (Fin k)) (s : Equiv.Perm (Fin l)) (h : Fin k ≃ Fin l)
  (hh : ∀ (d : Fin k), h (r d) = s (h d)) (d : Fin k) :
  OMA.S_oeis_a198014.orbit s (h d) = Finset.image (⇑h) (OMA.S_oeis_a198014.orbit r d)
```

- `OMA.A198014Work.degree_preserved` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.degree_preserved {M N : OMA.S_oeis_a198014.MapData} (h : Fin M.size ≃ Fin N.size)
  (ht : ∀ (d : Fin M.size), h (M.turn d) = N.turn (h d)) (d : Fin M.size) :
  OMA.S_oeis_a198014.degree N (h d) = OMA.S_oeis_a198014.degree M d
```

- `OMA.A198014Work.boundaryWord_preserved` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundaryWord_preserved {M N : OMA.S_oeis_a198014.MapData} (h : Fin M.size ≃ Fin N.size)
  (hf : ∀ (d : Fin M.size), h (M.flip d) = N.flip (h d)) (ht : ∀ (d : Fin M.size), h (M.turn d) = N.turn (h d))
  (hc : (OMA.S_oeis_a198014.outside N).card = (OMA.S_oeis_a198014.outside M).card) (d : Fin M.size) :
  OMA.S_oeis_a198014.boundaryWord N (h d) = OMA.S_oeis_a198014.boundaryWord M d
```

- `OMA.A198014Work.oriented_automorphism_trivial` · line 143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.oriented_automorphism_trivial {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (hM : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) (h : Equiv.Perm (Fin M.size))
  (hf : ∀ (d : Fin M.size), h (M.flip d) = M.flip (h d)) (ht : ∀ (d : Fin M.size), h (M.turn d) = M.turn (h d))
  (hr : (OMA.S_oeis_a198014.face M).SameCycle (h M.root) M.root) : h = 1
```

### [`CheckMod.lean`](lean/unverified/CheckMod.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.mod_add`

No named theorems or lemmas found.

### [`CheckNames.lean`](lean/unverified/CheckNames.lean)

**unverified — fails.**

First error

> Unknown constant `MulAction.orbitRel_def`

No named theorems or lemmas found.

### [`Chirality.lean`](lean/Chirality.lean)

**verified (not standalone, imports `Oriented.lean`, `TwoClasses.lean`).**

- `OMA.A198014Work.canonical_start_preserved` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.canonical_start_preserved {M N : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (hM : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M)
  (hN : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) N) (hn : 0 < n) (h : Fin M.size ≃ Fin N.size)
  (hf : ∀ (d : Fin M.size), h (M.flip d) = N.flip (h d)) (ht : ∀ (d : Fin M.size), h (M.turn d) = N.turn (h d))
  (hr : (OMA.S_oeis_a198014.face N).SameCycle (h M.root) N.root) {d : Fin M.size} {e : Fin N.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (he : e ∈ OMA.S_oeis_a198014.outside N)
  (hdw : OMA.S_oeis_a198014.boundaryWord M d = OMA.S_oeis_a198014.boundary n)
  (hew : OMA.S_oeis_a198014.boundaryWord N e = OMA.S_oeis_a198014.boundary n) : h d = e
```

- `OMA.A198014Work.mirror_face_card` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.mirror_face_card {M : OMA.S_oeis_a198014.MapData} (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d)
  (d : Fin M.size) :
  (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face (OMA.A198014Work.mirror M)) d).card =
    (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.turn d)).card
```

- `OMA.A198014Work.patchOne_start` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_start :
  3 ∈ OMA.S_oeis_a198014.outside OMA.A198014Work.patchOne ∧
    OMA.S_oeis_a198014.boundaryWord OMA.A198014Work.patchOne 3 = OMA.S_oeis_a198014.boundary 1
```

- `OMA.A198014Work.mirrorOne_start` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.mirrorOne_start :
  25 ∈ OMA.S_oeis_a198014.outside (OMA.A198014Work.mirror OMA.A198014Work.patchOne) ∧
    OMA.S_oeis_a198014.boundaryWord (OMA.A198014Work.mirror OMA.A198014Work.patchOne) 25 = OMA.S_oeis_a198014.boundary 1
```

- `OMA.A198014Work.patchOne_chiral` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_chiral :
  ¬OMA.A198014Work.OrientedIso OMA.A198014Work.patchOne (OMA.A198014Work.mirror OMA.A198014Work.patchOne)
```

- `OMA.A198014Work.patchTwo_symmetric` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_symmetric :
  OMA.A198014Work.OrientedIso OMA.A198014Work.patchTwo (OMA.A198014Work.mirror OMA.A198014Work.patchTwo)
```

### [`ChordGeometry.lean`](lean/ChordGeometry.lean)

**verified (not standalone, imports `FaceGeometry.lean`).**

- `OMA.A198014Work.degree_three_turn_cube` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.degree_three_turn_cube {M : OMA.S_oeis_a198014.MapData} {d : Fin M.size}
  (hd : OMA.S_oeis_a198014.degree M d = 3) : M.turn (M.turn (M.turn d)) = d
```

- `OMA.A198014Work.degree_three_inverse` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.degree_three_inverse {M : OMA.S_oeis_a198014.MapData} {d : Fin M.size}
  (hd : OMA.S_oeis_a198014.degree M d = 3) : (Equiv.symm M.turn) d = M.turn (M.turn d)
```

- `OMA.A198014Work.degree_two_of_turn_square` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.degree_two_of_turn_square {M : OMA.S_oeis_a198014.MapData} {w : List ℕ}
  (h : OMA.S_oeis_a198014.IsPatch w M) {d : Fin M.size} (hs : M.turn (M.turn d) = d) : OMA.S_oeis_a198014.degree M d = 2
```

- `OMA.A198014Work.turn_outside_not_outside` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.turn_outside_not_outside {M : OMA.S_oeis_a198014.MapData} {w : List ℕ}
  (h : OMA.S_oeis_a198014.IsPatch w M) {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a198014.outside M) :
  M.turn d ∉ OMA.S_oeis_a198014.outside M
```

- `OMA.A198014Work.outside_apply` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.outside_apply {M : OMA.S_oeis_a198014.MapData} {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) : (OMA.S_oeis_a198014.face M) d ∈ OMA.S_oeis_a198014.outside M
```

- `OMA.A198014Work.outside_symm_apply` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.outside_symm_apply {M : OMA.S_oeis_a198014.MapData} {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) : (Equiv.symm (OMA.S_oeis_a198014.face M)) d ∈ OMA.S_oeis_a198014.outside M
```

- `OMA.A198014Work.outside_vertex_unique` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.outside_vertex_unique {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M)
  {d e : Fin M.size} (hd : d ∈ OMA.S_oeis_a198014.outside M) (he : e ∈ OMA.S_oeis_a198014.outside M)
  (hv : M.turn.SameCycle d e) : d = e
```

- `OMA.A198014Work.flip_before_face` · line 44 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.flip_before_face {M : OMA.S_oeis_a198014.MapData} (d : Fin M.size) :
  M.flip d = (Equiv.symm M.turn) ((OMA.S_oeis_a198014.face M) d)
```

- `OMA.A198014Work.flip_before_inverse` · line 47 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.flip_before_inverse {M : OMA.S_oeis_a198014.MapData} (d : Fin M.size) :
  M.flip ((Equiv.symm (OMA.S_oeis_a198014.face M)) d) = (Equiv.symm M.turn) d
```

- `OMA.A198014Work.chord_step` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.chord_step {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M)
  (h33 :
    ∀ d ∈ OMA.S_oeis_a198014.outside M,
      OMA.S_oeis_a198014.degree M d = 3 → OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2)
  (h222 :
    ∀ d ∈ OMA.S_oeis_a198014.outside M,
      OMA.S_oeis_a198014.degree M d = 2 →
        OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2 →
          OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) ≠ 2)
  {d e : Fin M.size} (hd : d ∈ OMA.S_oeis_a198014.outside M) (he : e ∈ OMA.S_oeis_a198014.outside M)
  (hd3 : OMA.S_oeis_a198014.degree M d = 3) (he3 : OMA.S_oeis_a198014.degree M e = 3)
  (hch : M.flip (M.turn d) = M.turn e) :
  OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) = 3 ∧
    OMA.S_oeis_a198014.degree M
          ((Equiv.symm (OMA.S_oeis_a198014.face M)) ((Equiv.symm (OMA.S_oeis_a198014.face M)) e)) =
        3 ∧
      M.flip (M.turn ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d))) =
        M.turn ((Equiv.symm (OMA.S_oeis_a198014.face M)) ((Equiv.symm (OMA.S_oeis_a198014.face M)) e))
```

- `OMA.A198014Work.no_chord_of_odd_boundary` · line 175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.no_chord_of_odd_boundary {M : OMA.S_oeis_a198014.MapData} {w : List ℕ}
  (h : OMA.S_oeis_a198014.IsPatch w M)
  (h33 :
    ∀ d ∈ OMA.S_oeis_a198014.outside M,
      OMA.S_oeis_a198014.degree M d = 3 → OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2)
  (h222 :
    ∀ d ∈ OMA.S_oeis_a198014.outside M,
      OMA.S_oeis_a198014.degree M d = 2 →
        OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2 →
          OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) ≠ 2)
  (hodd : Odd (OMA.S_oeis_a198014.outside M).card)
  (h2 : ∃ z ∈ OMA.S_oeis_a198014.outside M, OMA.S_oeis_a198014.degree M z = 2) {d e : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (he : e ∈ OMA.S_oeis_a198014.outside M)
  (hd3 : OMA.S_oeis_a198014.degree M d = 3) (he3 : OMA.S_oeis_a198014.degree M e = 3) : M.flip (M.turn d) ≠ M.turn e
```

### [`CornerBoundary.lean`](lean/CornerBoundary.lean)

**verified (not standalone, imports `CornerGeometry.lean`, `CornerJunctions.lean`).**

- `OMA.A198014Work.face_apply_pow` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.face_apply_pow (M : OMA.S_oeis_a198014.MapData) (d : Fin M.size) (i : ℕ) :
  (OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M ^ i) d) = (OMA.S_oeis_a198014.face M ^ (i + 1)) d
```

- `OMA.A198014Work.outside_powers_injective_nat` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.outside_powers_injective_nat {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) {i j : ℕ} (hi : i < 6 * n + 7) (hj : j < 6 * n + 7)
  (he : (OMA.S_oeis_a198014.face M ^ i) d = (OMA.S_oeis_a198014.face M ^ j) d) : i = j
```

- `OMA.A198014Work.corner_outer_retained` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_outer_retained {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) {i : ℕ} (hi : 3 ≤ i) (hiL : i < 6 * n + 7) :
  (OMA.S_oeis_a198014.face M ^ i) d ∉ OMA.A198014Work.cornerDeleted M d
```

- `OMA.A198014Work.deleteCornerMap_root_embed` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCornerMap_root_embed {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) :
  OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d) (OMA.A198014Work.deleteCornerMap h hd).root =
    (OMA.S_oeis_a198014.face M ^ 3) d
```

- `OMA.A198014Work.deleteCornerMap_outer_walk` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCornerMap_outer_walk {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (i : ℕ) :
  i ≤ 6 * n + 3 →
    OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d)
        ((OMA.S_oeis_a198014.face (OMA.A198014Work.deleteCornerMap h hd) ^ i)
          (OMA.A198014Work.deleteCornerMap h hd).root) =
      (OMA.S_oeis_a198014.face M ^ (i + 3)) d
```

- `OMA.A198014Work.deleteCornerMap_pentagonal_walk` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCornerMap_pentagonal_walk {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (h0 : OMA.S_oeis_a198014.degree M d = 3)
  (h1 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2)
  (h2 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) = 2)
  (h3 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ 3) d) = 3)
  (h5 : (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.turn d)).card = 5) :
  OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d)
        ((OMA.S_oeis_a198014.face (OMA.A198014Work.deleteCornerMap h hd) ^ (6 * n + 4))
          (OMA.A198014Work.deleteCornerMap h hd).root) =
      M.turn d ∧
    OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d)
          ((OMA.S_oeis_a198014.face (OMA.A198014Work.deleteCornerMap h hd) ^ (6 * n + 5))
            (OMA.A198014Work.deleteCornerMap h hd).root) =
        M.flip (M.turn ((OMA.S_oeis_a198014.face M ^ 3) d)) ∧
      (OMA.S_oeis_a198014.face (OMA.A198014Work.deleteCornerMap h hd) ^ (6 * n + 6))
            (OMA.A198014Work.deleteCornerMap h hd).root =
          (OMA.A198014Work.deleteCornerMap h hd).root ∧
        ∀ (j : ℕ),
          0 < j →
            j < 6 * n + 6 →
              (OMA.S_oeis_a198014.face (OMA.A198014Work.deleteCornerMap h hd) ^ j)
                  (OMA.A198014Work.deleteCornerMap h hd).root ≠
                (OMA.A198014Work.deleteCornerMap h hd).root
```

- `OMA.A198014Work.deleteCornerMap_pentagonal_period` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCornerMap_pentagonal_period {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (h0 : OMA.S_oeis_a198014.degree M d = 3)
  (h1 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2)
  (h2 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) = 2)
  (h3 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ 3) d) = 3)
  (h5 : (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.turn d)).card = 5) :
  (OMA.S_oeis_a198014.face (OMA.A198014Work.deleteCornerMap h hd) ^ (6 * n + 6))
        (OMA.A198014Work.deleteCornerMap h hd).root =
      (OMA.A198014Work.deleteCornerMap h hd).root ∧
    ∀ (j : ℕ),
      0 < j →
        j < 6 * n + 6 →
          (OMA.S_oeis_a198014.face (OMA.A198014Work.deleteCornerMap h hd) ^ j)
              (OMA.A198014Work.deleteCornerMap h hd).root ≠
            (OMA.A198014Work.deleteCornerMap h hd).root
```

- `OMA.A198014Work.deleteCornerMap_pentagonal_outside_card` · line 133 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCornerMap_pentagonal_outside_card {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (h0 : OMA.S_oeis_a198014.degree M d = 3)
  (h1 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2)
  (h2 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) = 2)
  (h3 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ 3) d) = 3)
  (h5 : (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.turn d)).card = 5) :
  (OMA.S_oeis_a198014.outside (OMA.A198014Work.deleteCornerMap h hd)).card = 6 * n + 6
```

### [`CornerBoundarySimple.lean`](lean/CornerBoundarySimple.lean)

**verified (not standalone, imports `CornerBoundary.lean`).**

- `OMA.A198014Work.deleteCornerMap_outside_cases` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCornerMap_outside_cases {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (h0 : OMA.S_oeis_a198014.degree M d = 3)
  (h1 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2)
  (h2 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) = 2)
  (h3 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ 3) d) = 3)
  (h5 : (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.turn d)).card = 5)
  {e : Fin (OMA.A198014Work.deleteCornerMap h hd).size}
  (he : e ∈ OMA.S_oeis_a198014.outside (OMA.A198014Work.deleteCornerMap h hd)) :
  OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d) e ∈ OMA.S_oeis_a198014.outside M ∨
    OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d) e = M.turn d ∨
      OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d) e =
        M.flip (M.turn ((OMA.S_oeis_a198014.face M ^ 3) d))
```

- `OMA.A198014Work.deleteCornerMap_outside_vertex_unique` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCornerMap_outside_vertex_unique {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (h0 : OMA.S_oeis_a198014.degree M d = 3)
  (h1 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2)
  (h2 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) = 2)
  (h3 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ 3) d) = 3)
  (h5 : (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.turn d)).card = 5)
  {e f : Fin (OMA.A198014Work.deleteCornerMap h hd).size}
  (he : e ∈ OMA.S_oeis_a198014.outside (OMA.A198014Work.deleteCornerMap h hd))
  (hf : f ∈ OMA.S_oeis_a198014.outside (OMA.A198014Work.deleteCornerMap h hd))
  (hv : (OMA.A198014Work.deleteCornerMap h hd).turn.SameCycle e f) : e = f
```

### [`CornerDeletion.lean`](lean/CornerDeletion.lean)

**verified (not standalone, imports `RimExact.lean`, `TrimMap.lean`).**

- `OMA.A198014Work.outside_flip_not_outside` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.outside_flip_not_outside {M : OMA.S_oeis_a198014.MapData} {w : List ℕ}
  (h : OMA.S_oeis_a198014.IsPatch w M) {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a198014.outside M) :
  M.flip d ∉ OMA.S_oeis_a198014.outside M
```

- `OMA.A198014Work.corner_edges_outside` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_edges_outside {M : OMA.S_oeis_a198014.MapData} {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) : OMA.A198014Work.cornerBoundaryEdges M d ⊆ OMA.S_oeis_a198014.outside M
```

- `OMA.A198014Work.corner_deleted_flip` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_deleted_flip {M : OMA.S_oeis_a198014.MapData} (hf : ∀ (e : Fin M.size), M.flip (M.flip e) = e)
  (d e : Fin M.size) : M.flip e ∈ OMA.A198014Work.cornerDeleted M d ↔ e ∈ OMA.A198014Work.cornerDeleted M d
```

- `OMA.A198014Work.corner_edges_card` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_edges_card {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) : (OMA.A198014Work.cornerBoundaryEdges M d).card = 3
```

- `OMA.A198014Work.corner_deleted_card` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_deleted_card {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) : (OMA.A198014Work.cornerDeleted M d).toFinset.card = 6
```

- `OMA.A198014Work.corner_deleted_root_retained` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_deleted_root_retained {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) : (OMA.S_oeis_a198014.face M ^ 3) d ∉ OMA.A198014Work.cornerDeleted M d
```

- `OMA.A198014Work.deleteCornerMap_size` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCornerMap_size {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) : (OMA.A198014Work.deleteCornerMap h hd).size = M.size - 6
```

### [`CornerFaces.lean`](lean/CornerFaces.lean)

**verified (not standalone, imports `CornerDeletion.lean`, `TrimFaces.lean`).**

- `OMA.A198014Work.corner_deleted_faces` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_deleted_faces {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (h1 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2)
  (h2 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) = 2) {e : Fin M.size}
  (he : e ∈ OMA.A198014Work.cornerDeleted M d) :
  e ∈ OMA.S_oeis_a198014.outside M ∨ e ∈ OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.flip d)
```

- `OMA.A198014Work.corner_other_face_retained` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_other_face_retained {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (h1 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2)
  (h2 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) = 2)
  {F : Finset (Fin M.size)} (hF : F ∈ OMA.S_oeis_a198014.inside M)
  (hne : F ≠ OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.flip d)) {e : Fin M.size} (he : e ∈ F) :
  e ∉ OMA.A198014Work.cornerDeleted M d
```

- `OMA.A198014Work.deleteCornerMap_other_face_card` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCornerMap_other_face_card {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (h1 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2)
  (h2 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) = 2)
  (e : Fin (OMA.A198014Work.deleteCornerMap h hd).size)
  (hF :
    OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M)
        (OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d) e) ∈
      OMA.S_oeis_a198014.inside M)
  (hne :
    OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M)
        (OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d) e) ≠
      OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.flip d)) :
  (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face (OMA.A198014Work.deleteCornerMap h hd)) e).card =
    (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M)
        (OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d) e)).card
```

### [`CornerGeometry.lean`](lean/CornerGeometry.lean)

**verified (not standalone, imports `NoChords.lean`).**

- `OMA.A198014Work.corner_face_shape` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_face_shape {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M)
  {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a198014.outside M)
  (h1 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2)
  (h2 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) = 2)
  (h3 :
    OMA.S_oeis_a198014.degree M
        ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d))) =
      3) :
  (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.turn d)).card = 5 ∧
      (OMA.S_oeis_a198014.face M) (M.turn d) =
        M.flip (M.turn ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)))) ∨
    (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.turn d)).card = 6 ∧
      (OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) (M.turn d)) =
        M.flip (M.turn ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d))))
```

- `OMA.A198014Work.patch_corner_exists` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patch_corner_exists {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) :
  ∃ d ∈ OMA.S_oeis_a198014.outside M,
    OMA.S_oeis_a198014.degree M d = 3 ∧
      OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2 ∧
        OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) = 2 ∧
          OMA.S_oeis_a198014.degree M
              ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d))) =
            3
```

### [`CornerJunctions.lean`](lean/CornerJunctions.lean)

**verified (not standalone, imports `CornerFaces.lean`, `NoChords.lean`).**

- `OMA.A198014Work.corner_deleted_neither_outside` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_deleted_neither_outside {M : OMA.S_oeis_a198014.MapData} {w : List ℕ}
  (h : OMA.S_oeis_a198014.IsPatch w M) {d e : Fin M.size} (hd : d ∈ OMA.S_oeis_a198014.outside M)
  (he : e ∉ OMA.S_oeis_a198014.outside M) (hef : M.flip e ∉ OMA.S_oeis_a198014.outside M) :
  e ∉ OMA.A198014Work.cornerDeleted M d
```

- `OMA.A198014Work.corner_spokes_retained` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_spokes_retained {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d e : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (he : e ∈ OMA.S_oeis_a198014.outside M)
  (he3 : OMA.S_oeis_a198014.degree M e = 3) :
  M.turn e ∉ OMA.A198014Work.cornerDeleted M d ∧ M.flip (M.turn e) ∉ OMA.A198014Work.cornerDeleted M d
```

- `OMA.A198014Work.deleteCornerMap_first_junction` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCornerMap_first_junction {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (hd3 : OMA.S_oeis_a198014.degree M d = 3)
  (z : Fin (OMA.A198014Work.deleteCornerMap h hd).size)
  (hz : (OMA.S_oeis_a198014.face M) (OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d) z) = d) :
  OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d)
      ((OMA.S_oeis_a198014.face (OMA.A198014Work.deleteCornerMap h hd)) z) =
    M.turn d
```

- `OMA.A198014Work.deleteCornerMap_second_junction` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCornerMap_second_junction {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (he3 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ 3) d) = 3)
  (z : Fin (OMA.A198014Work.deleteCornerMap h hd).size)
  (hz :
    OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d) z =
      M.flip (M.turn ((OMA.S_oeis_a198014.face M ^ 3) d))) :
  OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d)
      ((OMA.S_oeis_a198014.face (OMA.A198014Work.deleteCornerMap h hd)) z) =
    (OMA.S_oeis_a198014.face M ^ 3) d
```

### [`CountReduction.lean`](lean/CountReduction.lean)

**verified (not standalone, imports `InvolutionCount.lean`, `Oriented.lean`, `ReflectionArithmetic.lean`).**

- `OMA.A198014Work.forgetOrientation_surjective` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.forgetOrientation_surjective (w : List ℕ) : Function.Surjective (OMA.A198014Work.forgetOrientation w)
```

- `OMA.A198014Work.classes_finite_of_oriented` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.classes_finite_of_oriented (w : List ℕ) [Finite (OMA.A198014Work.OrientedClasses w)] :
  Finite (OMA.S_oeis_a198014.Classes w)
```

- `OMA.A198014Work.count_by_reflection` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.count_by_reflection (w : List ℕ) [Finite (OMA.A198014Work.OrientedClasses w)] :
  Nat.card (OMA.A198014Work.OrientedClasses w) + Nat.card { c // OMA.A198014Work.reflectClass w c = c } =
    2 * Nat.card (OMA.S_oeis_a198014.Classes w)
```

- `OMA.A198014Work.markedCount_pos` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.markedCount_pos {n : ℕ} (hn : 0 < n) : 0 < OMA.A198014Work.markedCount n
```

- `OMA.A198014Work.target_of_oriented_and_reflection_counts` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.target_of_oriented_and_reflection_counts
  (hm :
    ∀ (n : ℕ),
      0 < n →
        Nat.card (OMA.A198014Work.OrientedClasses (OMA.S_oeis_a198014.boundary n)) = OMA.A198014Work.markedCount n)
  (hr :
    ∀ (n : ℕ),
      0 < n →
        Nat.card { c // OMA.A198014Work.reflectClass (OMA.S_oeis_a198014.boundary n) c = c } =
          OMA.A198014Work.reflectedCount n) :
  (∀ (n : ℕ), 0 < n → Finite (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary n))) ∧
    OMA.S_oeis_a198014.series *
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      (3 * PowerSeries.X ^ 5 + 2 * PowerSeries.X ^ 4 + 5 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 2 +
            6 * PowerSeries.X +
          2) *
        PowerSeries.X
```

### [`CycleCertificate.lean`](lean/CycleCertificate.lean)

**verified (not standalone, imports `Definitions.lean`).**

- `OMA.A198014Work.sameCycle_iff_color` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.sameCycle_iff_color.{u_1, u_2} {α : Type u_1} {β : Type u_2} [Finite α] (r : Equiv.Perm α)
  (color : α → β) (root : β → α) (steps : α → ℕ) (hc : ∀ (a : α), color (r a) = color a)
  (hs : ∀ (a : α), (r ^ steps a) a = root (color a)) (a b : α) : r.SameCycle a b ↔ color a = color b
```

- `OMA.A198014Work.orbit_eq_color_fiber` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbit_eq_color_fiber {n m : ℕ} (r : Equiv.Perm (Fin n)) (color : Fin n → Fin m)
  (hc : ∀ (a b : Fin n), r.SameCycle a b ↔ color a = color b) (a : Fin n) :
  OMA.S_oeis_a198014.orbit r a = {d | color d = color a}
```

- `OMA.A198014Work.orbits_eq_color_image` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbits_eq_color_image {n m : ℕ} (r : Equiv.Perm (Fin n)) (color : Fin n → Fin m)
  (hc : ∀ (a b : Fin n), r.SameCycle a b ↔ color a = color b) (hs : Function.Surjective color) :
  OMA.S_oeis_a198014.orbits r = Finset.image (fun i => {d | color d = i}) Finset.univ
```

- `OMA.A198014Work.card_orbits_eq_of_color` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.card_orbits_eq_of_color {n m : ℕ} (r : Equiv.Perm (Fin n)) (color : Fin n → Fin m)
  (hc : ∀ (a b : Fin n), r.SameCycle a b ↔ color a = color b) (hs : Function.Surjective color) :
  (OMA.S_oeis_a198014.orbits r).card = m
```

### [`Debug.lean`](lean/Debug.lean)

**verified (not standalone, imports `CycleCertificate.lean`, `SmallMaps.lean`).**

No named theorems or lemmas found.

### [`Definitions.lean`](lean/Definitions.lean)

**verified.**

No named theorems or lemmas found.

### [`DeleteDart.lean`](lean/DeleteDart.lean)

**verified (not standalone, imports `LocalGeometry.lean`).**

- `OMA.A198014Work.deleteCyclePoint_fixed` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCyclePoint_fixed.{u_1} {α : Type u_1} [DecidableEq α] (p : Equiv.Perm α) (x : α) :
  (OMA.A198014Work.deleteCyclePoint p x) x = x
```

- `OMA.A198014Work.deleteCyclePoint_apply` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCyclePoint_apply.{u_1} {α : Type u_1} [DecidableEq α] (p : Equiv.Perm α) (x y : α) (hy : y ≠ x) :
  (OMA.A198014Work.deleteCyclePoint p x) y = if p y = x then p x else p y
```

- `OMA.A198014Work.collapsed_step_sameCycle` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.collapsed_step_sameCycle.{u_1} {α : Type u_1} [DecidableEq α] (p : Equiv.Perm α) (x y : α) :
  (OMA.A198014Work.deleteCyclePoint p x).SameCycle (OMA.A198014Work.collapseCyclePoint p x y)
    (OMA.A198014Work.collapseCyclePoint p x (p y))
```

- `OMA.A198014Work.delete_step_sameCycle` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.delete_step_sameCycle.{u_1} {α : Type u_1} [DecidableEq α] (p : Equiv.Perm α) (x y : α) :
  p.SameCycle y ((OMA.A198014Work.deleteCyclePoint p x) y)
```

- `OMA.A198014Work.deleteCyclePoint_sameCycle` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCyclePoint_sameCycle {s : ℕ} (p : Equiv.Perm (Fin s)) (x : Fin s) {y z : Fin s} (hy : y ≠ x)
  (hz : z ≠ x) : (OMA.A198014Work.deleteCyclePoint p x).SameCycle y z ↔ p.SameCycle y z
```

- `OMA.A198014Work.deleteCyclePointRestrict_sameCycle` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCyclePointRestrict_sameCycle {s : ℕ} (p : Equiv.Perm (Fin s)) (x : Fin s) (y z : { y // y ≠ x }) :
  (OMA.A198014Work.deleteCyclePointRestrict p x).SameCycle y z ↔ p.SameCycle ↑y ↑z
```

### [`DeleteDarts.lean`](lean/DeleteDarts.lean)

**verified (not standalone, imports `DeleteDart.lean`).**

- `OMA.A198014Work.deleteCyclePoint_preserves_fixed` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCyclePoint_preserves_fixed.{u_1} {α : Type u_1} [DecidableEq α] (p : Equiv.Perm α) (x y : α)
  (hy : p y = y) : (OMA.A198014Work.deleteCyclePoint p x) y = y
```

- `OMA.A198014Work.deleteCyclePoints_preserves_fixed` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCyclePoints_preserves_fixed.{u_1} {α : Type u_1} [DecidableEq α] (xs : List α) (p : Equiv.Perm α)
  (y : α) (hy : p y = y) : (OMA.A198014Work.deleteCyclePoints xs p) y = y
```

- `OMA.A198014Work.deleteCyclePoints_fixed` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCyclePoints_fixed.{u_1} {α : Type u_1} [DecidableEq α] (xs : List α) (p : Equiv.Perm α) {y : α}
  (hy : y ∈ xs) : (OMA.A198014Work.deleteCyclePoints xs p) y = y
```

- `OMA.A198014Work.deleteCyclePoints_mem_iff` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCyclePoints_mem_iff.{u_1} {α : Type u_1} [DecidableEq α] (xs : List α) (p : Equiv.Perm α)
  (y : α) : (OMA.A198014Work.deleteCyclePoints xs p) y ∈ xs ↔ y ∈ xs
```

- `OMA.A198014Work.deleteCyclePoints_sameCycle` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCyclePoints_sameCycle {s : ℕ} (xs : List (Fin s)) (p : Equiv.Perm (Fin s)) {y z : Fin s}
  (hy : y ∉ xs) (hz : z ∉ xs) : (OMA.A198014Work.deleteCyclePoints xs p).SameCycle y z ↔ p.SameCycle y z
```

- `OMA.A198014Work.deleteCyclePointsRestrict_sameCycle` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCyclePointsRestrict_sameCycle {s : ℕ} (xs : List (Fin s)) (p : Equiv.Perm (Fin s))
  (y z : { y // y ∉ xs }) : (OMA.A198014Work.deleteCyclePointsRestrict xs p).SameCycle y z ↔ p.SameCycle ↑y ↑z
```

- `OMA.A198014Work.deleteCyclePoints_apply_of_retained` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCyclePoints_apply_of_retained.{u_1} {α : Type u_1} [DecidableEq α] (xs : List α)
  (p : Equiv.Perm α) {y : α} (hy : y ∉ xs) (hpy : p y ∉ xs) : (OMA.A198014Work.deleteCyclePoints xs p) y = p y
```

- `OMA.A198014Work.deleteCyclePoints_skip_one` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCyclePoints_skip_one.{u_1} {α : Type u_1} [DecidableEq α] (xs : List α) (p : Equiv.Perm α) {y : α}
  (hy : y ∉ xs) (hpy : p y ∈ xs) (hppy : p (p y) ∉ xs) : (OMA.A198014Work.deleteCyclePoints xs p) y = p (p y)
```

### [`ExampleBase.lean`](lean/ExampleBase.lean)

**verified (not standalone, imports `CycleCertificate.lean`, `SmallMaps.lean`).**

- `OMA.A198014Work.cycleOne` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.cycleOne (d e : Fin 40) :
  OMA.A198014Work.patchOne.turn.SameCycle d e ↔ OMA.A198014Work.vertexOne d = OMA.A198014Work.vertexOne e
```

- `OMA.A198014Work.faceCycleOne` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.faceCycleOne (d e : Fin 40) :
  (OMA.S_oeis_a198014.face OMA.A198014Work.patchOne).SameCycle d e ↔
    OMA.A198014Work.faceOne d = OMA.A198014Work.faceOne e
```

- `OMA.A198014Work.descentOne` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.descentOne (v : Fin 17) (d : Fin 40) :
  OMA.A198014Work.allowedOne v d →
    d = OMA.A198014Work.rootOne v ∨
      OMA.A198014Work.allowedOne v (OMA.A198014Work.parentOne v d) ∧
        OMA.S_oeis_a198014.adjacent OMA.A198014Work.patchOne d (OMA.A198014Work.parentOne v d) ∧
          OMA.A198014Work.heightOne v (OMA.A198014Work.parentOne v d) < OMA.A198014Work.heightOne v d
```

- `OMA.A198014Work.connectedOne` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.connectedOne (d e : Fin 40) :
  Relation.ReflTransGen (OMA.S_oeis_a198014.adjacent OMA.A198014Work.patchOne) d e
```

- `OMA.A198014Work.biconnectedOne` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.biconnectedOne (v d e : Fin 40) (hd : ¬OMA.A198014Work.patchOne.turn.SameCycle v d)
  (he : ¬OMA.A198014Work.patchOne.turn.SameCycle v e) :
  Relation.ReflTransGen (OMA.S_oeis_a198014.avoiding OMA.A198014Work.patchOne v) d e
```

- `OMA.A198014Work.vertexOne_surj` · line 69 · verified · axioms `propext`

```lean
OMA.A198014Work.vertexOne_surj : Function.Surjective OMA.A198014Work.vertexOne
```

- `OMA.A198014Work.faceOne_surj` · line 73 · verified · axioms `propext`

```lean
OMA.A198014Work.faceOne_surj : Function.Surjective OMA.A198014Work.faceOne
```

- `OMA.A198014Work.patchOne_vertex_count` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_vertex_count : (OMA.S_oeis_a198014.orbits OMA.A198014Work.patchOne.turn).card = 16
```

- `OMA.A198014Work.patchOne_face_count` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_face_count :
  (OMA.S_oeis_a198014.orbits (OMA.S_oeis_a198014.face OMA.A198014Work.patchOne)).card = 6
```

- `OMA.A198014Work.patchOne_orbits` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_orbits :
  OMA.S_oeis_a198014.orbits (OMA.S_oeis_a198014.face OMA.A198014Work.patchOne) =
    Finset.image (fun i => {d | OMA.A198014Work.faceOne d = i}) Finset.univ
```

### [`ExampleBaseTwo.lean`](lean/ExampleBaseTwo.lean)

**verified (not standalone, imports `CycleCertificate.lean`, `SmallMapsTwo.lean`).**

- `OMA.A198014Work.cycleTwo` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.cycleTwo (d e : Fin 46) :
  OMA.A198014Work.patchTwo.turn.SameCycle d e ↔ OMA.A198014Work.vertexTwo d = OMA.A198014Work.vertexTwo e
```

- `OMA.A198014Work.faceCycleTwo` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.faceCycleTwo (d e : Fin 46) :
  (OMA.S_oeis_a198014.face OMA.A198014Work.patchTwo).SameCycle d e ↔
    OMA.A198014Work.faceTwo d = OMA.A198014Work.faceTwo e
```

- `OMA.A198014Work.descentTwo` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.descentTwo (v : Fin 19) (d : Fin 46) :
  OMA.A198014Work.allowedTwo v d →
    d = OMA.A198014Work.rootTwo v ∨
      OMA.A198014Work.allowedTwo v (OMA.A198014Work.parentTwo v d) ∧
        OMA.S_oeis_a198014.adjacent OMA.A198014Work.patchTwo d (OMA.A198014Work.parentTwo v d) ∧
          OMA.A198014Work.heightTwo v (OMA.A198014Work.parentTwo v d) < OMA.A198014Work.heightTwo v d
```

- `OMA.A198014Work.connectedTwo` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.connectedTwo (d e : Fin 46) :
  Relation.ReflTransGen (OMA.S_oeis_a198014.adjacent OMA.A198014Work.patchTwo) d e
```

- `OMA.A198014Work.biconnectedTwo` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.biconnectedTwo (v d e : Fin 46) (hd : ¬OMA.A198014Work.patchTwo.turn.SameCycle v d)
  (he : ¬OMA.A198014Work.patchTwo.turn.SameCycle v e) :
  Relation.ReflTransGen (OMA.S_oeis_a198014.avoiding OMA.A198014Work.patchTwo v) d e
```

- `OMA.A198014Work.vertexTwo_surj` · line 69 · verified · axioms `propext`

```lean
OMA.A198014Work.vertexTwo_surj : Function.Surjective OMA.A198014Work.vertexTwo
```

- `OMA.A198014Work.faceTwo_surj` · line 73 · verified · axioms `propext`

```lean
OMA.A198014Work.faceTwo_surj : Function.Surjective OMA.A198014Work.faceTwo
```

- `OMA.A198014Work.patchTwo_vertex_count` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_vertex_count : (OMA.S_oeis_a198014.orbits OMA.A198014Work.patchTwo.turn).card = 18
```

- `OMA.A198014Work.patchTwo_face_count` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_face_count :
  (OMA.S_oeis_a198014.orbits (OMA.S_oeis_a198014.face OMA.A198014Work.patchTwo)).card = 7
```

- `OMA.A198014Work.patchTwo_orbits` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_orbits :
  OMA.S_oeis_a198014.orbits (OMA.S_oeis_a198014.face OMA.A198014Work.patchTwo) =
    Finset.image (fun i => {d | OMA.A198014Work.faceTwo d = i}) Finset.univ
```

### [`ExampleCycleOnly.lean`](lean/ExampleCycleOnly.lean)

**verified (not standalone, imports `CycleCertificate.lean`, `SmallMaps.lean`).**

- `OMA.A198014Work.cycleOne` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.cycleOne (d e : Fin 40) :
  OMA.A198014Work.patchOne.turn.SameCycle d e ↔ OMA.A198014Work.vertexOne d = OMA.A198014Work.vertexOne e
```

- `OMA.A198014Work.faceCycleOne` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.faceCycleOne (d e : Fin 40) :
  (OMA.S_oeis_a198014.face OMA.A198014Work.patchOne).SameCycle d e ↔
    OMA.A198014Work.faceOne d = OMA.A198014Work.faceOne e
```

### [`ExampleCycles.lean`](lean/unverified/ExampleCycles.lean)

**unverified (not standalone, imports `CycleCertificate.lean`, `SmallMaps.lean`) — fails.**

First error

> failed to synthesize
>   Decidable (∀ (a : Fin 40), (patchOne.turn ^ cycleOneSteps a) a = cycleOneRoot (vertexOne a))
> 
> Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.

- `cycleOne` · line 11 · unverified · axioms unavailable

```lean
theorem cycleOne (d e : Fin 40) :
    (patchOne.turn).SameCycle d e ↔ vertexOne d = vertexOne e
```

- `faceCycleOne` · line 21 · unverified · axioms unavailable

```lean
theorem faceCycleOne (d e : Fin 40) :
    (face patchOne).SameCycle d e ↔ faceOne d = faceOne e
```

### [`ExampleDescent.lean`](lean/ExampleDescent.lean)

**verified (not standalone, imports `CycleCertificate.lean`, `SmallMaps.lean`).**

- `OMA.A198014Work.cycleOne` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.cycleOne (d e : Fin 40) :
  OMA.A198014Work.patchOne.turn.SameCycle d e ↔ OMA.A198014Work.vertexOne d = OMA.A198014Work.vertexOne e
```

- `OMA.A198014Work.faceCycleOne` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.faceCycleOne (d e : Fin 40) :
  (OMA.S_oeis_a198014.face OMA.A198014Work.patchOne).SameCycle d e ↔
    OMA.A198014Work.faceOne d = OMA.A198014Work.faceOne e
```

- `OMA.A198014Work.descentOne` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.descentOne (v : Fin 17) (d : Fin 40) :
  OMA.A198014Work.allowedOne v d →
    d = OMA.A198014Work.rootOne v ∨
      OMA.A198014Work.allowedOne v (OMA.A198014Work.parentOne v d) ∧
        OMA.S_oeis_a198014.adjacent OMA.A198014Work.patchOne d (OMA.A198014Work.parentOne v d) ∧
          OMA.A198014Work.heightOne v (OMA.A198014Work.parentOne v d) < OMA.A198014Work.heightOne v d
```

- `OMA.A198014Work.connectedOne` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.connectedOne (d e : Fin 40) :
  Relation.ReflTransGen (OMA.S_oeis_a198014.adjacent OMA.A198014Work.patchOne) d e
```

- `OMA.A198014Work.biconnectedOne` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.biconnectedOne (v d e : Fin 40) (hd : ¬OMA.A198014Work.patchOne.turn.SameCycle v d)
  (he : ¬OMA.A198014Work.patchOne.turn.SameCycle v e) :
  Relation.ReflTransGen (OMA.S_oeis_a198014.avoiding OMA.A198014Work.patchOne v) d e
```

### [`ExamplePrefix0.lean`](lean/ExamplePrefix0.lean)

**verified (not standalone, imports `CycleCertificate.lean`, `SmallMaps.lean`).**

- `OMA.A198014Work.cycleOne` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.cycleOne (d e : Fin 40) :
  OMA.A198014Work.patchOne.turn.SameCycle d e ↔ OMA.A198014Work.vertexOne d = OMA.A198014Work.vertexOne e
```

- `OMA.A198014Work.faceCycleOne` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.faceCycleOne (d e : Fin 40) :
  (OMA.S_oeis_a198014.face OMA.A198014Work.patchOne).SameCycle d e ↔
    OMA.A198014Work.faceOne d = OMA.A198014Work.faceOne e
```

- `OMA.A198014Work.cycleOne_fun` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.cycleOne_fun :
  OMA.A198014Work.patchOne.turn.SameCycle = fun d e => OMA.A198014Work.vertexOne d = OMA.A198014Work.vertexOne e
```

- `OMA.A198014Work.faceCycleOne_fun` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.faceCycleOne_fun :
  (OMA.S_oeis_a198014.face OMA.A198014Work.patchOne).SameCycle = fun d e =>
    OMA.A198014Work.faceOne d = OMA.A198014Work.faceOne e
```

### [`ExamplePrefix1.lean`](lean/unverified/ExamplePrefix1.lean)

**unverified (not standalone, imports `CycleCertificate.lean`, `SmallMaps.lean`) — fails.**

First error

> Type mismatch
>   cycleOne d e
> has type
>   patchOne.turn.SameCycle d e ↔ vertexOne d = vertexOne e
> but is expected to have type
>   patchOne.turn.SameCycle d e ↔ e ∈ {e | vertexOne d = vertexOne e}

- `cycleOne` · line 11 · unverified · axioms unavailable

```lean
theorem cycleOne (d e : Fin 40) :
    (patchOne.turn).SameCycle d e ↔ vertexOne d = vertexOne e
```

- `faceCycleOne` · line 23 · unverified · axioms unavailable

```lean
theorem faceCycleOne (d e : Fin 40) :
    (face patchOne).SameCycle d e ↔ faceOne d = faceOne e
```

- `cycleOne_fun` · line 33 · unverified · axioms unavailable

```lean
theorem cycleOne_fun : patchOne.turn.SameCycle =
    (fun d e => vertexOne d = vertexOne e)
```

- `faceCycleOne_fun` · line 38 · unverified · axioms unavailable

```lean
theorem faceCycleOne_fun : (face patchOne).SameCycle =
    (fun d e => faceOne d = faceOne e)
```

- `orbitOne_fun` · line 43 · unverified · axioms unavailable

```lean
theorem orbitOne_fun : orbit patchOne.turn =
    (fun d : Fin 40 => Finset.univ.filter (fun e => vertexOne d = vertexOne e))
```

- `faceOrbitOne_fun` · line 50 · unverified · axioms unavailable

```lean
theorem faceOrbitOne_fun : orbit (face patchOne) =
    (fun d : Fin 40 => Finset.univ.filter (fun e => faceOne d = faceOne e))
```

### [`ExamplePrefix2.lean`](lean/unverified/ExamplePrefix2.lean)

**unverified (not standalone, imports `CycleCertificate.lean`, `SmallMaps.lean`) — fails.**

First error

> Type mismatch
>   cycleOne d e
> has type
>   patchOne.turn.SameCycle d e ↔ vertexOne d = vertexOne e
> but is expected to have type
>   patchOne.turn.SameCycle d e ↔ e ∈ {e | vertexOne d = vertexOne e}

- `cycleOne` · line 11 · unverified · axioms unavailable

```lean
theorem cycleOne (d e : Fin 40) :
    (patchOne.turn).SameCycle d e ↔ vertexOne d = vertexOne e
```

- `faceCycleOne` · line 23 · unverified · axioms unavailable

```lean
theorem faceCycleOne (d e : Fin 40) :
    (face patchOne).SameCycle d e ↔ faceOne d = faceOne e
```

- `cycleOne_fun` · line 33 · unverified · axioms unavailable

```lean
theorem cycleOne_fun : patchOne.turn.SameCycle =
    (fun d e => vertexOne d = vertexOne e)
```

- `faceCycleOne_fun` · line 38 · unverified · axioms unavailable

```lean
theorem faceCycleOne_fun : (face patchOne).SameCycle =
    (fun d e => faceOne d = faceOne e)
```

- `orbitOne_fun` · line 43 · unverified · axioms unavailable

```lean
theorem orbitOne_fun : orbit patchOne.turn =
    (fun d : Fin 40 => Finset.univ.filter (fun e => vertexOne d = vertexOne e))
```

- `faceOrbitOne_fun` · line 50 · unverified · axioms unavailable

```lean
theorem faceOrbitOne_fun : orbit (face patchOne) =
    (fun d : Fin 40 => Finset.univ.filter (fun e => faceOne d = faceOne e))
```

- `descentOne` · line 64 · unverified · axioms unavailable

```lean
theorem descentOne : ∀ v d, allowedOne v d → d = rootOne v ∨
    (allowedOne v (parentOne v d) ∧ adjacent patchOne d (parentOne v d) ∧
      heightOne v (parentOne v d) < heightOne v d)
```

- `connectedOne` · line 71 · unverified · axioms unavailable

```lean
theorem connectedOne (d e : Fin 40) : Relation.ReflTransGen (adjacent patchOne) d e
```

- `biconnectedOne` · line 77 · unverified · axioms unavailable

```lean
theorem biconnectedOne (v d e : Fin 40)
    (hd : ¬ patchOne.turn.SameCycle v d) (he : ¬ patchOne.turn.SameCycle v e) :
    Relation.ReflTransGen (avoiding patchOne v) d e
```

### [`ExamplePrefix3.lean`](lean/unverified/ExamplePrefix3.lean)

**unverified (not standalone, imports `CycleCertificate.lean`, `SmallMaps.lean`) — fails.**

First error

> Type mismatch
>   cycleOne d e
> has type
>   patchOne.turn.SameCycle d e ↔ vertexOne d = vertexOne e
> but is expected to have type
>   patchOne.turn.SameCycle d e ↔ e ∈ {e | vertexOne d = vertexOne e}

- `cycleOne` · line 11 · unverified · axioms unavailable

```lean
theorem cycleOne (d e : Fin 40) :
    (patchOne.turn).SameCycle d e ↔ vertexOne d = vertexOne e
```

- `faceCycleOne` · line 23 · unverified · axioms unavailable

```lean
theorem faceCycleOne (d e : Fin 40) :
    (face patchOne).SameCycle d e ↔ faceOne d = faceOne e
```

- `cycleOne_fun` · line 33 · unverified · axioms unavailable

```lean
theorem cycleOne_fun : patchOne.turn.SameCycle =
    (fun d e => vertexOne d = vertexOne e)
```

- `faceCycleOne_fun` · line 38 · unverified · axioms unavailable

```lean
theorem faceCycleOne_fun : (face patchOne).SameCycle =
    (fun d e => faceOne d = faceOne e)
```

- `orbitOne_fun` · line 43 · unverified · axioms unavailable

```lean
theorem orbitOne_fun : orbit patchOne.turn =
    (fun d : Fin 40 => Finset.univ.filter (fun e => vertexOne d = vertexOne e))
```

- `faceOrbitOne_fun` · line 50 · unverified · axioms unavailable

```lean
theorem faceOrbitOne_fun : orbit (face patchOne) =
    (fun d : Fin 40 => Finset.univ.filter (fun e => faceOne d = faceOne e))
```

- `descentOne` · line 64 · unverified · axioms unavailable

```lean
theorem descentOne : ∀ v d, allowedOne v d → d = rootOne v ∨
    (allowedOne v (parentOne v d) ∧ adjacent patchOne d (parentOne v d) ∧
      heightOne v (parentOne v d) < heightOne v d)
```

- `connectedOne` · line 71 · unverified · axioms unavailable

```lean
theorem connectedOne (d e : Fin 40) : Relation.ReflTransGen (adjacent patchOne) d e
```

- `biconnectedOne` · line 77 · unverified · axioms unavailable

```lean
theorem biconnectedOne (v d e : Fin 40)
    (hd : ¬ patchOne.turn.SameCycle v d) (he : ¬ patchOne.turn.SameCycle v e) :
    Relation.ReflTransGen (avoiding patchOne v) d e
```

- `vertexOne_surj` · line 93 · unverified · axioms unavailable

```lean
theorem vertexOne_surj : Function.Surjective vertexOne
```

### [`ExamplePrefix4.lean`](lean/unverified/ExamplePrefix4.lean)

**unverified (not standalone, imports `CycleCertificate.lean`, `SmallMaps.lean`) — fails.**

First error

> Type mismatch
>   cycleOne d e
> has type
>   patchOne.turn.SameCycle d e ↔ vertexOne d = vertexOne e
> but is expected to have type
>   patchOne.turn.SameCycle d e ↔ e ∈ {e | vertexOne d = vertexOne e}

- `cycleOne` · line 11 · unverified · axioms unavailable

```lean
theorem cycleOne (d e : Fin 40) :
    (patchOne.turn).SameCycle d e ↔ vertexOne d = vertexOne e
```

- `faceCycleOne` · line 23 · unverified · axioms unavailable

```lean
theorem faceCycleOne (d e : Fin 40) :
    (face patchOne).SameCycle d e ↔ faceOne d = faceOne e
```

- `cycleOne_fun` · line 33 · unverified · axioms unavailable

```lean
theorem cycleOne_fun : patchOne.turn.SameCycle =
    (fun d e => vertexOne d = vertexOne e)
```

- `faceCycleOne_fun` · line 38 · unverified · axioms unavailable

```lean
theorem faceCycleOne_fun : (face patchOne).SameCycle =
    (fun d e => faceOne d = faceOne e)
```

- `orbitOne_fun` · line 43 · unverified · axioms unavailable

```lean
theorem orbitOne_fun : orbit patchOne.turn =
    (fun d : Fin 40 => Finset.univ.filter (fun e => vertexOne d = vertexOne e))
```

- `faceOrbitOne_fun` · line 50 · unverified · axioms unavailable

```lean
theorem faceOrbitOne_fun : orbit (face patchOne) =
    (fun d : Fin 40 => Finset.univ.filter (fun e => faceOne d = faceOne e))
```

- `descentOne` · line 64 · unverified · axioms unavailable

```lean
theorem descentOne : ∀ v d, allowedOne v d → d = rootOne v ∨
    (allowedOne v (parentOne v d) ∧ adjacent patchOne d (parentOne v d) ∧
      heightOne v (parentOne v d) < heightOne v d)
```

- `connectedOne` · line 71 · unverified · axioms unavailable

```lean
theorem connectedOne (d e : Fin 40) : Relation.ReflTransGen (adjacent patchOne) d e
```

- `biconnectedOne` · line 77 · unverified · axioms unavailable

```lean
theorem biconnectedOne (v d e : Fin 40)
    (hd : ¬ patchOne.turn.SameCycle v d) (he : ¬ patchOne.turn.SameCycle v e) :
    Relation.ReflTransGen (avoiding patchOne v) d e
```

- `vertexOne_surj` · line 93 · unverified · axioms unavailable

```lean
theorem vertexOne_surj : Function.Surjective vertexOne
```

- `faceOne_surj` · line 97 · unverified · axioms unavailable

```lean
theorem faceOne_surj : Function.Surjective faceOne
```

### [`ExamplePrefix5.lean`](lean/unverified/ExamplePrefix5.lean)

**unverified (not standalone, imports `CycleCertificate.lean`, `SmallMaps.lean`) — fails.**

First error

> Type mismatch
>   cycleOne d e
> has type
>   patchOne.turn.SameCycle d e ↔ vertexOne d = vertexOne e
> but is expected to have type
>   patchOne.turn.SameCycle d e ↔ e ∈ {e | vertexOne d = vertexOne e}

- `cycleOne` · line 11 · unverified · axioms unavailable

```lean
theorem cycleOne (d e : Fin 40) :
    (patchOne.turn).SameCycle d e ↔ vertexOne d = vertexOne e
```

- `faceCycleOne` · line 23 · unverified · axioms unavailable

```lean
theorem faceCycleOne (d e : Fin 40) :
    (face patchOne).SameCycle d e ↔ faceOne d = faceOne e
```

- `cycleOne_fun` · line 33 · unverified · axioms unavailable

```lean
theorem cycleOne_fun : patchOne.turn.SameCycle =
    (fun d e => vertexOne d = vertexOne e)
```

- `faceCycleOne_fun` · line 38 · unverified · axioms unavailable

```lean
theorem faceCycleOne_fun : (face patchOne).SameCycle =
    (fun d e => faceOne d = faceOne e)
```

- `orbitOne_fun` · line 43 · unverified · axioms unavailable

```lean
theorem orbitOne_fun : orbit patchOne.turn =
    (fun d : Fin 40 => Finset.univ.filter (fun e => vertexOne d = vertexOne e))
```

- `faceOrbitOne_fun` · line 50 · unverified · axioms unavailable

```lean
theorem faceOrbitOne_fun : orbit (face patchOne) =
    (fun d : Fin 40 => Finset.univ.filter (fun e => faceOne d = faceOne e))
```

- `descentOne` · line 64 · unverified · axioms unavailable

```lean
theorem descentOne : ∀ v d, allowedOne v d → d = rootOne v ∨
    (allowedOne v (parentOne v d) ∧ adjacent patchOne d (parentOne v d) ∧
      heightOne v (parentOne v d) < heightOne v d)
```

- `connectedOne` · line 71 · unverified · axioms unavailable

```lean
theorem connectedOne (d e : Fin 40) : Relation.ReflTransGen (adjacent patchOne) d e
```

- `biconnectedOne` · line 77 · unverified · axioms unavailable

```lean
theorem biconnectedOne (v d e : Fin 40)
    (hd : ¬ patchOne.turn.SameCycle v d) (he : ¬ patchOne.turn.SameCycle v e) :
    Relation.ReflTransGen (avoiding patchOne v) d e
```

- `vertexOne_surj` · line 93 · unverified · axioms unavailable

```lean
theorem vertexOne_surj : Function.Surjective vertexOne
```

- `faceOne_surj` · line 97 · unverified · axioms unavailable

```lean
theorem faceOne_surj : Function.Surjective faceOne
```

- `patchOne_vertex_count` · line 101 · unverified · axioms unavailable

```lean
theorem patchOne_vertex_count : (orbits patchOne.turn).card = 16
```

- `patchOne_face_count` · line 104 · unverified · axioms unavailable

```lean
theorem patchOne_face_count : (orbits (face patchOne)).card = 6
```

### [`ExampleProperties.lean`](lean/ExampleProperties.lean)

**verified (not standalone, imports `ExampleBase.lean`).**

- `OMA.A198014Work.orbitOne` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbitOne (d : Fin 40) :
  OMA.S_oeis_a198014.orbit OMA.A198014Work.patchOne.turn d =
    {e | OMA.A198014Work.vertexOne e = OMA.A198014Work.vertexOne d}
```

- `OMA.A198014Work.faceOrbitOne` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.faceOrbitOne (d : Fin 40) :
  OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face OMA.A198014Work.patchOne) d =
    {e | OMA.A198014Work.faceOne e = OMA.A198014Work.faceOne d}
```

- `OMA.A198014Work.outsideOne` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.outsideOne : OMA.S_oeis_a198014.outside OMA.A198014Work.patchOne = {e | OMA.A198014Work.faceOne e = 0}
```

- `OMA.A198014Work.degreeOne` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.degreeOne (d : Fin 40) :
  OMA.S_oeis_a198014.degree OMA.A198014Work.patchOne d =
    {e | OMA.A198014Work.vertexOne e = OMA.A198014Work.vertexOne d}.card
```

- `OMA.A198014Work.insideOne` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.insideOne :
  OMA.S_oeis_a198014.inside OMA.A198014Work.patchOne =
    (Finset.image (fun i => {d | OMA.A198014Work.faceOne d = i}) Finset.univ).erase {d | OMA.A198014Work.faceOne d = 0}
```

- `OMA.A198014Work.patchOne_vertices` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_vertices : 3 ≤ (OMA.S_oeis_a198014.orbits OMA.A198014Work.patchOne.turn).card
```

- `OMA.A198014Work.patchOne_euler` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_euler :
  (OMA.S_oeis_a198014.orbits OMA.A198014Work.patchOne.turn).card +
      (OMA.S_oeis_a198014.orbits (OMA.S_oeis_a198014.face OMA.A198014Work.patchOne)).card =
    OMA.A198014Work.patchOne.size / 2 + 2
```

- `OMA.A198014Work.patchOne_face_simple` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_face_simple (d e : Fin OMA.A198014Work.patchOne.size) :
  (OMA.S_oeis_a198014.face OMA.A198014Work.patchOne).SameCycle d e → OMA.A198014Work.patchOne.turn.SameCycle d e → d = e
```

- `OMA.A198014Work.patchOne_degrees` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_degrees (d : Fin OMA.A198014Work.patchOne.size) :
  OMA.S_oeis_a198014.degree OMA.A198014Work.patchOne d = 3 ∨
    OMA.S_oeis_a198014.degree OMA.A198014Work.patchOne d = 2 ∧
      ∃ e ∈ OMA.S_oeis_a198014.outside OMA.A198014Work.patchOne, OMA.A198014Work.patchOne.turn.SameCycle d e
```

- `OMA.A198014Work.patchOne_face_sizes` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_face_sizes (F : Finset (Fin OMA.A198014Work.patchOne.size)) :
  F ∈ OMA.S_oeis_a198014.inside OMA.A198014Work.patchOne → F.card = 5 ∨ F.card = 6
```

- `OMA.A198014Work.patchOne_pentagons` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_pentagons : {F ∈ OMA.S_oeis_a198014.inside OMA.A198014Work.patchOne | F.card = 5}.card = 3
```

- `OMA.A198014Work.patchOne_rim` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_rim :
  ∃ d ∈ OMA.S_oeis_a198014.outside OMA.A198014Work.patchOne,
    ∃ F ∈ OMA.S_oeis_a198014.inside OMA.A198014Work.patchOne, F.card = 5 ∧ OMA.A198014Work.patchOne.flip d ∈ F
```

- `OMA.A198014Work.patchOne_boundary` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_boundary :
  ∃ d ∈ OMA.S_oeis_a198014.outside OMA.A198014Work.patchOne,
    OMA.S_oeis_a198014.boundaryWord OMA.A198014Work.patchOne d = OMA.S_oeis_a198014.boundary 1 ∨
      OMA.S_oeis_a198014.boundaryWord OMA.A198014Work.patchOne d = (OMA.S_oeis_a198014.boundary 1).reverse
```

- `OMA.A198014Work.isPatchOne` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.isPatchOne : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary 1) OMA.A198014Work.patchOne
```

### [`ExamplePropertiesTwo.lean`](lean/ExamplePropertiesTwo.lean)

**verified (not standalone, imports `ExampleBaseTwo.lean`).**

- `OMA.A198014Work.orbitTwo` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbitTwo (d : Fin 46) :
  OMA.S_oeis_a198014.orbit OMA.A198014Work.patchTwo.turn d =
    {e | OMA.A198014Work.vertexTwo e = OMA.A198014Work.vertexTwo d}
```

- `OMA.A198014Work.faceOrbitTwo` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.faceOrbitTwo (d : Fin 46) :
  OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face OMA.A198014Work.patchTwo) d =
    {e | OMA.A198014Work.faceTwo e = OMA.A198014Work.faceTwo d}
```

- `OMA.A198014Work.outsideTwo` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.outsideTwo : OMA.S_oeis_a198014.outside OMA.A198014Work.patchTwo = {e | OMA.A198014Work.faceTwo e = 0}
```

- `OMA.A198014Work.degreeTwo` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.degreeTwo (d : Fin 46) :
  OMA.S_oeis_a198014.degree OMA.A198014Work.patchTwo d =
    {e | OMA.A198014Work.vertexTwo e = OMA.A198014Work.vertexTwo d}.card
```

- `OMA.A198014Work.insideTwo` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.insideTwo :
  OMA.S_oeis_a198014.inside OMA.A198014Work.patchTwo =
    (Finset.image (fun i => {d | OMA.A198014Work.faceTwo d = i}) Finset.univ).erase {d | OMA.A198014Work.faceTwo d = 0}
```

- `OMA.A198014Work.patchTwo_vertices` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_vertices : 3 ≤ (OMA.S_oeis_a198014.orbits OMA.A198014Work.patchTwo.turn).card
```

- `OMA.A198014Work.patchTwo_euler` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_euler :
  (OMA.S_oeis_a198014.orbits OMA.A198014Work.patchTwo.turn).card +
      (OMA.S_oeis_a198014.orbits (OMA.S_oeis_a198014.face OMA.A198014Work.patchTwo)).card =
    OMA.A198014Work.patchTwo.size / 2 + 2
```

- `OMA.A198014Work.patchTwo_face_simple` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_face_simple (d e : Fin OMA.A198014Work.patchTwo.size) :
  (OMA.S_oeis_a198014.face OMA.A198014Work.patchTwo).SameCycle d e → OMA.A198014Work.patchTwo.turn.SameCycle d e → d = e
```

- `OMA.A198014Work.patchTwo_degrees` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_degrees (d : Fin OMA.A198014Work.patchTwo.size) :
  OMA.S_oeis_a198014.degree OMA.A198014Work.patchTwo d = 3 ∨
    OMA.S_oeis_a198014.degree OMA.A198014Work.patchTwo d = 2 ∧
      ∃ e ∈ OMA.S_oeis_a198014.outside OMA.A198014Work.patchTwo, OMA.A198014Work.patchTwo.turn.SameCycle d e
```

- `OMA.A198014Work.patchTwo_face_sizes` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_face_sizes (F : Finset (Fin OMA.A198014Work.patchTwo.size)) :
  F ∈ OMA.S_oeis_a198014.inside OMA.A198014Work.patchTwo → F.card = 5 ∨ F.card = 6
```

- `OMA.A198014Work.patchTwo_pentagons` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_pentagons : {F ∈ OMA.S_oeis_a198014.inside OMA.A198014Work.patchTwo | F.card = 5}.card = 3
```

- `OMA.A198014Work.patchTwo_rim` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_rim :
  ∃ d ∈ OMA.S_oeis_a198014.outside OMA.A198014Work.patchTwo,
    ∃ F ∈ OMA.S_oeis_a198014.inside OMA.A198014Work.patchTwo, F.card = 5 ∧ OMA.A198014Work.patchTwo.flip d ∈ F
```

- `OMA.A198014Work.patchTwo_boundary` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_boundary :
  ∃ d ∈ OMA.S_oeis_a198014.outside OMA.A198014Work.patchTwo,
    OMA.S_oeis_a198014.boundaryWord OMA.A198014Work.patchTwo d = OMA.S_oeis_a198014.boundary 1 ∨
      OMA.S_oeis_a198014.boundaryWord OMA.A198014Work.patchTwo d = (OMA.S_oeis_a198014.boundary 1).reverse
```

- `OMA.A198014Work.isPatchTwo` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.isPatchTwo : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary 1) OMA.A198014Work.patchTwo
```

### [`ExampleStats.lean`](lean/unverified/ExampleStats.lean)

**unverified (not standalone, imports `CycleCertificate.lean`, `SmallMaps.lean`) — fails.**

First error

> Type mismatch
>   cycleOne d e
> has type
>   patchOne.turn.SameCycle d e ↔ vertexOne d = vertexOne e
> but is expected to have type
>   patchOne.turn.SameCycle d e ↔ e ∈ {e | vertexOne d = vertexOne e}

- `cycleOne` · line 11 · unverified · axioms unavailable

```lean
theorem cycleOne (d e : Fin 40) :
    (patchOne.turn).SameCycle d e ↔ vertexOne d = vertexOne e
```

- `faceCycleOne` · line 23 · unverified · axioms unavailable

```lean
theorem faceCycleOne (d e : Fin 40) :
    (face patchOne).SameCycle d e ↔ faceOne d = faceOne e
```

- `cycleOne_fun` · line 33 · unverified · axioms unavailable

```lean
theorem cycleOne_fun : patchOne.turn.SameCycle =
    (fun d e => vertexOne d = vertexOne e)
```

- `faceCycleOne_fun` · line 38 · unverified · axioms unavailable

```lean
theorem faceCycleOne_fun : (face patchOne).SameCycle =
    (fun d e => faceOne d = faceOne e)
```

- `orbitOne_fun` · line 43 · unverified · axioms unavailable

```lean
theorem orbitOne_fun : orbit patchOne.turn =
    (fun d : Fin 40 => Finset.univ.filter (fun e => vertexOne d = vertexOne e))
```

- `faceOrbitOne_fun` · line 50 · unverified · axioms unavailable

```lean
theorem faceOrbitOne_fun : orbit (face patchOne) =
    (fun d : Fin 40 => Finset.univ.filter (fun e => faceOne d = faceOne e))
```

- `descentOne` · line 64 · unverified · axioms unavailable

```lean
theorem descentOne : ∀ v d, allowedOne v d → d = rootOne v ∨
    (allowedOne v (parentOne v d) ∧ adjacent patchOne d (parentOne v d) ∧
      heightOne v (parentOne v d) < heightOne v d)
```

- `connectedOne` · line 71 · unverified · axioms unavailable

```lean
theorem connectedOne (d e : Fin 40) : Relation.ReflTransGen (adjacent patchOne) d e
```

- `biconnectedOne` · line 77 · unverified · axioms unavailable

```lean
theorem biconnectedOne (v d e : Fin 40)
    (hd : ¬ patchOne.turn.SameCycle v d) (he : ¬ patchOne.turn.SameCycle v e) :
    Relation.ReflTransGen (avoiding patchOne v) d e
```

- `patchOne_vertices` · line 93 · unverified · axioms unavailable

```lean
theorem patchOne_vertices : 3 ≤ (orbits patchOne.turn).card
```

### [`Examples.lean`](lean/unverified/Examples.lean)

**unverified (not standalone, imports `CycleCertificate.lean`, `SmallMaps.lean`) — fails.**

First error

> Type mismatch
>   cycleOne d e
> has type
>   patchOne.turn.SameCycle d e ↔ vertexOne d = vertexOne e
> but is expected to have type
>   patchOne.turn.SameCycle d e ↔ e ∈ {e | vertexOne d = vertexOne e}

- `cycleOne` · line 11 · unverified · axioms unavailable

```lean
theorem cycleOne (d e : Fin 40) :
    (patchOne.turn).SameCycle d e ↔ vertexOne d = vertexOne e
```

- `faceCycleOne` · line 23 · unverified · axioms unavailable

```lean
theorem faceCycleOne (d e : Fin 40) :
    (face patchOne).SameCycle d e ↔ faceOne d = faceOne e
```

- `cycleOne_fun` · line 33 · unverified · axioms unavailable

```lean
theorem cycleOne_fun : patchOne.turn.SameCycle =
    (fun d e => vertexOne d = vertexOne e)
```

- `faceCycleOne_fun` · line 38 · unverified · axioms unavailable

```lean
theorem faceCycleOne_fun : (face patchOne).SameCycle =
    (fun d e => faceOne d = faceOne e)
```

- `orbitOne_fun` · line 43 · unverified · axioms unavailable

```lean
theorem orbitOne_fun : orbit patchOne.turn =
    (fun d : Fin 40 => Finset.univ.filter (fun e => vertexOne d = vertexOne e))
```

- `faceOrbitOne_fun` · line 50 · unverified · axioms unavailable

```lean
theorem faceOrbitOne_fun : orbit (face patchOne) =
    (fun d : Fin 40 => Finset.univ.filter (fun e => faceOne d = faceOne e))
```

- `descentOne` · line 64 · unverified · axioms unavailable

```lean
theorem descentOne : ∀ v d, allowedOne v d → d = rootOne v ∨
    (allowedOne v (parentOne v d) ∧ adjacent patchOne d (parentOne v d) ∧
      heightOne v (parentOne v d) < heightOne v d)
```

- `connectedOne` · line 71 · unverified · axioms unavailable

```lean
theorem connectedOne (d e : Fin 40) : Relation.ReflTransGen (adjacent patchOne) d e
```

- `biconnectedOne` · line 77 · unverified · axioms unavailable

```lean
theorem biconnectedOne (v d e : Fin 40)
    (hd : ¬ patchOne.turn.SameCycle v d) (he : ¬ patchOne.turn.SameCycle v e) :
    Relation.ReflTransGen (avoiding patchOne v) d e
```

- `vertexOne_surj` · line 93 · unverified · axioms unavailable

```lean
theorem vertexOne_surj : Function.Surjective vertexOne
```

- `faceOne_surj` · line 97 · unverified · axioms unavailable

```lean
theorem faceOne_surj : Function.Surjective faceOne
```

- `patchOne_vertex_count` · line 101 · unverified · axioms unavailable

```lean
theorem patchOne_vertex_count : (orbits patchOne.turn).card = 16
```

- `patchOne_face_count` · line 104 · unverified · axioms unavailable

```lean
theorem patchOne_face_count : (orbits (face patchOne)).card = 6
```

- `patchOne_orbits` · line 107 · unverified · axioms unavailable

```lean
theorem patchOne_orbits : orbits (face patchOne) =
    Finset.univ.image (fun i : Fin 6 => Finset.univ.filter (fun d => faceOne d = i))
```

- `patchOne_vertices` · line 111 · unverified · axioms unavailable

```lean
theorem patchOne_vertices : 3 ≤ (orbits patchOne.turn).card
```

- `patchOne_euler` · line 115 · unverified · axioms unavailable

```lean
theorem patchOne_euler : (orbits patchOne.turn).card + (orbits (face patchOne)).card =
    patchOne.size / 2 + 2
```

- `patchOne_face_simple` · line 120 · unverified · axioms unavailable

```lean
theorem patchOne_face_simple : ∀ d e, (face patchOne).SameCycle d e →
    patchOne.turn.SameCycle d e → d = e
```

- `patchOne_degrees` · line 126 · unverified · axioms unavailable

```lean
theorem patchOne_degrees : ∀ d, degree patchOne d = 3 ∨
    (degree patchOne d = 2 ∧ ∃ e ∈ outside patchOne, patchOne.turn.SameCycle d e)
```

- `patchOne_face_sizes` · line 133 · unverified · axioms unavailable

```lean
theorem patchOne_face_sizes : ∀ F ∈ inside patchOne, F.card = 5 ∨ F.card = 6
```

- `patchOne_pentagons` · line 139 · unverified · axioms unavailable

```lean
theorem patchOne_pentagons : ((inside patchOne).filter (fun F => F.card = 5)).card = 3
```

- `patchOne_rim` · line 145 · unverified · axioms unavailable

```lean
theorem patchOne_rim : ∃ d ∈ outside patchOne, ∃ F ∈ inside patchOne,
    F.card = 5 ∧ patchOne.flip d ∈ F
```

- `patchOne_boundary` · line 152 · unverified · axioms unavailable

```lean
theorem patchOne_boundary : ∃ d ∈ outside patchOne,
    boundaryWord patchOne d = boundary 1 ∨ boundaryWord patchOne d = (boundary 1).reverse
```

- `isPatchOne` · line 159 · unverified · axioms unavailable

```lean
theorem isPatchOne : IsPatch (boundary 1) patchOne
```

### [`FaceGeometry.lean`](lean/FaceGeometry.lean)

**verified (not standalone, imports `LocalGeometry.lean`).**

- `OMA.A198014Work.degree_one_of_turn_fixed` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.degree_one_of_turn_fixed {M : OMA.S_oeis_a198014.MapData} {d : Fin M.size} (hd : M.turn d = d) :
  OMA.S_oeis_a198014.degree M d = 1
```

- `OMA.A198014Work.turn_ne_self` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.turn_ne_self {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M)
  (d : Fin M.size) : M.turn d ≠ d
```

- `OMA.A198014Work.edge_faces_distinct` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.edge_faces_distinct {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M)
  (d : Fin M.size) : ¬(OMA.S_oeis_a198014.face M).SameCycle d (M.flip d)
```

- `OMA.A198014Work.opposite_exterior_face_inside` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.opposite_exterior_face_inside {M : OMA.S_oeis_a198014.MapData} {w : List ℕ}
  (h : OMA.S_oeis_a198014.IsPatch w M) {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a198014.outside M) :
  OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.flip d) ∈ OMA.S_oeis_a198014.inside M
```

- `OMA.A198014Work.outer_chain_inner_face_bound` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.outer_chain_inner_face_bound {M : OMA.S_oeis_a198014.MapData} {w : List ℕ}
  (h : OMA.S_oeis_a198014.IsPatch w M) {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a198014.outside M) (k : ℕ)
  (hk : k < (OMA.S_oeis_a198014.outside M).card)
  (hdeg : ∀ (j : ℕ), 0 < j → j ≤ k → OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ j) d) = 2) :
  k + 1 ≤ (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.flip d)).card
```

- `OMA.A198014Work.outer_degree_two_chain_le_five` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.outer_degree_two_chain_le_five {M : OMA.S_oeis_a198014.MapData} {w : List ℕ}
  (h : OMA.S_oeis_a198014.IsPatch w M) {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a198014.outside M) (k : ℕ)
  (hk : k < (OMA.S_oeis_a198014.outside M).card)
  (hdeg : ∀ (j : ℕ), 0 < j → j ≤ k → OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ j) d) = 2) : k ≤ 5
```

### [`FilterDebug.lean`](lean/FilterDebug.lean)

**verified.**

No named theorems or lemmas found.

### [`InvolutionCount.lean`](lean/InvolutionCount.lean)

**verified.**

- `OMA.A198014Work.flipGroup_cases` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.flipGroup_cases (g : OMA.A198014Work.flipGroup) : g = 1 ∨ g = OMA.A198014Work.flipSwap
```

- `OMA.A198014Work.involution_orbitRel` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.involution_orbitRel.{u_1} {α : Type u_1} (f : α → α) (hf : Function.Involutive f) (a b : α) :
  (MulAction.orbitRel OMA.A198014Work.flipGroup α) a b ↔ (OMA.A198014Work.involutionSetoid f hf) a b
```

- `OMA.A198014Work.involution_quotient_count` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.involution_quotient_count.{u_1} {α : Type u_1} [Finite α] (f : α → α) (hf : Function.Involutive f) :
  Nat.card α + Nat.card { a // f a = a } = 2 * Nat.card (Quotient (OMA.A198014Work.involutionSetoid f hf))
```

### [`Isomorphism.lean`](lean/Isomorphism.lean)

**verified (not standalone, imports `Rigidity.lean`).**

- `OMA.A198014Work.commuting_inverse` · line 5 · verified · axioms `Quot.sound`

```lean
OMA.A198014Work.commuting_inverse.{u_1, u_2} {α : Type u_1} {β : Type u_2} (r : Equiv.Perm α) (s : Equiv.Perm β)
  (h : α → β) (hh : ∀ (d : α), h (r d) = s (h d)) (d : α) : h ((Equiv.symm r) d) = (Equiv.symm s) (h d)
```

- `OMA.A198014Work.inverse_commuting` · line 11 · verified · axioms `Quot.sound`

```lean
OMA.A198014Work.inverse_commuting.{u_1, u_2} {α : Type u_1} {β : Type u_2} (r : Equiv.Perm α) (s : Equiv.Perm β)
  (h : α ≃ β) (hh : ∀ (d : α), h (r d) = s (h d)) (d : β) : h.symm (s d) = r (h.symm d)
```

- `OMA.A198014Work.face_cycle_preserving` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.face_cycle_preserving {M N : OMA.S_oeis_a198014.MapData} (h : Fin M.size → Fin N.size)
  (hf : ∀ (d : Fin M.size), h (M.flip d) = N.flip (h d)) (ht : ∀ (d : Fin M.size), h (M.turn d) = N.turn (h d))
  {d e : Fin M.size} (he : (OMA.S_oeis_a198014.face M).SameCycle d e) :
  (OMA.S_oeis_a198014.face N).SameCycle (h d) (h e)
```

- `OMA.A198014Work.face_cycle_reversing` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.face_cycle_reversing {M N : OMA.S_oeis_a198014.MapData} (h : Fin M.size → Fin N.size)
  (hMf : ∀ (d : Fin M.size), M.flip (M.flip d) = d) (hf : ∀ (d : Fin M.size), h (M.flip d) = N.flip (h d))
  (ht : ∀ (d : Fin M.size), h (M.turn d) = (Equiv.symm N.turn) (h d)) {d e : Fin M.size}
  (he : (OMA.S_oeis_a198014.face M).SameCycle d e) : (OMA.S_oeis_a198014.face N).SameCycle (N.flip (h d)) (N.flip (h e))
```

- `OMA.A198014Work.isomorphic_refl` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.isomorphic_refl (M : OMA.S_oeis_a198014.MapData) : OMA.S_oeis_a198014.Isomorphic M M
```

- `OMA.A198014Work.isomorphic_trans` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.isomorphic_trans {M N P : OMA.S_oeis_a198014.MapData} (hNf : ∀ (d : Fin N.size), N.flip (N.flip d) = d)
  (hPf : ∀ (d : Fin P.size), P.flip (P.flip d) = d) (hMN : OMA.S_oeis_a198014.Isomorphic M N)
  (hNP : OMA.S_oeis_a198014.Isomorphic N P) : OMA.S_oeis_a198014.Isomorphic M P
```

- `OMA.A198014Work.isomorphic_symm` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.isomorphic_symm {M N : OMA.S_oeis_a198014.MapData} (hNf : ∀ (d : Fin N.size), N.flip (N.flip d) = d)
  (h : OMA.S_oeis_a198014.Isomorphic M N) : OMA.S_oeis_a198014.Isomorphic N M
```

- `OMA.A198014Work.patch_isomorphic_equivalence` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patch_isomorphic_equivalence (w : List ℕ) : Equivalence fun P Q => OMA.S_oeis_a198014.Isomorphic ↑P ↑Q
```

### [`LocalGeometry.lean`](lean/LocalGeometry.lean)

**verified (not standalone, imports `Structure.lean`).**

- `OMA.A198014Work.orbit_isCycleOn` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbit_isCycleOn {k : ℕ} (r : Equiv.Perm (Fin k)) (a : Fin k) :
  r.IsCycleOn ↑(OMA.S_oeis_a198014.orbit r a)
```

- `OMA.A198014Work.pow_orbit_card` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.pow_orbit_card {k : ℕ} (r : Equiv.Perm (Fin k)) (a : Fin k) :
  (r ^ (OMA.S_oeis_a198014.orbit r a).card) a = a
```

- `OMA.A198014Work.pow_eq_self_iff_degree_dvd` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.pow_eq_self_iff_degree_dvd (M : OMA.S_oeis_a198014.MapData) (d : Fin M.size) (j : ℕ) :
  (M.turn ^ j) d = d ↔ OMA.S_oeis_a198014.degree M d ∣ j
```

- `OMA.A198014Work.turn_sq_of_degree_two` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.turn_sq_of_degree_two {M : OMA.S_oeis_a198014.MapData} {d : Fin M.size}
  (hd : OMA.S_oeis_a198014.degree M d = 2) : M.turn (M.turn d) = d
```

- `OMA.A198014Work.turn_inverse_of_degree_two` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.turn_inverse_of_degree_two {M : OMA.S_oeis_a198014.MapData} {d : Fin M.size}
  (hd : OMA.S_oeis_a198014.degree M d = 2) : (Equiv.symm M.turn) d = M.turn d
```

- `OMA.A198014Work.inner_face_step_at_degree_two` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.inner_face_step_at_degree_two {M : OMA.S_oeis_a198014.MapData}
  (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d) {d : Fin M.size} (hd : OMA.S_oeis_a198014.degree M d = 2) :
  (OMA.S_oeis_a198014.face M) (M.flip d) = M.flip ((Equiv.symm (OMA.S_oeis_a198014.face M)) d)
```

- `OMA.A198014Work.inner_face_sameCycle_at_degree_two` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.inner_face_sameCycle_at_degree_two {M : OMA.S_oeis_a198014.MapData}
  (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d) {d : Fin M.size} (hd : OMA.S_oeis_a198014.degree M d = 2) :
  (OMA.S_oeis_a198014.face M).SameCycle (M.flip d) (M.flip ((Equiv.symm (OMA.S_oeis_a198014.face M)) d))
```

- `OMA.A198014Work.orbit_pow_injective` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbit_pow_injective {k : ℕ} (r : Equiv.Perm (Fin k)) (a : Fin k) :
  Function.Injective fun i => (r ^ ↑i) a
```

- `OMA.A198014Work.reverse_boundary_chain` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.reverse_boundary_chain {M : OMA.S_oeis_a198014.MapData} (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d)
  (d : Fin M.size) (k : ℕ)
  (hd : ∀ (j : ℕ), 0 < j → j ≤ k → OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ j) d) = 2) :
  (OMA.S_oeis_a198014.face M ^ k) (M.flip ((OMA.S_oeis_a198014.face M ^ k) d)) = M.flip d
```

- `OMA.A198014Work.same_inner_face_along_boundary_chain` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.same_inner_face_along_boundary_chain {M : OMA.S_oeis_a198014.MapData}
  (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d) (d : Fin M.size) (k : ℕ)
  (hd : ∀ (j : ℕ), 0 < j → j ≤ k → OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ j) d) = 2) :
  (OMA.S_oeis_a198014.face M).SameCycle (M.flip d) (M.flip ((OMA.S_oeis_a198014.face M ^ k) d))
```

### [`Mirror.lean`](lean/Mirror.lean)

**verified (not standalone, imports `CanonicalRoot.lean`).**

- `OMA.A198014Work.orbit_inverse` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbit_inverse {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
  OMA.S_oeis_a198014.orbit (Equiv.symm r) d = OMA.S_oeis_a198014.orbit r d
```

- `OMA.A198014Work.orbits_inverse` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbits_inverse {k : ℕ} (r : Equiv.Perm (Fin k)) :
  OMA.S_oeis_a198014.orbits (Equiv.symm r) = OMA.S_oeis_a198014.orbits r
```

- `OMA.A198014Work.orbits_image_of_commuting` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbits_image_of_commuting {k l : ℕ} (r : Equiv.Perm (Fin k)) (s : Equiv.Perm (Fin l))
  (h : Fin k ≃ Fin l) (hh : ∀ (d : Fin k), h (r d) = s (h d)) :
  OMA.S_oeis_a198014.orbits s = Finset.image (fun F => Finset.image (⇑h) F) (OMA.S_oeis_a198014.orbits r)
```

- `OMA.A198014Work.mirror_face_commute` · line 35 · verified · axioms `Quot.sound`

```lean
OMA.A198014Work.mirror_face_commute {M : OMA.S_oeis_a198014.MapData} (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d)
  (d : Fin M.size) :
  M.turn ((OMA.S_oeis_a198014.face (OMA.A198014Work.mirror M)) d) = (Equiv.symm (OMA.S_oeis_a198014.face M)) (M.turn d)
```

- `OMA.A198014Work.mirror_face_cycle` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.mirror_face_cycle {M : OMA.S_oeis_a198014.MapData} (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d)
  (d e : Fin M.size) :
  (OMA.S_oeis_a198014.face (OMA.A198014Work.mirror M)).SameCycle d e ↔
    (OMA.S_oeis_a198014.face M).SameCycle (M.turn d) (M.turn e)
```

- `OMA.A198014Work.mirror_orbits` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.mirror_orbits {M : OMA.S_oeis_a198014.MapData} (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d) :
  OMA.S_oeis_a198014.orbits (OMA.S_oeis_a198014.face (OMA.A198014Work.mirror M)) =
    Finset.image (fun F => Finset.image (⇑(Equiv.symm M.turn)) F)
      (OMA.S_oeis_a198014.orbits (OMA.S_oeis_a198014.face M))
```

- `OMA.A198014Work.mirror_outside_mem` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.mirror_outside_mem {M : OMA.S_oeis_a198014.MapData} (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d)
  (d : Fin M.size) : d ∈ OMA.S_oeis_a198014.outside (OMA.A198014Work.mirror M) ↔ M.turn d ∈ OMA.S_oeis_a198014.outside M
```

- `OMA.A198014Work.mirror_outside` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.mirror_outside {M : OMA.S_oeis_a198014.MapData} (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d) :
  OMA.S_oeis_a198014.outside (OMA.A198014Work.mirror M) =
    Finset.image (⇑(Equiv.symm M.turn)) (OMA.S_oeis_a198014.outside M)
```

- `OMA.A198014Work.mirror_inside` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.mirror_inside {M : OMA.S_oeis_a198014.MapData} (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d) :
  OMA.S_oeis_a198014.inside (OMA.A198014Work.mirror M) =
    Finset.image (fun F => Finset.image (⇑(Equiv.symm M.turn)) F) (OMA.S_oeis_a198014.inside M)
```

- `OMA.A198014Work.mirror_degree` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.mirror_degree (M : OMA.S_oeis_a198014.MapData) (d : Fin M.size) :
  OMA.S_oeis_a198014.degree (OMA.A198014Work.mirror M) d = OMA.S_oeis_a198014.degree M d
```

- `OMA.A198014Work.degree_sameCycle` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.degree_sameCycle {M : OMA.S_oeis_a198014.MapData} {d e : Fin M.size} (h : M.turn.SameCycle d e) :
  OMA.S_oeis_a198014.degree M d = OMA.S_oeis_a198014.degree M e
```

- `OMA.A198014Work.mirror_boundaryWord` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.mirror_boundaryWord {M : OMA.S_oeis_a198014.MapData} (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d)
  {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a198014.outside M) :
  OMA.S_oeis_a198014.boundaryWord (OMA.A198014Work.mirror M)
      ((Equiv.symm M.turn) ((OMA.S_oeis_a198014.face M ^ ((OMA.S_oeis_a198014.outside M).card - 1)) d)) =
    (OMA.S_oeis_a198014.boundaryWord M d).reverse
```

- `OMA.A198014Work.orbit_family_closed` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbit_family_closed {k : ℕ} (r : Equiv.Perm (Fin k)) {F : Finset (Fin k)}
  (hF : F ∈ OMA.S_oeis_a198014.orbits r) {d : Fin k} (hd : d ∈ F) : r d ∈ F
```

- `OMA.A198014Work.mirror_isPatch` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.mirror_isPatch {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M) :
  OMA.S_oeis_a198014.IsPatch w (OMA.A198014Work.mirror M)
```

- `OMA.A198014Work.mirror_mirror` · line 192 · verified · axioms `Quot.sound`

```lean
OMA.A198014Work.mirror_mirror {M : OMA.S_oeis_a198014.MapData} (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d) :
  OMA.A198014Work.mirror (OMA.A198014Work.mirror M) = M
```

- `OMA.A198014Work.mirror_isomorphic` · line 198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.mirror_isomorphic (M : OMA.S_oeis_a198014.MapData) :
  OMA.S_oeis_a198014.Isomorphic M (OMA.A198014Work.mirror M)
```

### [`MirrorCanonical.lean`](lean/MirrorCanonical.lean)

**verified (not standalone, imports `Chirality.lean`, `ReflectionRigidity.lean`).**

- `OMA.A198014Work.reverse_index_sum` · line 6 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.reverse_index_sum (n i : ℕ) (hi : i < 6 * n + 7) :
  (i + (6 * n + 6 - (4 * n + 4 + i) % (6 * n + 7))) % (6 * n + 7) = 2 * n + 2
```

- `OMA.A198014Work.mirror_canonical_start` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.mirror_canonical_start {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (hw : OMA.S_oeis_a198014.boundaryWord M d = OMA.S_oeis_a198014.boundary n) :
  (Equiv.symm M.turn) ((OMA.S_oeis_a198014.face M ^ (2 * n + 2)) d) ∈
      OMA.S_oeis_a198014.outside (OMA.A198014Work.mirror M) ∧
    OMA.S_oeis_a198014.boundaryWord (OMA.A198014Work.mirror M)
        ((Equiv.symm M.turn) ((OMA.S_oeis_a198014.face M ^ (2 * n + 2)) d)) =
      OMA.S_oeis_a198014.boundary n
```

- `OMA.A198014Work.reversing_canonical_image` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.reversing_canonical_image {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (hM : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) (h : Equiv.Perm (Fin M.size))
  (hf : ∀ (x : Fin M.size), h (M.flip x) = M.flip (h x))
  (ht : ∀ (x : Fin M.size), h (M.turn x) = (Equiv.symm M.turn) (h x))
  (hr : (OMA.S_oeis_a198014.face M).SameCycle (M.flip (h M.root)) M.root) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (hw : OMA.S_oeis_a198014.boundaryWord M d = OMA.S_oeis_a198014.boundary n) :
  M.turn (h d) = (OMA.S_oeis_a198014.face M ^ (2 * n + 2)) d
```

- `OMA.A198014Work.reversing_boundary_step` · line 65 · verified · axioms `Quot.sound`

```lean
OMA.A198014Work.reversing_boundary_step {M : OMA.S_oeis_a198014.MapData} (h : Equiv.Perm (Fin M.size))
  (hf : ∀ (x : Fin M.size), M.flip (M.flip x) = x) (hflip : ∀ (x : Fin M.size), h (M.flip x) = M.flip (h x))
  (ht : ∀ (x : Fin M.size), h (M.turn x) = (Equiv.symm M.turn) (h x)) (d : Fin M.size) :
  M.turn (h ((OMA.S_oeis_a198014.face M) d)) = (Equiv.symm (OMA.S_oeis_a198014.face M)) (M.turn (h d))
```

- `OMA.A198014Work.reversing_fixed_boundary_vertex` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.reversing_fixed_boundary_vertex {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (hM : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) (h : Equiv.Perm (Fin M.size))
  (hf : ∀ (x : Fin M.size), h (M.flip x) = M.flip (h x))
  (ht : ∀ (x : Fin M.size), h (M.turn x) = (Equiv.symm M.turn) (h x))
  (hr : (OMA.S_oeis_a198014.face M).SameCycle (M.flip (h M.root)) M.root) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (hw : OMA.S_oeis_a198014.boundaryWord M d = OMA.S_oeis_a198014.boundary n) :
  M.turn (h ((OMA.S_oeis_a198014.face M ^ (n + 1)) d)) = (OMA.S_oeis_a198014.face M ^ (n + 1)) d
```

### [`NoChords.lean`](lean/NoChords.lean)

**verified (not standalone, imports `BoundaryPattern.lean`, `ChordGeometry.lean`).**

- `OMA.A198014Work.patch_no_chord` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patch_no_chord {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d e : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (he : e ∈ OMA.S_oeis_a198014.outside M)
  (hd3 : OMA.S_oeis_a198014.degree M d = 3) (he3 : OMA.S_oeis_a198014.degree M e = 3) : M.flip (M.turn d) ≠ M.turn e
```

- `OMA.A198014Work.spoke_endpoint_on_boundary` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.spoke_endpoint_on_boundary {M : OMA.S_oeis_a198014.MapData} {w : List ℕ}
  (h : OMA.S_oeis_a198014.IsPatch w M) {d e : Fin M.size} (hd : d ∈ OMA.S_oeis_a198014.outside M)
  (he : e ∈ OMA.S_oeis_a198014.outside M) (hd3 : OMA.S_oeis_a198014.degree M d = 3)
  (hv : M.turn.SameCycle e (M.flip (M.turn d))) : OMA.S_oeis_a198014.degree M e = 3 ∧ M.flip (M.turn d) = M.turn e
```

- `OMA.A198014Work.patch_spoke_ends_interior` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patch_spoke_ends_interior {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (hd3 : OMA.S_oeis_a198014.degree M d = 3) (e : Fin M.size) :
  e ∈ OMA.S_oeis_a198014.outside M → ¬M.turn.SameCycle (M.flip (M.turn d)) e
```

### [`OrientationFinite.lean`](lean/OrientationFinite.lean)

**verified (not standalone, imports `CountReduction.lean`).**

- `OMA.A198014Work.finite_of_finite_involution_quotient` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.finite_of_finite_involution_quotient.{u_1} {α : Type u_1} (f : α → α) (hf : Function.Involutive f)
  [Finite (Quotient (OMA.A198014Work.involutionSetoid f hf))] : Finite α
```

- `OMA.A198014Work.oriented_finite_iff` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.oriented_finite_iff (w : List ℕ) :
  Finite (OMA.A198014Work.OrientedClasses w) ↔ Finite (OMA.S_oeis_a198014.Classes w)
```

### [`Oriented.lean`](lean/Oriented.lean)

**verified (not standalone, imports `Mirror.lean`).**

- `OMA.A198014Work.OrientedIso.toIso` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.OrientedIso.toIso {M N : OMA.S_oeis_a198014.MapData} (h : OMA.A198014Work.OrientedIso M N) :
  OMA.S_oeis_a198014.Isomorphic M N
```

- `OMA.A198014Work.OrientedIso.refl` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.OrientedIso.refl (M : OMA.S_oeis_a198014.MapData) : OMA.A198014Work.OrientedIso M M
```

- `OMA.A198014Work.OrientedIso.symm` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.OrientedIso.symm {M N : OMA.S_oeis_a198014.MapData} (h : OMA.A198014Work.OrientedIso M N) :
  OMA.A198014Work.OrientedIso N M
```

- `OMA.A198014Work.OrientedIso.trans` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.OrientedIso.trans {M N P : OMA.S_oeis_a198014.MapData} (h : OMA.A198014Work.OrientedIso M N)
  (k : OMA.A198014Work.OrientedIso N P) : OMA.A198014Work.OrientedIso M P
```

- `OMA.A198014Work.negative_face_iff` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.negative_face_iff {N : OMA.S_oeis_a198014.MapData} (hf : ∀ (d : Fin N.size), N.flip (N.flip d) = d)
  (d : Fin N.size) :
  (OMA.S_oeis_a198014.face N).SameCycle (N.flip d) N.root ↔
    (OMA.S_oeis_a198014.face (OMA.A198014Work.mirror N)).SameCycle d (OMA.A198014Work.mirror N).root
```

- `OMA.A198014Work.isomorphic_iff_oriented_or_mirror` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.isomorphic_iff_oriented_or_mirror {M N : OMA.S_oeis_a198014.MapData}
  (hf : ∀ (d : Fin N.size), N.flip (N.flip d) = d) :
  OMA.S_oeis_a198014.Isomorphic M N ↔
    OMA.A198014Work.OrientedIso M N ∨ OMA.A198014Work.OrientedIso M (OMA.A198014Work.mirror N)
```

- `OMA.A198014Work.OrientedIso.mirror` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.OrientedIso.mirror {M N : OMA.S_oeis_a198014.MapData} (hfN : ∀ (d : Fin N.size), N.flip (N.flip d) = d)
  (h : OMA.A198014Work.OrientedIso M N) :
  OMA.A198014Work.OrientedIso (OMA.A198014Work.mirror M) (OMA.A198014Work.mirror N)
```

- `OMA.A198014Work.patchMirror_involutive` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchMirror_involutive (w : List ℕ) : Function.Involutive OMA.A198014Work.patchMirror
```

- `OMA.A198014Work.reflectClass_involutive` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.reflectClass_involutive (w : List ℕ) : Function.Involutive (OMA.A198014Work.reflectClass w)
```

- `OMA.A198014Work.forgetOrientation_reflect` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.forgetOrientation_reflect (w : List ℕ) (c : OMA.A198014Work.OrientedClasses w) :
  OMA.A198014Work.forgetOrientation w (OMA.A198014Work.reflectClass w c) = OMA.A198014Work.forgetOrientation w c
```

### [`Pentagonal.lean`](lean/Pentagonal.lean)

**verified (not standalone, imports `Quadrilateral.lean`).**

- `OMA.A198014Work.sixValid_insert` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.sixValid_insert (a b c d e i : ℕ) (hb : 0 < b) (he : 0 < e) (hi : i < a) :
  OMA.A198014Work.sixValid (a - 1 - i) b c d (e - 1) (i + 1) ↔ a = c + d ∧ b + c = e + i
```

- `OMA.A198014Work.sixValid_end` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.sixValid_end (a b c d e : ℕ) (hb : 0 < b) (he : 0 < e) :
  OMA.A198014Work.sixValid 0 (b - 1) c d (e - 1) a ↔ a = c + d ∧ b = d + e
```

- `OMA.A198014Work.fiveWays_formula` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.fiveWays_formula (a b c d e : ℕ) (hb : 0 < b) (he : 0 < e) :
  OMA.A198014Work.fiveWays a b c d e = if a = c + d ∧ b ≤ d + e ∧ e ≤ b + c then 1 else 0
```

- `OMA.A198014Work.fiveValid_rotate` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.fiveValid_rotate (a b c d e : ℕ) :
  OMA.A198014Work.fiveValid a b c d e ↔ OMA.A198014Work.fiveValid b c d e a
```

- `OMA.A198014Work.fiveValid_peel` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.fiveValid_peel (a b c d e : ℕ) (hb : 0 < b) (he : 0 < e) :
  (if OMA.A198014Work.fiveValid a b c d e then 1 else 0) =
    (if OMA.A198014Work.fiveValid (a + 1) (b - 1) c d (e - 1) then 1 else 0) + OMA.A198014Work.fiveWays a b c d e
```

- `OMA.A198014Work.fiveValid_stalled` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.fiveValid_stalled (a b c d e : ℕ) (hm : ¬OMA.A198014Work.fiveMoves a b c d e) :
  OMA.A198014Work.fiveValid a b c d e ↔ a + b + c + d + e = 0
```

- `OMA.A198014Work.FiveRecurrence.rotate` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.FiveRecurrence.rotate {Q : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (self : OMA.A198014Work.FiveRecurrence Q)
  (a b c d e : ℕ) : Q a b c d e = Q b c d e a
```

- `OMA.A198014Work.FiveRecurrence.stalled` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.FiveRecurrence.stalled {Q : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (self : OMA.A198014Work.FiveRecurrence Q)
  (a b c d e : ℕ) : ¬OMA.A198014Work.fiveMoves a b c d e → Q a b c d e = if a + b + c + d + e = 0 then 1 else 0
```

- `OMA.A198014Work.FiveRecurrence.peel` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.FiveRecurrence.peel {Q : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (self : OMA.A198014Work.FiveRecurrence Q)
  (a b c d e : ℕ) : 0 < b → 0 < e → Q a b c d e = Q (a + 1) (b - 1) c d (e - 1) + OMA.A198014Work.fiveWays a b c d e
```

- `OMA.A198014Work.FiveRecurrence.formula` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.FiveRecurrence.formula {Q : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.FiveRecurrence Q)
  (a b c d e : ℕ) : Q a b c d e = if OMA.A198014Work.fiveValid a b c d e then 1 else 0
```

### [`QuadDebug.lean`](lean/unverified/QuadDebug.lean)

**unverified — fails.**

First error

> omega could not prove the goal:
> a possible counterexample may satisfy the constraints
>   j ≥ 0
>   h ≥ 0
>   h - j ≥ 0
>   h ≥ 0
>   g ≥ 0
>   g - h ≤ -1
>   f ≥ 0
>   e ≥ 0
>   e - f ≥ 0
>   e - f - j ≥ 1
>   e - f + h - j ≥ 1
> where
>  e := ↑a
>  f := ↑c
>  g := ↑i
>  h := ↑(b - d)
>  j := ↑(a - (c + d))

- `pentWays_zero` · line 11 · unverified · axioms unavailable

```lean
theorem pentWays_zero {a b c d : ℕ} (h : a < c) : pentWays a b c d = 0
```

- `pentWays_shell` · line 14 · unverified · axioms unavailable

```lean
theorem pentWays_shell (a b d : ℕ) (ha : a ≤ b+1) (hd : d ≤ b) :
    pentWays (a+1) (b+2) (b+2) (d+2) +
      pentWays (b+1) (b+2) (d+1) (a+2) +
      pentWays (b+1) (d+1) (a+1) (b+2) +
      pentWays d (a+1) (b+1) (b+2) = a+d+3
```

- `pentWays_count` · line 29 · unverified · axioms unavailable

```lean
theorem pentWays_count (a b c d : ℕ) (hb : 0<b) (hd : 0<d) :
    pentWays a b c d =
      ((Finset.range a).filter (fun i => fiveValid (a-1-i) b c (d-1) (i+1))).card +
        if fiveValid 0 (b-1) c (d-1) a then 1 else 0
```

### [`Quadrilateral.lean`](lean/Quadrilateral.lean)

**verified.**

- `OMA.A198014Work.pentWays_zero` · line 11 · verified · axioms `propext`

```lean
OMA.A198014Work.pentWays_zero {a b c d : ℕ} (h : a < c) : OMA.A198014Work.pentWays a b c d = 0
```

- `OMA.A198014Work.pentWays_shell` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.pentWays_shell (a b d : ℕ) (ha : a ≤ b + 1) (hd : d ≤ b) :
  OMA.A198014Work.pentWays (a + 1) (b + 2) (b + 2) (d + 2) + OMA.A198014Work.pentWays (b + 1) (b + 2) (d + 1) (a + 2) +
        OMA.A198014Work.pentWays (b + 1) (d + 1) (a + 1) (b + 2) +
      OMA.A198014Work.pentWays d (a + 1) (b + 1) (b + 2) =
    a + d + 3
```

- `OMA.A198014Work.pentWays_count` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.pentWays_count (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d) :
  OMA.A198014Work.pentWays a b c d =
    {i ∈ Finset.range a | OMA.A198014Work.fiveValid (a - 1 - i) b c (d - 1) (i + 1)}.card +
      if OMA.A198014Work.fiveValid 0 (b - 1) c (d - 1) a then 1 else 0
```

- `OMA.A198014Work.QuadRecurrence.rotate` · line 55 · verified · axioms none

```lean
OMA.A198014Work.QuadRecurrence.rotate {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (self : OMA.A198014Work.QuadRecurrence Q) (a b c d : ℕ) :
  Q a b c d = Q b c d a
```

- `OMA.A198014Work.QuadRecurrence.reflect` · line 56 · verified · axioms none

```lean
OMA.A198014Work.QuadRecurrence.reflect {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (self : OMA.A198014Work.QuadRecurrence Q) (a b c d : ℕ) :
  Q a b c d = Q d c b a
```

- `OMA.A198014Work.QuadRecurrence.zero` · line 57 · verified · axioms none

```lean
OMA.A198014Work.QuadRecurrence.zero {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (self : OMA.A198014Work.QuadRecurrence Q) (b c : ℕ) :
  Q 0 b c 0 = 0
```

- `OMA.A198014Work.QuadRecurrence.peel` · line 58 · verified · axioms none

```lean
OMA.A198014Work.QuadRecurrence.peel {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (self : OMA.A198014Work.QuadRecurrence Q) (a b c d : ℕ) :
  0 < b → 0 < d → Q a b c d = Q (a + 1) (b - 1) c (d - 1) + OMA.A198014Work.pentWays a b c d
```

- `OMA.A198014Work.QuadRecurrence.peel1` · line 65 · verified · axioms none

```lean
OMA.A198014Work.QuadRecurrence.peel1 {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (a b c d : ℕ)
  (ha : 0 < a) (hc : 0 < c) : Q a b c d = Q (a - 1) (b + 1) (c - 1) d + OMA.A198014Work.pentWays b c d a
```

- `OMA.A198014Work.QuadRecurrence.peel2` · line 70 · verified · axioms none

```lean
OMA.A198014Work.QuadRecurrence.peel2 {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (a b c d : ℕ)
  (hb : 0 < b) (hd : 0 < d) : Q a b c d = Q a (b - 1) (c + 1) (d - 1) + OMA.A198014Work.pentWays c d a b
```

- `OMA.A198014Work.QuadRecurrence.peel3` · line 75 · verified · axioms none

```lean
OMA.A198014Work.QuadRecurrence.peel3 {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (a b c d : ℕ)
  (ha : 0 < a) (hc : 0 < c) : Q a b c d = Q (a - 1) b (c - 1) (d + 1) + OMA.A198014Work.pentWays d a b c
```

- `OMA.A198014Work.QuadRecurrence.shell` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.shell {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (a b d : ℕ)
  (ha : a ≤ b + 1) (hd : d ≤ b) : Q (a + 1) (b + 2) (b + 2) (d + 2) = Q a (b + 1) (b + 1) (d + 1) + (a + d + 3)
```

- `OMA.A198014Work.QuadRecurrence.shrink_long_of_pos` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.shrink_long_of_pos {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q)
  (a b d : ℕ) (ha : a ≤ b) (hd : d + 1 ≤ b) : Q a (b + 1) (b + 1) (d + 1) = Q a b b (d + 1)
```

- `OMA.A198014Work.QuadRecurrence.shrink_long` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.shrink_long {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (a b d : ℕ)
  (ha : a ≤ b) (hd : d ≤ b) : Q a (b + 1) (b + 1) d = Q a b b d
```

- `OMA.A198014Work.QuadRecurrence.long_eq_max` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.long_eq_max {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (a d L : ℕ)
  (ha : a ≤ L) (hd : d ≤ L) : Q a L L d = Q a (max a d) (max a d) d
```

- `OMA.A198014Work.QuadRecurrence.edge_step` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.edge_step {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (d : ℕ) :
  Q 0 (d + 3) (d + 3) (d + 3) = Q 0 d d d + (d + 3)
```

- `OMA.A198014Work.QuadRecurrence.edge_one` · line 137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.edge_one {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) : Q 0 1 1 1 = 1
```

- `OMA.A198014Work.QuadRecurrence.edge_two` · line 143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.edge_two {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) : Q 0 2 2 2 = 2
```

- `OMA.A198014Work.QuadRecurrence.edge_formula` · line 150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.edge_formula {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (d : ℕ) :
  Q 0 d d d = (d + 1) * (d + 2) / 6
```

- `OMA.A198014Work.QuadRecurrence.unit_square` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.unit_square {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) :
  Q 1 1 1 1 = 2
```

- `OMA.A198014Work.QuadRecurrence.equal_long_formula_le` · line 170 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.equal_long_formula_le {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q)
  (a d L : ℕ) (had : a ≤ d) (hdL : d ≤ L) : Q a L L d = (a ^ 2 + 4 * a * d + d ^ 2 + 3 * a + 3 * d + 2) / 6
```

- `OMA.A198014Work.QuadRecurrence.equal_long_formula` · line 193 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.equal_long_formula {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q)
  (a d L : ℕ) (ha : a ≤ L) (hd : d ≤ L) : Q a L L d = (a ^ 2 + 4 * a * d + d ^ 2 + 3 * a + 3 * d + 2) / 6
```

- `OMA.A198014Work.QuadRecurrence.first_side_formula` · line 201 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.first_side_formula {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q)
  (a d L : ℕ) (hd : 0 < d) (hL : a + d ≤ L) :
  Q a (L + 1) L d = ((a + 1) ^ 2 + 4 * (a + 1) * (d - 1) + (d - 1) ^ 2 + 3 * (a + 1) + 3 * (d - 1) + 2) / 6
```

- `OMA.A198014Work.QuadRecurrence.second_corner_formula` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.second_corner_formula {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q)
  (n : ℕ) (hn : 0 < n) : Q 0 (n - 1) n n = n * (n + 1) / 6
```

- `OMA.A198014Work.QuadRecurrence.third_corner_formula` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.third_corner_formula {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q)
  (n : ℕ) (hn : 0 < n) : Q 0 (n - 1) n (n - 1) = (n - 1) * n / 6
```

### [`ReflectionArithmetic.lean`](lean/ReflectionArithmetic.lean)

**verified (not standalone, imports `Algebra.lean`).**

- `OMA.A198014Work.reflectedCount_even` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.reflectedCount_even (n : ℕ) (h : n % 2 = 0) :
  OMA.A198014Work.reflectedCount n = n + (n + 1) / 3 + 2 * n / 3
```

- `OMA.A198014Work.reflectedCount_odd` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.reflectedCount_odd (n : ℕ) (h : n % 2 = 1) :
  OMA.A198014Work.reflectedCount n = (n + 1) / 2 + (n + 1) / 3 + (n + 3) / 6
```

- `OMA.A198014Work.instFiniteReflectionCode` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.instFiniteReflectionCode (n : ℕ) : Finite (OMA.A198014Work.ReflectionCode n)
```

- `OMA.A198014Work.card_ReflectionCode` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.card_ReflectionCode (n : ℕ) :
  Nat.card (OMA.A198014Work.ReflectionCode n) = OMA.A198014Work.reflectedCount n
```

- `OMA.A198014Work.predicted_double` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.predicted_double (n : ℕ) :
  2 * OMA.A198014Work.predicted n = OMA.A198014Work.markedCount n + OMA.A198014Work.reflectedCount n
```

### [`ReflectionBoundary.lean`](lean/ReflectionBoundary.lean)

**verified (not standalone, imports `MirrorCanonical.lean`).**

- `OMA.A198014Work.reflection_index_unique` · line 5 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.reflection_index_unique (n i : ℕ) (hi : i < 6 * n + 7) (hh : (i + i) % (6 * n + 7) = 2 * n + 2) :
  i = n + 1
```

- `OMA.A198014Work.reversing_fixed_boundary_vertex_unique` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.reversing_fixed_boundary_vertex_unique {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (hM : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) (h : Equiv.Perm (Fin M.size))
  (hf : ∀ (x : Fin M.size), h (M.flip x) = M.flip (h x))
  (ht : ∀ (x : Fin M.size), h (M.turn x) = (Equiv.symm M.turn) (h x))
  (hr : (OMA.S_oeis_a198014.face M).SameCycle (M.flip (h M.root)) M.root) {d e : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (hw : OMA.S_oeis_a198014.boundaryWord M d = OMA.S_oeis_a198014.boundary n)
  (he : e ∈ OMA.S_oeis_a198014.outside M) (hefix : M.turn (h e) = e) : e = (OMA.S_oeis_a198014.face M ^ (n + 1)) d
```

- `OMA.A198014Work.axis_vertex_degree` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.axis_vertex_degree {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (hM : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (hw : OMA.S_oeis_a198014.boundaryWord M d = OMA.S_oeis_a198014.boundary n) :
  OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ (n + 1)) d) = if n % 2 = 1 then 3 else 2
```

- `OMA.A198014Work.reversing_fixed_boundary_edge` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.reversing_fixed_boundary_edge {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (hM : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) (h : Equiv.Perm (Fin M.size))
  (hf : ∀ (x : Fin M.size), h (M.flip x) = M.flip (h x))
  (ht : ∀ (x : Fin M.size), h (M.turn x) = (Equiv.symm M.turn) (h x))
  (hr : (OMA.S_oeis_a198014.face M).SameCycle (M.flip (h M.root)) M.root) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (hw : OMA.S_oeis_a198014.boundaryWord M d = OMA.S_oeis_a198014.boundary n) :
  h ((OMA.S_oeis_a198014.face M ^ (4 * n + 4)) d) = M.flip ((OMA.S_oeis_a198014.face M ^ (4 * n + 4)) d)
```

### [`ReflectionRigidity.lean`](lean/ReflectionRigidity.lean)

**verified (not standalone, imports `OrientationFinite.lean`).**

- `OMA.A198014Work.reversing_automorphism_involutive` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.reversing_automorphism_involutive {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (hM : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) (h : Equiv.Perm (Fin M.size))
  (hf : ∀ (d : Fin M.size), h (M.flip d) = M.flip (h d))
  (ht : ∀ (d : Fin M.size), h (M.turn d) = (Equiv.symm M.turn) (h d))
  (hr : (OMA.S_oeis_a198014.face M).SameCycle (M.flip (h M.root)) M.root) : Function.Involutive ⇑h
```

- `OMA.A198014Work.reversing_automorphism_unique` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.reversing_automorphism_unique {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (hM : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) (h g : Equiv.Perm (Fin M.size))
  (hf : ∀ (d : Fin M.size), h (M.flip d) = M.flip (h d))
  (ht : ∀ (d : Fin M.size), h (M.turn d) = (Equiv.symm M.turn) (h d))
  (hr : (OMA.S_oeis_a198014.face M).SameCycle (M.flip (h M.root)) M.root)
  (gf : ∀ (d : Fin M.size), g (M.flip d) = M.flip (g d))
  (gt : ∀ (d : Fin M.size), g (M.turn d) = (Equiv.symm M.turn) (g d))
  (gr : (OMA.S_oeis_a198014.face M).SameCycle (M.flip (g M.root)) M.root) : h = g
```

### [`Rigidity.lean`](lean/Rigidity.lean)

**verified (not standalone, imports `Definitions.lean`).**

- `OMA.A198014Work.commuting_nat_pow` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.commuting_nat_pow.{u_1, u_2} {α : Type u_1} {β : Type u_2} (r : Equiv.Perm α) (s : Equiv.Perm β)
  (h : α → β) (hh : ∀ (d : α), h (r d) = s (h d)) (n : ℕ) (d : α) : h ((r ^ n) d) = (s ^ n) (h d)
```

- `OMA.A198014Work.commuting_sameCycle` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.commuting_sameCycle.{u_1, u_2} {α : Type u_1} {β : Type u_2} [Finite α] (r : Equiv.Perm α)
  (s : Equiv.Perm β) (h : α → β) (hh : ∀ (d : α), h (r d) = s (h d)) {d e : α} (hc : r.SameCycle d e) :
  s.SameCycle (h d) (h e)
```

- `OMA.A198014Work.map_ext_of_connected` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.map_ext_of_connected.{u_1} {M : OMA.S_oeis_a198014.MapData} {β : Type u_1} (f g : Fin M.size → β)
  (r : Equiv.Perm β) (s : β → β) (hfturn : ∀ (d : Fin M.size), f (M.turn d) = r (f d))
  (hgturn : ∀ (d : Fin M.size), g (M.turn d) = r (g d)) (hfflip : ∀ (d : Fin M.size), f (M.flip d) = s (f d))
  (hgflip : ∀ (d : Fin M.size), g (M.flip d) = s (g d))
  (hc : ∀ (d e : Fin M.size), Relation.ReflTransGen (OMA.S_oeis_a198014.adjacent M) d e) (d : Fin M.size)
  (hd : f d = g d) : f = g
```

- `OMA.A198014Work.oriented_map_ext` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.oriented_map_ext {w : List ℕ} {M N : OMA.S_oeis_a198014.MapData} (hM : OMA.S_oeis_a198014.IsPatch w M)
  (f g : Fin M.size ≃ Fin N.size) (hfturn : ∀ (d : Fin M.size), f (M.turn d) = N.turn (f d))
  (hgturn : ∀ (d : Fin M.size), g (M.turn d) = N.turn (g d)) (hfflip : ∀ (d : Fin M.size), f (M.flip d) = N.flip (f d))
  (hgflip : ∀ (d : Fin M.size), g (M.flip d) = N.flip (g d)) (d : Fin M.size) (hd : f d = g d) : f = g
```

### [`RimArc.lean`](lean/RimArc.lean)

**verified (not standalone, imports `BinaryRim.lean`).**

- `OMA.A198014Work.fin56_one_add_one` · line 5 · verified · axioms `propext`

```lean
OMA.A198014Work.fin56_one_add_one {k : ℕ} [NeZero k] (hk : k = 5 ∨ k = 6) : 1 + 1 = 2
```

- `OMA.A198014Work.fin56_two_add_one` · line 8 · verified · axioms `propext`

```lean
OMA.A198014Work.fin56_two_add_one {k : ℕ} [NeZero k] (hk : k = 5 ∨ k = 6) : 2 + 1 = 3
```

- `OMA.A198014Work.orbit_pow_mod` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbit_pow_mod {s : ℕ} (r : Equiv.Perm (Fin s)) (d : Fin s) (i : ℕ) :
  (r ^ (i % (OMA.S_oeis_a198014.orbit r d).card)) d = (r ^ i) d
```

- `OMA.A198014Work.cycle_coordinate_step` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.cycle_coordinate_step {s k : ℕ} [NeZero k] (r : Equiv.Perm (Fin s)) (d : Fin s) (hk : 1 < k)
  (hc : (OMA.S_oeis_a198014.orbit r d).card = k) (i : Fin k) : (r ^ ↑(i + 1)) d = r ((r ^ ↑i) d)
```

- `OMA.A198014Work.rim_arc_coordinates` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.rim_arc_coordinates {M : OMA.S_oeis_a198014.MapData} {n k : ℕ} [NeZero k]
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hi : OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) d ∈ OMA.S_oeis_a198014.inside M)
  (hr : OMA.A198014Work.RimEdge M d) (hc : (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) d).card = k)
  (hk : k = 5 ∨ k = 6) :
  OMA.A198014Work.BinaryRimArc fun i => decide (OMA.A198014Work.RimEdge M ((OMA.S_oeis_a198014.face M ^ ↑i) d))
```

- `OMA.A198014Work.filter_orbit_image` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.filter_orbit_image {s : ℕ} (r : Equiv.Perm (Fin s)) (d : Fin s) (P : Fin s → Prop) [DecidablePred P] :
  Finset.filter P (OMA.S_oeis_a198014.orbit r d) = Finset.image (fun i => (r ^ ↑i) d) {i | P ((r ^ ↑i) d)}
```

- `OMA.A198014Work.inner_face_rim_arc` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.inner_face_rim_arc {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hi : OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) d ∈ OMA.S_oeis_a198014.inside M)
  (hr : OMA.A198014Work.RimEdge M d) :
  ∃ s,
    Finset.filter (OMA.A198014Work.RimEdge M) (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) d) =
        {s, (OMA.S_oeis_a198014.face M) s} ∨
      Finset.filter (OMA.A198014Work.RimEdge M) (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) d) =
        {s, (OMA.S_oeis_a198014.face M) s, (OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) s)}
```

### [`RimCard.lean`](lean/RimCard.lean)

**verified (not standalone, imports `RimArc.lean`).**

- `OMA.A198014Work.fin56_arc_card` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.fin56_arc_card {k : ℕ} [NeZero k] (hk : k = 5 ∨ k = 6) (b : Fin k → Bool)
  (hb : OMA.A198014Work.BinaryRimArc b) : {i | b i = true}.card = 2 ∨ {i | b i = true}.card = 3
```

- `OMA.A198014Work.inner_face_rim_card` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.inner_face_rim_card {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hi : OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) d ∈ OMA.S_oeis_a198014.inside M)
  (hr : OMA.A198014Work.RimEdge M d) :
  (Finset.filter (OMA.A198014Work.RimEdge M) (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) d)).card = 2 ∨
    (Finset.filter (OMA.A198014Work.RimEdge M) (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) d)).card = 3
```

### [`RimCounting.lean`](lean/RimCounting.lean)

**verified (not standalone, imports `BoundaryCorners.lean`).**

- `OMA.A198014Work.inner_face_eq_of_mem` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.inner_face_eq_of_mem {M : OMA.S_oeis_a198014.MapData} {F : Finset (Fin M.size)}
  (hF : F ∈ OMA.S_oeis_a198014.inside M) {d : Fin M.size} (hd : d ∈ F) :
  OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) d = F
```

- `OMA.A198014Work.inner_face_rim_card_cases` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.inner_face_rim_card_cases {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {F : Finset (Fin M.size)}
  (hF : F ∈ OMA.S_oeis_a198014.inside M) :
  (Finset.filter (OMA.A198014Work.RimEdge M) F).card = 0 ∨
    (Finset.filter (OMA.A198014Work.RimEdge M) F).card = 2 ∨ (Finset.filter (OMA.A198014Work.RimEdge M) F).card = 3
```

- `OMA.A198014Work.rim_union` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.rim_union {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M) :
  ((OMA.S_oeis_a198014.inside M).biUnion fun F => Finset.filter (OMA.A198014Work.RimEdge M) F) =
    Finset.image (⇑M.flip) (OMA.S_oeis_a198014.outside M)
```

- `OMA.A198014Work.sum_rim_card` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.sum_rim_card {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M) :
  ∑ F ∈ OMA.S_oeis_a198014.inside M, (Finset.filter (OMA.A198014Work.RimEdge M) F).card =
    (OMA.S_oeis_a198014.outside M).card
```

- `OMA.A198014Work.exists_corner_of_three_rim` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.exists_corner_of_three_rim {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {F : Finset (Fin M.size)}
  (hF : F ∈ OMA.S_oeis_a198014.inside M) (h3 : (Finset.filter (OMA.A198014Work.RimEdge M) F).card = 3) :
  ∃ e ∈ OMA.A198014Work.boundaryCorners M, OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.flip e) = F
```

- `OMA.A198014Work.three_rim_faces_le_three` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.three_rim_faces_le_three {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) :
  (OMA.A198014Work.threeRimFaces M).card ≤ 3
```

- `OMA.A198014Work.hexagons_rim_lower_bound` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.hexagons_rim_lower_bound {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) :
  3 * n ≤ OMA.A198014Work.hexagons M + 1
```

### [`RimExact.lean`](lean/RimExact.lean)

**verified (not standalone, imports `RimCounting.lean`).**

- `OMA.A198014Work.outside_pow_ne` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.outside_pow_ne {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) {j : ℕ} (hj : 0 < j) (hjL : j < 6 * n + 7) :
  (OMA.S_oeis_a198014.face M ^ j) d ≠ d
```

- `OMA.A198014Work.corner_face_edges` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_face_edges {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {e : Fin M.size}
  (he : e ∈ OMA.A198014Work.boundaryCorners M) :
  Finset.filter (OMA.A198014Work.RimEdge M) (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.flip e)) =
    {M.flip ((OMA.S_oeis_a198014.face M) e), M.flip e, M.flip ((Equiv.symm (OMA.S_oeis_a198014.face M)) e)}
```

- `OMA.A198014Work.corner_face_unique` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_face_unique {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {e g : Fin M.size}
  (he : e ∈ OMA.A198014Work.boundaryCorners M) (hg : g ∈ OMA.A198014Work.boundaryCorners M)
  (hF :
    OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.flip e) =
      OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.flip g)) :
  e = g
```

- `OMA.A198014Work.corner_face_three` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_face_three {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {e : Fin M.size}
  (he : e ∈ OMA.A198014Work.boundaryCorners M) :
  OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.flip e) ∈ OMA.A198014Work.threeRimFaces M
```

- `OMA.A198014Work.three_rim_faces_card` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.three_rim_faces_card {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) :
  (OMA.A198014Work.threeRimFaces M).card = 3
```

- `OMA.A198014Work.rim_faces_card` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.rim_faces_card {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) :
  (OMA.A198014Work.rimFaces M).card = 3 * n + 2
```

- `OMA.A198014Work.rim_faces_hexagon_bound` · line 137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.rim_faces_hexagon_bound {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) :
  (OMA.A198014Work.rimFaces M).card ≤ OMA.A198014Work.hexagons M + 3
```

### [`RimGeometry.lean`](lean/RimGeometry.lean)

**verified (not standalone, imports `BoundaryEdges.lean`).**

- `OMA.A198014Work.rim_onBoundary` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.rim_onBoundary {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M)
  {d : Fin M.size} (hd : OMA.A198014Work.RimEdge M d) : OMA.A198014Work.OnBoundary M d
```

- `OMA.A198014Work.rim_no_single_gap` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.rim_no_single_gap {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hi : OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) d ∈ OMA.S_oeis_a198014.inside M)
  (hp : OMA.A198014Work.RimEdge M ((Equiv.symm (OMA.S_oeis_a198014.face M)) d))
  (hs : OMA.A198014Work.RimEdge M ((OMA.S_oeis_a198014.face M) d)) : OMA.A198014Work.RimEdge M d
```

- `OMA.A198014Work.rim_no_single_edge` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.rim_no_single_edge {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hd : OMA.A198014Work.RimEdge M d) :
  OMA.A198014Work.RimEdge M ((Equiv.symm (OMA.S_oeis_a198014.face M)) d) ∨
    OMA.A198014Work.RimEdge M ((OMA.S_oeis_a198014.face M) d)
```

- `OMA.A198014Work.consecutive_rim_edges` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.consecutive_rim_edges {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M)
  {d : Fin M.size} (hd : OMA.A198014Work.RimEdge M d) (he : OMA.A198014Work.RimEdge M ((OMA.S_oeis_a198014.face M) d)) :
  OMA.S_oeis_a198014.degree M (M.flip d) = 2 ∧
    (OMA.S_oeis_a198014.face M) (M.flip ((OMA.S_oeis_a198014.face M) d)) = M.flip d
```

- `OMA.A198014Work.rim_no_four` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.rim_no_four {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) (d : Fin M.size)
  (h0 : OMA.A198014Work.RimEdge M d) (h1 : OMA.A198014Work.RimEdge M ((OMA.S_oeis_a198014.face M) d))
  (h2 : OMA.A198014Work.RimEdge M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d))) :
  ¬OMA.A198014Work.RimEdge M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)))
```

### [`RowArithmetic.lean`](lean/RowArithmetic.lean)

**verified.**

- `OMA.A198014Work.quadValue_symm` · line 6 · verified · axioms `propext`

```lean
OMA.A198014Work.quadValue_symm (a d : ℕ) : OMA.A198014Work.quadValue a d = OMA.A198014Work.quadValue d a
```

- `OMA.A198014Work.quadValue_succ` · line 11 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.quadValue_succ (a d : ℕ) :
  OMA.A198014Work.quadValue (a + 1) (d + 1) = OMA.A198014Work.quadValue a d + a + d + 2
```

- `OMA.A198014Work.rowSum_step` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.rowSum_step (n : ℕ) :
  OMA.A198014Work.rowSum (n + 2) =
    OMA.A198014Work.rowSum n + (n + 1) * (n + 2) + 2 * OMA.A198014Work.quadValue 0 (n + 2)
```

- `OMA.A198014Work.predictedRow_step` · line 41 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.predictedRow_step (n : ℕ) :
  OMA.A198014Work.predictedRow (n + 2) =
    OMA.A198014Work.predictedRow n + (n + 1) * (n + 2) + 2 * OMA.A198014Work.quadValue 0 (n + 2)
```

- `OMA.A198014Work.rowSum_formula` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.rowSum_formula (n : ℕ) : OMA.A198014Work.rowSum n = (2 * (n + 1) ^ 3 + 2) / 9
```

- `OMA.A198014Work.marked_arithmetic` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.marked_arithmetic (n : ℕ) (hn : 0 < n) :
  2 * OMA.A198014Work.rowSum n + OMA.A198014Work.rowSum (n - 1) = (2 * n * (n + 1) ^ 2 + 1) / 3 + (2 * n + 2) / 3
```

- `OMA.A198014Work.edge_difference` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.edge_difference (n : ℕ) (hn : 0 < n) :
  OMA.A198014Work.quadValue 0 n = OMA.A198014Work.quadValue 0 (n - 2) + (2 * n + 2) / 3
```

### [`ShellCount.lean`](lean/ShellCount.lean)

**verified (not standalone, imports `Quadrilateral.lean`, `RowArithmetic.lean`).**

- `OMA.A198014Work.quadValue_zero` · line 10 · verified · axioms `propext`

```lean
OMA.A198014Work.quadValue_zero (d : ℕ) : OMA.A198014Work.quadValue 0 d = (d + 1) * (d + 2) / 6
```

- `OMA.A198014Work.QuadRecurrence.second_corner_quad` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.second_corner_quad {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (n : ℕ)
  (hn : 0 < n) : Q 0 (n - 1) n n = OMA.A198014Work.quadValue 0 (n - 1)
```

- `OMA.A198014Work.QuadRecurrence.third_corner_quad` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.third_corner_quad {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (n : ℕ)
  (hn : 0 < n) : Q 0 (n - 1) n (n - 1) = OMA.A198014Work.quadValue 0 (n - 2)
```

- `OMA.A198014Work.QuadRecurrence.first_shell_row` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.first_shell_row {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (n : ℕ) :
  ∑ i ∈ Finset.range n, Q (n - 1 - i) (n + 1) n (i + 1) + Q 0 n n n = OMA.A198014Work.rowSum n
```

- `OMA.A198014Work.QuadRecurrence.second_shell_row` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.second_shell_row {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (n : ℕ)
  (hn : 0 < n) :
  ∑ i ∈ Finset.range n, Q (n - 1 - i) n n (i + 1) + Q 0 (n - 1) n n + OMA.A198014Work.quadValue 0 n =
    OMA.A198014Work.rowSum n + OMA.A198014Work.quadValue 0 (n - 1)
```

- `OMA.A198014Work.QuadRecurrence.third_shell_row` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.third_shell_row {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (n : ℕ)
  (hn : 0 < n) :
  ∑ i ∈ Finset.range (n - 1), Q (n - 2 - i) n n (i + 1) + Q 0 (n - 1) n (n - 1) + OMA.A198014Work.quadValue 0 (n - 1) =
    OMA.A198014Work.rowSum (n - 1) + OMA.A198014Work.quadValue 0 (n - 2)
```

- `OMA.A198014Work.QuadRecurrence.shellCount_formula` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.shellCount_formula {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (n : ℕ)
  (hn : 0 < n) : OMA.A198014Work.shellCount Q n = (2 * n * (n + 1) ^ 2 + 1) / 3
```

### [`SmallMaps.lean`](lean/SmallMaps.lean)

**verified (not standalone, imports `Definitions.lean`).**

- `OMA.A198014Work.connected_of_descent` · line 7 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.connected_of_descent.{u_1} {α : Type u_1} (r : α → α → Prop) (S : α → Prop) (root : α) (parent : α → α)
  (height : α → ℕ) (symm : ∀ (a b : α), r a b → r b a)
  (desc : ∀ (a : α), S a → a = root ∨ S (parent a) ∧ r a (parent a) ∧ height (parent a) < height a) (a b : α) :
  S a → S b → Relation.ReflTransGen r a b
```

- `OMA.A198014Work.adjacent_symm` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.adjacent_symm (M : OMA.S_oeis_a198014.MapData) (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d)
  (a b : Fin M.size) (h : OMA.S_oeis_a198014.adjacent M a b) : OMA.S_oeis_a198014.adjacent M b a
```

- `OMA.A198014Work.avoiding_symm` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.avoiding_symm (M : OMA.S_oeis_a198014.MapData) (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d)
  (v a b : Fin M.size) (h : OMA.S_oeis_a198014.avoiding M v a b) : OMA.S_oeis_a198014.avoiding M v b a
```

- `OMA.A198014Work.patchOne_flip` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_flip (d : Fin OMA.A198014Work.patchOne.size) :
  OMA.A198014Work.patchOne.flip (OMA.A198014Work.patchOne.flip d) = d ∧ OMA.A198014Work.patchOne.flip d ≠ d
```

- `OMA.A198014Work.patchOne_no_loops` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_no_loops (d : Fin OMA.A198014Work.patchOne.size) :
  ¬OMA.A198014Work.patchOne.turn.SameCycle d (OMA.A198014Work.patchOne.flip d)
```

- `OMA.A198014Work.patchOne_simple` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_simple (d e : Fin OMA.A198014Work.patchOne.size) :
  OMA.A198014Work.patchOne.turn.SameCycle d e →
    OMA.A198014Work.patchOne.turn.SameCycle (OMA.A198014Work.patchOne.flip d) (OMA.A198014Work.patchOne.flip e) → d = e
```

### [`SmallMapsTwo.lean`](lean/SmallMapsTwo.lean)

**verified (not standalone, imports `SmallMaps.lean`).**

- `OMA.A198014Work.patchTwo_flip` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_flip (d : Fin OMA.A198014Work.patchTwo.size) :
  OMA.A198014Work.patchTwo.flip (OMA.A198014Work.patchTwo.flip d) = d ∧ OMA.A198014Work.patchTwo.flip d ≠ d
```

- `OMA.A198014Work.patchTwo_no_loops` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_no_loops (d : Fin OMA.A198014Work.patchTwo.size) :
  ¬OMA.A198014Work.patchTwo.turn.SameCycle d (OMA.A198014Work.patchTwo.flip d)
```

- `OMA.A198014Work.patchTwo_simple` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_simple (d e : Fin OMA.A198014Work.patchTwo.size) :
  OMA.A198014Work.patchTwo.turn.SameCycle d e →
    OMA.A198014Work.patchTwo.turn.SameCycle (OMA.A198014Work.patchTwo.flip d) (OMA.A198014Work.patchTwo.flip e) → d = e
```

### [`Structure.lean`](lean/Structure.lean)

**verified (not standalone, imports `Definitions.lean`).**

- `OMA.A198014Work.length_side` · line 5 · verified · axioms `propext`

```lean
OMA.A198014Work.length_side (n : ℕ) : (OMA.S_oeis_a198014.side n).length = 2 * n + 1
```

- `OMA.A198014Work.length_boundary` · line 8 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.length_boundary (n : ℕ) : (OMA.S_oeis_a198014.boundary n).length = 6 * n + 7
```

- `OMA.A198014Work.boundaryWord_length` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundaryWord_length (M : OMA.S_oeis_a198014.MapData) (d : Fin M.size) :
  (OMA.S_oeis_a198014.boundaryWord M d).length = (OMA.S_oeis_a198014.outside M).card
```

- `OMA.A198014Work.outside_card` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.outside_card {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M) :
  (OMA.S_oeis_a198014.outside M).card = w.length
```

- `OMA.A198014Work.outside_card_boundary` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.outside_card_boundary {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) : (OMA.S_oeis_a198014.outside M).card = 6 * n + 7
```

- `OMA.A198014Work.mem_orbit` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.mem_orbit {k : ℕ} {r : Equiv.Perm (Fin k)} {a b : Fin k} :
  b ∈ OMA.S_oeis_a198014.orbit r a ↔ r.SameCycle a b
```

- `OMA.A198014Work.self_mem_orbit` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.self_mem_orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (a : Fin k) : a ∈ OMA.S_oeis_a198014.orbit r a
```

- `OMA.A198014Work.orbit_eq_iff` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbit_eq_iff {k : ℕ} {r : Equiv.Perm (Fin k)} {a b : Fin k} :
  OMA.S_oeis_a198014.orbit r a = OMA.S_oeis_a198014.orbit r b ↔ r.SameCycle a b
```

- `OMA.A198014Work.orbit_mem_orbits` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbit_mem_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) (a : Fin k) :
  OMA.S_oeis_a198014.orbit r a ∈ OMA.S_oeis_a198014.orbits r
```

- `OMA.A198014Work.orbits_disjoint` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbits_disjoint {k : ℕ} (r : Equiv.Perm (Fin k)) : (↑(OMA.S_oeis_a198014.orbits r)).PairwiseDisjoint id
```

- `OMA.A198014Work.orbits_cover` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbits_cover {k : ℕ} (r : Equiv.Perm (Fin k)) : (OMA.S_oeis_a198014.orbits r).biUnion id = Finset.univ
```

- `OMA.A198014Work.sum_orbits_card` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.sum_orbits_card {k : ℕ} (r : Equiv.Perm (Fin k)) : ∑ F ∈ OMA.S_oeis_a198014.orbits r, F.card = k
```

- `OMA.A198014Work.inside_card_and_sum` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.inside_card_and_sum {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M) :
  (OMA.S_oeis_a198014.inside M).card = OMA.A198014Work.hexagons M + 3 ∧
    ∑ F ∈ OMA.S_oeis_a198014.inside M, F.card = 6 * OMA.A198014Work.hexagons M + 15
```

- `OMA.A198014Work.face_card` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.face_card {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M) :
  (OMA.S_oeis_a198014.orbits (OMA.S_oeis_a198014.face M)).card = OMA.A198014Work.hexagons M + 4
```

- `OMA.A198014Work.size_from_hexagons` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.size_from_hexagons {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) :
  M.size = 6 * OMA.A198014Work.hexagons M + 6 * n + 22
```

- `OMA.A198014Work.vertices_from_hexagons` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.vertices_from_hexagons {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) :
  (OMA.S_oeis_a198014.orbits M.turn).card = 2 * OMA.A198014Work.hexagons M + 3 * n + 9
```

- `OMA.A198014Work.boundary_vertices_le` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundary_vertices_le {M : OMA.S_oeis_a198014.MapData} {w : List ℕ}
  (h : OMA.S_oeis_a198014.IsPatch w M) : (OMA.S_oeis_a198014.outside M).card ≤ (OMA.S_oeis_a198014.orbits M.turn).card
```

- `OMA.A198014Work.hexagons_lower_bound` · line 132 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.hexagons_lower_bound {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) : 3 * n ≤ 2 * OMA.A198014Work.hexagons M + 2
```

- `OMA.A198014Work.isomorphic_size` · line 138 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.isomorphic_size {M N : OMA.S_oeis_a198014.MapData} (h : OMA.S_oeis_a198014.Isomorphic M N) :
  M.size = N.size
```

- `OMA.A198014Work.bounded_maps_finite` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.bounded_maps_finite (B : ℕ) : Finite { M // M.size ≤ B }
```

- `OMA.A198014Work.finite_classes_of_size_bound` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.finite_classes_of_size_bound (w : List ℕ) (B : ℕ)
  (hb : ∀ (M : OMA.S_oeis_a198014.MapData), OMA.S_oeis_a198014.IsPatch w M → M.size ≤ B) :
  Finite (OMA.S_oeis_a198014.Classes w)
```

- `OMA.A198014Work.finite_classes_iff_size_bound` · line 165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.finite_classes_iff_size_bound (w : List ℕ) :
  Finite (OMA.S_oeis_a198014.Classes w) ↔
    ∃ B, ∀ (M : OMA.S_oeis_a198014.MapData), OMA.S_oeis_a198014.IsPatch w M → M.size ≤ B
```

- `OMA.A198014Work.finite_classes_iff_hexagon_bound` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.finite_classes_iff_hexagon_bound (n : ℕ) :
  Finite (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary n)) ↔
    ∃ H,
      ∀ (M : OMA.S_oeis_a198014.MapData),
        OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M → OMA.A198014Work.hexagons M ≤ H
```

### [`ThreeOriented.lean`](lean/ThreeOriented.lean)

**verified (not standalone, imports `Chirality.lean`, `CountReduction.lean`).**

- `OMA.A198014Work.firstOriented_chiral` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.firstOriented_chiral :
  OMA.A198014Work.firstOriented ≠
    OMA.A198014Work.reflectClass (OMA.S_oeis_a198014.boundary 1) OMA.A198014Work.firstOriented
```

- `OMA.A198014Work.firstOriented_ne_second` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.firstOriented_ne_second : OMA.A198014Work.firstOriented ≠ OMA.A198014Work.secondOriented
```

- `OMA.A198014Work.reflectedFirst_ne_second` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.reflectedFirst_ne_second :
  OMA.A198014Work.reflectClass (OMA.S_oeis_a198014.boundary 1) OMA.A198014Work.firstOriented ≠
    OMA.A198014Work.secondOriented
```

- `OMA.A198014Work.secondOriented_fixed` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.secondOriented_fixed :
  OMA.A198014Work.reflectClass (OMA.S_oeis_a198014.boundary 1) OMA.A198014Work.secondOriented =
    OMA.A198014Work.secondOriented
```

- `OMA.A198014Work.first_oriented_count_lower_bound` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.first_oriented_count_lower_bound
  [Finite (OMA.A198014Work.OrientedClasses (OMA.S_oeis_a198014.boundary 1))] :
  3 ≤ Nat.card (OMA.A198014Work.OrientedClasses (OMA.S_oeis_a198014.boundary 1))
```

- `OMA.A198014Work.first_reflection_count_lower_bound` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.first_reflection_count_lower_bound
  [Finite (OMA.A198014Work.OrientedClasses (OMA.S_oeis_a198014.boundary 1))] :
  1 ≤ Nat.card { c // OMA.A198014Work.reflectClass (OMA.S_oeis_a198014.boundary 1) c = c }
```

### [`TrimFaces.lean`](lean/TrimFaces.lean)

**verified (not standalone, imports `TrimMap.lean`).**

- `OMA.A198014Work.trimDart_turn` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimDart_turn (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d : Fin (OMA.A198014Work.trimMap M xs hf r).size) :
  OMA.A198014Work.trimDart M xs ((OMA.A198014Work.trimMap M xs hf r).turn d) =
    (OMA.A198014Work.deleteCyclePoints xs M.turn) (OMA.A198014Work.trimDart M xs d)
```

- `OMA.A198014Work.trimDart_face_of_retained` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimDart_face_of_retained (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d : Fin (OMA.A198014Work.trimMap M xs hf r).size)
  (hkeep : (OMA.S_oeis_a198014.face M) (OMA.A198014Work.trimDart M xs d) ∉ xs) :
  OMA.A198014Work.trimDart M xs ((OMA.S_oeis_a198014.face (OMA.A198014Work.trimMap M xs hf r)) d) =
    (OMA.S_oeis_a198014.face M) (OMA.A198014Work.trimDart M xs d)
```

- `OMA.A198014Work.trimDart_face_pow` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimDart_face_pow (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d : Fin (OMA.A198014Work.trimMap M xs hf r).size)
  (hkeep : ∀ e ∈ OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (OMA.A198014Work.trimDart M xs d), e ∉ xs)
  (k : ℕ) :
  OMA.A198014Work.trimDart M xs ((OMA.S_oeis_a198014.face (OMA.A198014Work.trimMap M xs hf r) ^ k) d) =
    (OMA.S_oeis_a198014.face M ^ k) (OMA.A198014Work.trimDart M xs d)
```

- `OMA.A198014Work.trimDart_face_cycle_of_retained` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimDart_face_cycle_of_retained (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d e : Fin (OMA.A198014Work.trimMap M xs hf r).size)
  (hkeep : ∀ a ∈ OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (OMA.A198014Work.trimDart M xs d), a ∉ xs) :
  (OMA.S_oeis_a198014.face (OMA.A198014Work.trimMap M xs hf r)).SameCycle d e ↔
    (OMA.S_oeis_a198014.face M).SameCycle (OMA.A198014Work.trimDart M xs d) (OMA.A198014Work.trimDart M xs e)
```

- `OMA.A198014Work.trimMap_face_orbit_image` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimMap_face_orbit_image (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d : Fin (OMA.A198014Work.trimMap M xs hf r).size)
  (hkeep : ∀ a ∈ OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (OMA.A198014Work.trimDart M xs d), a ∉ xs) :
  Finset.image (OMA.A198014Work.trimDart M xs)
      (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face (OMA.A198014Work.trimMap M xs hf r)) d) =
    OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (OMA.A198014Work.trimDart M xs d)
```

- `OMA.A198014Work.trimMap_face_card` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimMap_face_card (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d : Fin (OMA.A198014Work.trimMap M xs hf r).size)
  (hkeep : ∀ a ∈ OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (OMA.A198014Work.trimDart M xs d), a ∉ xs) :
  (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face (OMA.A198014Work.trimMap M xs hf r)) d).card =
    (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (OMA.A198014Work.trimDart M xs d)).card
```

- `OMA.A198014Work.trimDart_face_skip_one` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimDart_face_skip_one (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d : Fin (OMA.A198014Work.trimMap M xs hf r).size)
  (hdel : (OMA.S_oeis_a198014.face M) (OMA.A198014Work.trimDart M xs d) ∈ xs)
  (hkeep : M.turn ((OMA.S_oeis_a198014.face M) (OMA.A198014Work.trimDart M xs d)) ∉ xs) :
  OMA.A198014Work.trimDart M xs ((OMA.S_oeis_a198014.face (OMA.A198014Work.trimMap M xs hf r)) d) =
    M.turn ((OMA.S_oeis_a198014.face M) (OMA.A198014Work.trimDart M xs d))
```

### [`TrimMap.lean`](lean/TrimMap.lean)

**verified (not standalone, imports `DeleteDarts.lean`, `Rigidity.lean`).**

- `OMA.A198014Work.trimDart_injective` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimDart_injective (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size)) :
  Function.Injective (OMA.A198014Work.trimDart M xs)
```

- `OMA.A198014Work.trimDart_retained` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimDart_retained (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (d : Fin (Fintype.card (OMA.A198014Work.RetainedDarts M xs))) : OMA.A198014Work.trimDart M xs d ∉ xs
```

- `OMA.A198014Work.trimDart_flip` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimDart_flip (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d : Fin (OMA.A198014Work.trimMap M xs hf r).size) :
  OMA.A198014Work.trimDart M xs ((OMA.A198014Work.trimMap M xs hf r).flip d) = M.flip (OMA.A198014Work.trimDart M xs d)
```

- `OMA.A198014Work.conjugated_sameCycle` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.conjugated_sameCycle.{u_1, u_2} {α : Type u_1} {β : Type u_2} [Finite α] [Finite β] (e : α ≃ β)
  (p : Equiv.Perm α) (a b : β) :
  Equiv.Perm.SameCycle (e.symm.trans (Equiv.trans p e)) a b ↔ p.SameCycle (e.symm a) (e.symm b)
```

- `OMA.A198014Work.trimDart_turn_cycle` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimDart_turn_cycle (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d e : Fin (OMA.A198014Work.trimMap M xs hf r).size) :
  (OMA.A198014Work.trimMap M xs hf r).turn.SameCycle d e ↔
    M.turn.SameCycle (OMA.A198014Work.trimDart M xs d) (OMA.A198014Work.trimDart M xs e)
```

- `OMA.A198014Work.trimMap_flip` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimMap_flip {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (hM : OMA.S_oeis_a198014.IsPatch w M)
  (xs : List (Fin M.size)) (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d : Fin (OMA.A198014Work.trimMap M xs hf r).size) :
  (OMA.A198014Work.trimMap M xs hf r).flip ((OMA.A198014Work.trimMap M xs hf r).flip d) = d ∧
    (OMA.A198014Work.trimMap M xs hf r).flip d ≠ d
```

- `OMA.A198014Work.trimMap_no_loops` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimMap_no_loops {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (hM : OMA.S_oeis_a198014.IsPatch w M)
  (xs : List (Fin M.size)) (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d : Fin (OMA.A198014Work.trimMap M xs hf r).size) :
  ¬(OMA.A198014Work.trimMap M xs hf r).turn.SameCycle d ((OMA.A198014Work.trimMap M xs hf r).flip d)
```

- `OMA.A198014Work.trimMap_simple` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimMap_simple {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (hM : OMA.S_oeis_a198014.IsPatch w M)
  (xs : List (Fin M.size)) (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d e : Fin (OMA.A198014Work.trimMap M xs hf r).size) :
  (OMA.A198014Work.trimMap M xs hf r).turn.SameCycle d e →
    (OMA.A198014Work.trimMap M xs hf r).turn.SameCycle ((OMA.A198014Work.trimMap M xs hf r).flip d)
        ((OMA.A198014Work.trimMap M xs hf r).flip e) →
      d = e
```

- `OMA.A198014Work.trimMap_degree_le` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimMap_degree_le (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d : Fin (OMA.A198014Work.trimMap M xs hf r).size) :
  OMA.S_oeis_a198014.degree (OMA.A198014Work.trimMap M xs hf r) d ≤
    OMA.S_oeis_a198014.degree M (OMA.A198014Work.trimDart M xs d)
```

- `OMA.A198014Work.trimMap_adjacent` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimMap_adjacent (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d e : Fin (OMA.A198014Work.trimMap M xs hf r).size) :
  OMA.S_oeis_a198014.adjacent (OMA.A198014Work.trimMap M xs hf r) d e ↔
    OMA.S_oeis_a198014.adjacent M (OMA.A198014Work.trimDart M xs d) (OMA.A198014Work.trimDart M xs e)
```

- `OMA.A198014Work.trimMap_avoiding` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimMap_avoiding (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (v d e : Fin (OMA.A198014Work.trimMap M xs hf r).size) :
  OMA.S_oeis_a198014.avoiding (OMA.A198014Work.trimMap M xs hf r) v d e ↔
    OMA.S_oeis_a198014.avoiding M (OMA.A198014Work.trimDart M xs v) (OMA.A198014Work.trimDart M xs d)
      (OMA.A198014Work.trimDart M xs e)
```

- `OMA.A198014Work.trimMap_orbit_image` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimMap_orbit_image (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d : Fin (OMA.A198014Work.trimMap M xs hf r).size) :
  Finset.image (OMA.A198014Work.trimDart M xs) (OMA.S_oeis_a198014.orbit (OMA.A198014Work.trimMap M xs hf r).turn d) =
    {e ∈ OMA.S_oeis_a198014.orbit M.turn (OMA.A198014Work.trimDart M xs d) | e ∉ xs}
```

- `OMA.A198014Work.trimMap_degree` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimMap_degree (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d : Fin (OMA.A198014Work.trimMap M xs hf r).size) :
  OMA.S_oeis_a198014.degree (OMA.A198014Work.trimMap M xs hf r) d =
    {e ∈ OMA.S_oeis_a198014.orbit M.turn (OMA.A198014Work.trimDart M xs d) | e ∉ xs}.card
```

- `OMA.A198014Work.trimMap_size` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimMap_size (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs) :
  (OMA.A198014Work.trimMap M xs hf r).size = M.size - xs.toFinset.card
```

### [`TwoClasses.lean`](lean/TwoClasses.lean)

**verified (not standalone, imports `ExampleProperties.lean`, `ExamplePropertiesTwo.lean`, `Structure.lean`).**

- `OMA.A198014Work.firstClass_ne_secondClass` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.firstClass_ne_secondClass : OMA.A198014Work.firstClass ≠ OMA.A198014Work.secondClass
```

- `OMA.A198014Work.first_classes_nontrivial` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.first_classes_nontrivial : Nontrivial (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary 1))
```

- `OMA.A198014Work.first_count_lower_bound` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.first_count_lower_bound [Finite (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary 1))] :
  2 ≤ Nat.card (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary 1))
```

### [`ZeroSide.lean`](lean/ZeroSide.lean)

**verified (not standalone, imports `CornerBoundarySimple.lean`, `ExampleProperties.lean`).**

- `OMA.A198014Work.patchOne_two_outside` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_two_outside : 2 ∈ OMA.S_oeis_a198014.outside OMA.A198014Work.patchOne
```

- `OMA.A198014Work.cutOne_three_degree_twos` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.cutOne_three_degree_twos :
  OMA.S_oeis_a198014.degree OMA.A198014Work.cutOne OMA.A198014Work.cutOne.root = 2 ∧
    OMA.S_oeis_a198014.degree OMA.A198014Work.cutOne
          ((OMA.S_oeis_a198014.face OMA.A198014Work.cutOne) OMA.A198014Work.cutOne.root) =
        2 ∧
      OMA.S_oeis_a198014.degree OMA.A198014Work.cutOne
          ((OMA.S_oeis_a198014.face OMA.A198014Work.cutOne)
            ((OMA.S_oeis_a198014.face OMA.A198014Work.cutOne) OMA.A198014Work.cutOne.root)) =
        2
```

- `OMA.A198014Work.cutOne_not_strict_boundary_pattern` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.cutOne_not_strict_boundary_pattern :
  ¬∀ d ∈ OMA.S_oeis_a198014.outside OMA.A198014Work.cutOne,
      OMA.S_oeis_a198014.degree OMA.A198014Work.cutOne d = 2 →
        OMA.S_oeis_a198014.degree OMA.A198014Work.cutOne ((OMA.S_oeis_a198014.face OMA.A198014Work.cutOne) d) = 2 →
          OMA.S_oeis_a198014.degree OMA.A198014Work.cutOne
              ((OMA.S_oeis_a198014.face OMA.A198014Work.cutOne) ((OMA.S_oeis_a198014.face OMA.A198014Work.cutOne) d)) ≠
            2
```

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.A198014Work.pentWays_zero` · line 13 · verified · axioms `propext`

```lean
OMA.A198014Work.pentWays_zero {a b c d : ℕ} (h : a < c) : OMA.A198014Work.pentWays a b c d = 0
```

- `OMA.A198014Work.pentWays_shell` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.pentWays_shell (a b d : ℕ) (ha : a ≤ b + 1) (hd : d ≤ b) :
  OMA.A198014Work.pentWays (a + 1) (b + 2) (b + 2) (d + 2) + OMA.A198014Work.pentWays (b + 1) (b + 2) (d + 1) (a + 2) +
        OMA.A198014Work.pentWays (b + 1) (d + 1) (a + 1) (b + 2) +
      OMA.A198014Work.pentWays d (a + 1) (b + 1) (b + 2) =
    a + d + 3
```

- `OMA.A198014Work.pentWays_count` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.pentWays_count (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d) :
  OMA.A198014Work.pentWays a b c d =
    {i ∈ Finset.range a | OMA.A198014Work.fiveValid (a - 1 - i) b c (d - 1) (i + 1)}.card +
      if OMA.A198014Work.fiveValid 0 (b - 1) c (d - 1) a then 1 else 0
```

- `OMA.A198014Work.QuadRecurrence.rotate` · line 57 · verified · axioms none

```lean
OMA.A198014Work.QuadRecurrence.rotate {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (self : OMA.A198014Work.QuadRecurrence Q) (a b c d : ℕ) :
  Q a b c d = Q b c d a
```

- `OMA.A198014Work.QuadRecurrence.reflect` · line 58 · verified · axioms none

```lean
OMA.A198014Work.QuadRecurrence.reflect {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (self : OMA.A198014Work.QuadRecurrence Q) (a b c d : ℕ) :
  Q a b c d = Q d c b a
```

- `OMA.A198014Work.QuadRecurrence.zero` · line 59 · verified · axioms none

```lean
OMA.A198014Work.QuadRecurrence.zero {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (self : OMA.A198014Work.QuadRecurrence Q) (b c : ℕ) :
  Q 0 b c 0 = 0
```

- `OMA.A198014Work.QuadRecurrence.peel` · line 60 · verified · axioms none

```lean
OMA.A198014Work.QuadRecurrence.peel {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (self : OMA.A198014Work.QuadRecurrence Q) (a b c d : ℕ) :
  0 < b → 0 < d → Q a b c d = Q (a + 1) (b - 1) c (d - 1) + OMA.A198014Work.pentWays a b c d
```

- `OMA.A198014Work.QuadRecurrence.peel1` · line 67 · verified · axioms none

```lean
OMA.A198014Work.QuadRecurrence.peel1 {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (a b c d : ℕ)
  (ha : 0 < a) (hc : 0 < c) : Q a b c d = Q (a - 1) (b + 1) (c - 1) d + OMA.A198014Work.pentWays b c d a
```

- `OMA.A198014Work.QuadRecurrence.peel2` · line 72 · verified · axioms none

```lean
OMA.A198014Work.QuadRecurrence.peel2 {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (a b c d : ℕ)
  (hb : 0 < b) (hd : 0 < d) : Q a b c d = Q a (b - 1) (c + 1) (d - 1) + OMA.A198014Work.pentWays c d a b
```

- `OMA.A198014Work.QuadRecurrence.peel3` · line 77 · verified · axioms none

```lean
OMA.A198014Work.QuadRecurrence.peel3 {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (a b c d : ℕ)
  (ha : 0 < a) (hc : 0 < c) : Q a b c d = Q (a - 1) b (c - 1) (d + 1) + OMA.A198014Work.pentWays d a b c
```

- `OMA.A198014Work.QuadRecurrence.shell` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.shell {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (a b d : ℕ)
  (ha : a ≤ b + 1) (hd : d ≤ b) : Q (a + 1) (b + 2) (b + 2) (d + 2) = Q a (b + 1) (b + 1) (d + 1) + (a + d + 3)
```

- `OMA.A198014Work.QuadRecurrence.shrink_long_of_pos` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.shrink_long_of_pos {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q)
  (a b d : ℕ) (ha : a ≤ b) (hd : d + 1 ≤ b) : Q a (b + 1) (b + 1) (d + 1) = Q a b b (d + 1)
```

- `OMA.A198014Work.QuadRecurrence.shrink_long` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.shrink_long {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (a b d : ℕ)
  (ha : a ≤ b) (hd : d ≤ b) : Q a (b + 1) (b + 1) d = Q a b b d
```

- `OMA.A198014Work.QuadRecurrence.long_eq_max` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.long_eq_max {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (a d L : ℕ)
  (ha : a ≤ L) (hd : d ≤ L) : Q a L L d = Q a (max a d) (max a d) d
```

- `OMA.A198014Work.QuadRecurrence.edge_step` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.edge_step {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (d : ℕ) :
  Q 0 (d + 3) (d + 3) (d + 3) = Q 0 d d d + (d + 3)
```

- `OMA.A198014Work.QuadRecurrence.edge_one` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.edge_one {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) : Q 0 1 1 1 = 1
```

- `OMA.A198014Work.QuadRecurrence.edge_two` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.edge_two {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) : Q 0 2 2 2 = 2
```

- `OMA.A198014Work.QuadRecurrence.edge_formula` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.edge_formula {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (d : ℕ) :
  Q 0 d d d = (d + 1) * (d + 2) / 6
```

- `OMA.A198014Work.QuadRecurrence.unit_square` · line 165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.unit_square {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) :
  Q 1 1 1 1 = 2
```

- `OMA.A198014Work.QuadRecurrence.equal_long_formula_le` · line 172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.equal_long_formula_le {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q)
  (a d L : ℕ) (had : a ≤ d) (hdL : d ≤ L) : Q a L L d = (a ^ 2 + 4 * a * d + d ^ 2 + 3 * a + 3 * d + 2) / 6
```

- `OMA.A198014Work.QuadRecurrence.equal_long_formula` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.equal_long_formula {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q)
  (a d L : ℕ) (ha : a ≤ L) (hd : d ≤ L) : Q a L L d = (a ^ 2 + 4 * a * d + d ^ 2 + 3 * a + 3 * d + 2) / 6
```

- `OMA.A198014Work.QuadRecurrence.first_side_formula` · line 203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.first_side_formula {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q)
  (a d L : ℕ) (hd : 0 < d) (hL : a + d ≤ L) :
  Q a (L + 1) L d = ((a + 1) ^ 2 + 4 * (a + 1) * (d - 1) + (d - 1) ^ 2 + 3 * (a + 1) + 3 * (d - 1) + 2) / 6
```

- `OMA.A198014Work.QuadRecurrence.second_corner_formula` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.second_corner_formula {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q)
  (n : ℕ) (hn : 0 < n) : Q 0 (n - 1) n n = n * (n + 1) / 6
```

- `OMA.A198014Work.QuadRecurrence.third_corner_formula` · line 226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.third_corner_formula {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q)
  (n : ℕ) (hn : 0 < n) : Q 0 (n - 1) n (n - 1) = (n - 1) * n / 6
```

- `OMA.A198014Work.quadValue_symm` · line 251 · verified · axioms `propext`

```lean
OMA.A198014Work.quadValue_symm (a d : ℕ) : OMA.A198014Work.quadValue a d = OMA.A198014Work.quadValue d a
```

- `OMA.A198014Work.quadValue_succ` · line 256 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.quadValue_succ (a d : ℕ) :
  OMA.A198014Work.quadValue (a + 1) (d + 1) = OMA.A198014Work.quadValue a d + a + d + 2
```

- `OMA.A198014Work.rowSum_step` · line 265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.rowSum_step (n : ℕ) :
  OMA.A198014Work.rowSum (n + 2) =
    OMA.A198014Work.rowSum n + (n + 1) * (n + 2) + 2 * OMA.A198014Work.quadValue 0 (n + 2)
```

- `OMA.A198014Work.predictedRow_step` · line 286 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.predictedRow_step (n : ℕ) :
  OMA.A198014Work.predictedRow (n + 2) =
    OMA.A198014Work.predictedRow n + (n + 1) * (n + 2) + 2 * OMA.A198014Work.quadValue 0 (n + 2)
```

- `OMA.A198014Work.rowSum_formula` · line 295 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.rowSum_formula (n : ℕ) : OMA.A198014Work.rowSum n = (2 * (n + 1) ^ 3 + 2) / 9
```

- `OMA.A198014Work.marked_arithmetic` · line 304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.marked_arithmetic (n : ℕ) (hn : 0 < n) :
  2 * OMA.A198014Work.rowSum n + OMA.A198014Work.rowSum (n - 1) = (2 * n * (n + 1) ^ 2 + 1) / 3 + (2 * n + 2) / 3
```

- `OMA.A198014Work.edge_difference` · line 316 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.edge_difference (n : ℕ) (hn : 0 < n) :
  OMA.A198014Work.quadValue 0 n = OMA.A198014Work.quadValue 0 (n - 2) + (2 * n + 2) / 3
```

- `OMA.A198014Work.quadValue_zero` · line 341 · verified · axioms `propext`

```lean
OMA.A198014Work.quadValue_zero (d : ℕ) : OMA.A198014Work.quadValue 0 d = (d + 1) * (d + 2) / 6
```

- `OMA.A198014Work.QuadRecurrence.second_corner_quad` · line 350 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.second_corner_quad {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (n : ℕ)
  (hn : 0 < n) : Q 0 (n - 1) n n = OMA.A198014Work.quadValue 0 (n - 1)
```

- `OMA.A198014Work.QuadRecurrence.third_corner_quad` · line 355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.third_corner_quad {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (n : ℕ)
  (hn : 0 < n) : Q 0 (n - 1) n (n - 1) = OMA.A198014Work.quadValue 0 (n - 2)
```

- `OMA.A198014Work.QuadRecurrence.first_shell_row` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.first_shell_row {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (n : ℕ) :
  ∑ i ∈ Finset.range n, Q (n - 1 - i) (n + 1) n (i + 1) + Q 0 n n n = OMA.A198014Work.rowSum n
```

- `OMA.A198014Work.QuadRecurrence.second_shell_row` · line 378 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.second_shell_row {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (n : ℕ)
  (hn : 0 < n) :
  ∑ i ∈ Finset.range n, Q (n - 1 - i) n n (i + 1) + Q 0 (n - 1) n n + OMA.A198014Work.quadValue 0 n =
    OMA.A198014Work.rowSum n + OMA.A198014Work.quadValue 0 (n - 1)
```

- `OMA.A198014Work.QuadRecurrence.third_shell_row` · line 394 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.third_shell_row {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (n : ℕ)
  (hn : 0 < n) :
  ∑ i ∈ Finset.range (n - 1), Q (n - 2 - i) n n (i + 1) + Q 0 (n - 1) n (n - 1) + OMA.A198014Work.quadValue 0 (n - 1) =
    OMA.A198014Work.rowSum (n - 1) + OMA.A198014Work.quadValue 0 (n - 2)
```

- `OMA.A198014Work.QuadRecurrence.shellCount_formula` · line 410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.QuadRecurrence.shellCount_formula {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.QuadRecurrence Q) (n : ℕ)
  (hn : 0 < n) : OMA.A198014Work.shellCount Q n = (2 * n * (n + 1) ^ 2 + 1) / 3
```

- `OMA.A198014Work.sixValid_insert` · line 436 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.sixValid_insert (a b c d e i : ℕ) (hb : 0 < b) (he : 0 < e) (hi : i < a) :
  OMA.A198014Work.sixValid (a - 1 - i) b c d (e - 1) (i + 1) ↔ a = c + d ∧ b + c = e + i
```

- `OMA.A198014Work.sixValid_end` · line 441 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.sixValid_end (a b c d e : ℕ) (hb : 0 < b) (he : 0 < e) :
  OMA.A198014Work.sixValid 0 (b - 1) c d (e - 1) a ↔ a = c + d ∧ b = d + e
```

- `OMA.A198014Work.fiveWays_formula` · line 446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.fiveWays_formula (a b c d e : ℕ) (hb : 0 < b) (he : 0 < e) :
  OMA.A198014Work.fiveWays a b c d e = if a = c + d ∧ b ≤ d + e ∧ e ≤ b + c then 1 else 0
```

- `OMA.A198014Work.fiveValid_rotate` · line 470 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.fiveValid_rotate (a b c d e : ℕ) :
  OMA.A198014Work.fiveValid a b c d e ↔ OMA.A198014Work.fiveValid b c d e a
```

- `OMA.A198014Work.fiveValid_peel` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.fiveValid_peel (a b c d e : ℕ) (hb : 0 < b) (he : 0 < e) :
  (if OMA.A198014Work.fiveValid a b c d e then 1 else 0) =
    (if OMA.A198014Work.fiveValid (a + 1) (b - 1) c d (e - 1) then 1 else 0) + OMA.A198014Work.fiveWays a b c d e
```

- `OMA.A198014Work.fiveValid_stalled` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.fiveValid_stalled (a b c d e : ℕ) (hm : ¬OMA.A198014Work.fiveMoves a b c d e) :
  OMA.A198014Work.fiveValid a b c d e ↔ a + b + c + d + e = 0
```

- `OMA.A198014Work.FiveRecurrence.rotate` · line 493 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.FiveRecurrence.rotate {Q : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (self : OMA.A198014Work.FiveRecurrence Q)
  (a b c d e : ℕ) : Q a b c d e = Q b c d e a
```

- `OMA.A198014Work.FiveRecurrence.stalled` · line 494 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.FiveRecurrence.stalled {Q : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (self : OMA.A198014Work.FiveRecurrence Q)
  (a b c d e : ℕ) : ¬OMA.A198014Work.fiveMoves a b c d e → Q a b c d e = if a + b + c + d + e = 0 then 1 else 0
```

- `OMA.A198014Work.FiveRecurrence.peel` · line 496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.FiveRecurrence.peel {Q : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (self : OMA.A198014Work.FiveRecurrence Q)
  (a b c d e : ℕ) : 0 < b → 0 < e → Q a b c d e = Q (a + 1) (b - 1) c d (e - 1) + OMA.A198014Work.fiveWays a b c d e
```

- `OMA.A198014Work.FiveRecurrence.formula` · line 503 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.FiveRecurrence.formula {Q : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (h : OMA.A198014Work.FiveRecurrence Q)
  (a b c d e : ℕ) : Q a b c d e = if OMA.A198014Work.fiveValid a b c d e then 1 else 0
```

- `OMA.A198014Work.length_side` · line 540 · verified · axioms `propext`

```lean
OMA.A198014Work.length_side (n : ℕ) : (OMA.S_oeis_a198014.side n).length = 2 * n + 1
```

- `OMA.A198014Work.length_boundary` · line 543 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.length_boundary (n : ℕ) : (OMA.S_oeis_a198014.boundary n).length = 6 * n + 7
```

- `OMA.A198014Work.boundaryWord_length` · line 547 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundaryWord_length (M : OMA.S_oeis_a198014.MapData) (d : Fin M.size) :
  (OMA.S_oeis_a198014.boundaryWord M d).length = (OMA.S_oeis_a198014.outside M).card
```

- `OMA.A198014Work.outside_card` · line 551 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.outside_card {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M) :
  (OMA.S_oeis_a198014.outside M).card = w.length
```

- `OMA.A198014Work.outside_card_boundary` · line 558 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.outside_card_boundary {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) : (OMA.S_oeis_a198014.outside M).card = 6 * n + 7
```

- `OMA.A198014Work.mem_orbit` · line 562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.mem_orbit {k : ℕ} {r : Equiv.Perm (Fin k)} {a b : Fin k} :
  b ∈ OMA.S_oeis_a198014.orbit r a ↔ r.SameCycle a b
```

- `OMA.A198014Work.self_mem_orbit` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.self_mem_orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (a : Fin k) : a ∈ OMA.S_oeis_a198014.orbit r a
```

- `OMA.A198014Work.orbit_eq_iff` · line 568 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbit_eq_iff {k : ℕ} {r : Equiv.Perm (Fin k)} {a b : Fin k} :
  OMA.S_oeis_a198014.orbit r a = OMA.S_oeis_a198014.orbit r b ↔ r.SameCycle a b
```

- `OMA.A198014Work.orbit_mem_orbits` · line 578 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbit_mem_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) (a : Fin k) :
  OMA.S_oeis_a198014.orbit r a ∈ OMA.S_oeis_a198014.orbits r
```

- `OMA.A198014Work.orbits_disjoint` · line 581 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbits_disjoint {k : ℕ} (r : Equiv.Perm (Fin k)) : (↑(OMA.S_oeis_a198014.orbits r)).PairwiseDisjoint id
```

- `OMA.A198014Work.orbits_cover` · line 590 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbits_cover {k : ℕ} (r : Equiv.Perm (Fin k)) : (OMA.S_oeis_a198014.orbits r).biUnion id = Finset.univ
```

- `OMA.A198014Work.sum_orbits_card` · line 596 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.sum_orbits_card {k : ℕ} (r : Equiv.Perm (Fin k)) : ∑ F ∈ OMA.S_oeis_a198014.orbits r, F.card = k
```

- `OMA.A198014Work.inside_card_and_sum` · line 604 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.inside_card_and_sum {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M) :
  (OMA.S_oeis_a198014.inside M).card = OMA.A198014Work.hexagons M + 3 ∧
    ∑ F ∈ OMA.S_oeis_a198014.inside M, F.card = 6 * OMA.A198014Work.hexagons M + 15
```

- `OMA.A198014Work.face_card` · line 633 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.face_card {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M) :
  (OMA.S_oeis_a198014.orbits (OMA.S_oeis_a198014.face M)).card = OMA.A198014Work.hexagons M + 4
```

- `OMA.A198014Work.size_from_hexagons` · line 641 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.size_from_hexagons {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) :
  M.size = 6 * OMA.A198014Work.hexagons M + 6 * n + 22
```

- `OMA.A198014Work.vertices_from_hexagons` · line 649 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.vertices_from_hexagons {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) :
  (OMA.S_oeis_a198014.orbits M.turn).card = 2 * OMA.A198014Work.hexagons M + 3 * n + 9
```

- `OMA.A198014Work.boundary_vertices_le` · line 656 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundary_vertices_le {M : OMA.S_oeis_a198014.MapData} {w : List ℕ}
  (h : OMA.S_oeis_a198014.IsPatch w M) : (OMA.S_oeis_a198014.outside M).card ≤ (OMA.S_oeis_a198014.orbits M.turn).card
```

- `OMA.A198014Work.hexagons_lower_bound` · line 667 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.hexagons_lower_bound {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) : 3 * n ≤ 2 * OMA.A198014Work.hexagons M + 2
```

- `OMA.A198014Work.isomorphic_size` · line 673 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.isomorphic_size {M N : OMA.S_oeis_a198014.MapData} (h : OMA.S_oeis_a198014.Isomorphic M N) :
  M.size = N.size
```

- `OMA.A198014Work.bounded_maps_finite` · line 681 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.bounded_maps_finite (B : ℕ) : Finite { M // M.size ≤ B }
```

- `OMA.A198014Work.finite_classes_of_size_bound` · line 690 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.finite_classes_of_size_bound (w : List ℕ) (B : ℕ)
  (hb : ∀ (M : OMA.S_oeis_a198014.MapData), OMA.S_oeis_a198014.IsPatch w M → M.size ≤ B) :
  Finite (OMA.S_oeis_a198014.Classes w)
```

- `OMA.A198014Work.finite_classes_iff_size_bound` · line 700 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.finite_classes_iff_size_bound (w : List ℕ) :
  Finite (OMA.S_oeis_a198014.Classes w) ↔
    ∃ B, ∀ (M : OMA.S_oeis_a198014.MapData), OMA.S_oeis_a198014.IsPatch w M → M.size ≤ B
```

- `OMA.A198014Work.finite_classes_iff_hexagon_bound` · line 714 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.finite_classes_iff_hexagon_bound (n : ℕ) :
  Finite (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary n)) ↔
    ∃ H,
      ∀ (M : OMA.S_oeis_a198014.MapData),
        OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M → OMA.A198014Work.hexagons M ≤ H
```

- `OMA.A198014Work.orbit_isCycleOn` · line 735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbit_isCycleOn {k : ℕ} (r : Equiv.Perm (Fin k)) (a : Fin k) :
  r.IsCycleOn ↑(OMA.S_oeis_a198014.orbit r a)
```

- `OMA.A198014Work.pow_orbit_card` · line 748 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.pow_orbit_card {k : ℕ} (r : Equiv.Perm (Fin k)) (a : Fin k) :
  (r ^ (OMA.S_oeis_a198014.orbit r a).card) a = a
```

- `OMA.A198014Work.pow_eq_self_iff_degree_dvd` · line 752 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.pow_eq_self_iff_degree_dvd (M : OMA.S_oeis_a198014.MapData) (d : Fin M.size) (j : ℕ) :
  (M.turn ^ j) d = d ↔ OMA.S_oeis_a198014.degree M d ∣ j
```

- `OMA.A198014Work.turn_sq_of_degree_two` · line 756 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.turn_sq_of_degree_two {M : OMA.S_oeis_a198014.MapData} {d : Fin M.size}
  (hd : OMA.S_oeis_a198014.degree M d = 2) : M.turn (M.turn d) = d
```

- `OMA.A198014Work.turn_inverse_of_degree_two` · line 762 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.turn_inverse_of_degree_two {M : OMA.S_oeis_a198014.MapData} {d : Fin M.size}
  (hd : OMA.S_oeis_a198014.degree M d = 2) : (Equiv.symm M.turn) d = M.turn d
```

- `OMA.A198014Work.inner_face_step_at_degree_two` · line 767 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.inner_face_step_at_degree_two {M : OMA.S_oeis_a198014.MapData}
  (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d) {d : Fin M.size} (hd : OMA.S_oeis_a198014.degree M d = 2) :
  (OMA.S_oeis_a198014.face M) (M.flip d) = M.flip ((Equiv.symm (OMA.S_oeis_a198014.face M)) d)
```

- `OMA.A198014Work.inner_face_sameCycle_at_degree_two` · line 778 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.inner_face_sameCycle_at_degree_two {M : OMA.S_oeis_a198014.MapData}
  (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d) {d : Fin M.size} (hd : OMA.S_oeis_a198014.degree M d = 2) :
  (OMA.S_oeis_a198014.face M).SameCycle (M.flip d) (M.flip ((Equiv.symm (OMA.S_oeis_a198014.face M)) d))
```

- `OMA.A198014Work.orbit_pow_injective` · line 784 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbit_pow_injective {k : ℕ} (r : Equiv.Perm (Fin k)) (a : Fin k) :
  Function.Injective fun i => (r ^ ↑i) a
```

- `OMA.A198014Work.reverse_boundary_chain` · line 800 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.reverse_boundary_chain {M : OMA.S_oeis_a198014.MapData} (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d)
  (d : Fin M.size) (k : ℕ)
  (hd : ∀ (j : ℕ), 0 < j → j ≤ k → OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ j) d) = 2) :
  (OMA.S_oeis_a198014.face M ^ k) (M.flip ((OMA.S_oeis_a198014.face M ^ k) d)) = M.flip d
```

- `OMA.A198014Work.same_inner_face_along_boundary_chain` · line 815 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.same_inner_face_along_boundary_chain {M : OMA.S_oeis_a198014.MapData}
  (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d) (d : Fin M.size) (k : ℕ)
  (hd : ∀ (j : ℕ), 0 < j → j ≤ k → OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ j) d) = 2) :
  (OMA.S_oeis_a198014.face M).SameCycle (M.flip d) (M.flip ((OMA.S_oeis_a198014.face M ^ k) d))
```

- `OMA.A198014Work.degree_one_of_turn_fixed` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.degree_one_of_turn_fixed {M : OMA.S_oeis_a198014.MapData} {d : Fin M.size} (hd : M.turn d = d) :
  OMA.S_oeis_a198014.degree M d = 1
```

- `OMA.A198014Work.turn_ne_self` · line 842 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.turn_ne_self {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M)
  (d : Fin M.size) : M.turn d ≠ d
```

- `OMA.A198014Work.edge_faces_distinct` · line 849 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.edge_faces_distinct {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M)
  (d : Fin M.size) : ¬(OMA.S_oeis_a198014.face M).SameCycle d (M.flip d)
```

- `OMA.A198014Work.opposite_exterior_face_inside` · line 858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.opposite_exterior_face_inside {M : OMA.S_oeis_a198014.MapData} {w : List ℕ}
  (h : OMA.S_oeis_a198014.IsPatch w M) {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a198014.outside M) :
  OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.flip d) ∈ OMA.S_oeis_a198014.inside M
```

- `OMA.A198014Work.outer_chain_inner_face_bound` · line 870 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.outer_chain_inner_face_bound {M : OMA.S_oeis_a198014.MapData} {w : List ℕ}
  (h : OMA.S_oeis_a198014.IsPatch w M) {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a198014.outside M) (k : ℕ)
  (hk : k < (OMA.S_oeis_a198014.outside M).card)
  (hdeg : ∀ (j : ℕ), 0 < j → j ≤ k → OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ j) d) = 2) :
  k + 1 ≤ (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.flip d)).card
```

- `OMA.A198014Work.outer_degree_two_chain_le_five` · line 891 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.outer_degree_two_chain_le_five {M : OMA.S_oeis_a198014.MapData} {w : List ℕ}
  (h : OMA.S_oeis_a198014.IsPatch w M) {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a198014.outside M) (k : ℕ)
  (hk : k < (OMA.S_oeis_a198014.outside M).card)
  (hdeg : ∀ (j : ℕ), 0 < j → j ≤ k → OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ j) d) = 2) : k ≤ 5
```

- `OMA.A198014Work.degree_three_turn_cube` · line 904 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.degree_three_turn_cube {M : OMA.S_oeis_a198014.MapData} {d : Fin M.size}
  (hd : OMA.S_oeis_a198014.degree M d = 3) : M.turn (M.turn (M.turn d)) = d
```

- `OMA.A198014Work.degree_three_inverse` · line 910 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.degree_three_inverse {M : OMA.S_oeis_a198014.MapData} {d : Fin M.size}
  (hd : OMA.S_oeis_a198014.degree M d = 3) : (Equiv.symm M.turn) d = M.turn (M.turn d)
```

- `OMA.A198014Work.degree_two_of_turn_square` · line 915 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.degree_two_of_turn_square {M : OMA.S_oeis_a198014.MapData} {w : List ℕ}
  (h : OMA.S_oeis_a198014.IsPatch w M) {d : Fin M.size} (hs : M.turn (M.turn d) = d) : OMA.S_oeis_a198014.degree M d = 2
```

- `OMA.A198014Work.turn_outside_not_outside` · line 924 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.turn_outside_not_outside {M : OMA.S_oeis_a198014.MapData} {w : List ℕ}
  (h : OMA.S_oeis_a198014.IsPatch w M) {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a198014.outside M) :
  M.turn d ∉ OMA.S_oeis_a198014.outside M
```

- `OMA.A198014Work.outside_apply` · line 932 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.outside_apply {M : OMA.S_oeis_a198014.MapData} {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) : (OMA.S_oeis_a198014.face M) d ∈ OMA.S_oeis_a198014.outside M
```

- `OMA.A198014Work.outside_symm_apply` · line 935 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.outside_symm_apply {M : OMA.S_oeis_a198014.MapData} {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) : (Equiv.symm (OMA.S_oeis_a198014.face M)) d ∈ OMA.S_oeis_a198014.outside M
```

- `OMA.A198014Work.outside_vertex_unique` · line 938 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.outside_vertex_unique {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M)
  {d e : Fin M.size} (hd : d ∈ OMA.S_oeis_a198014.outside M) (he : e ∈ OMA.S_oeis_a198014.outside M)
  (hv : M.turn.SameCycle d e) : d = e
```

- `OMA.A198014Work.flip_before_face` · line 943 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.flip_before_face {M : OMA.S_oeis_a198014.MapData} (d : Fin M.size) :
  M.flip d = (Equiv.symm M.turn) ((OMA.S_oeis_a198014.face M) d)
```

- `OMA.A198014Work.flip_before_inverse` · line 946 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.flip_before_inverse {M : OMA.S_oeis_a198014.MapData} (d : Fin M.size) :
  M.flip ((Equiv.symm (OMA.S_oeis_a198014.face M)) d) = (Equiv.symm M.turn) d
```

- `OMA.A198014Work.chord_step` · line 950 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.chord_step {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M)
  (h33 :
    ∀ d ∈ OMA.S_oeis_a198014.outside M,
      OMA.S_oeis_a198014.degree M d = 3 → OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2)
  (h222 :
    ∀ d ∈ OMA.S_oeis_a198014.outside M,
      OMA.S_oeis_a198014.degree M d = 2 →
        OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2 →
          OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) ≠ 2)
  {d e : Fin M.size} (hd : d ∈ OMA.S_oeis_a198014.outside M) (he : e ∈ OMA.S_oeis_a198014.outside M)
  (hd3 : OMA.S_oeis_a198014.degree M d = 3) (he3 : OMA.S_oeis_a198014.degree M e = 3)
  (hch : M.flip (M.turn d) = M.turn e) :
  OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) = 3 ∧
    OMA.S_oeis_a198014.degree M
          ((Equiv.symm (OMA.S_oeis_a198014.face M)) ((Equiv.symm (OMA.S_oeis_a198014.face M)) e)) =
        3 ∧
      M.flip (M.turn ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d))) =
        M.turn ((Equiv.symm (OMA.S_oeis_a198014.face M)) ((Equiv.symm (OMA.S_oeis_a198014.face M)) e))
```

- `OMA.A198014Work.no_chord_of_odd_boundary` · line 1074 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.no_chord_of_odd_boundary {M : OMA.S_oeis_a198014.MapData} {w : List ℕ}
  (h : OMA.S_oeis_a198014.IsPatch w M)
  (h33 :
    ∀ d ∈ OMA.S_oeis_a198014.outside M,
      OMA.S_oeis_a198014.degree M d = 3 → OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2)
  (h222 :
    ∀ d ∈ OMA.S_oeis_a198014.outside M,
      OMA.S_oeis_a198014.degree M d = 2 →
        OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2 →
          OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) ≠ 2)
  (hodd : Odd (OMA.S_oeis_a198014.outside M).card)
  (h2 : ∃ z ∈ OMA.S_oeis_a198014.outside M, OMA.S_oeis_a198014.degree M z = 2) {d e : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (he : e ∈ OMA.S_oeis_a198014.outside M)
  (hd3 : OMA.S_oeis_a198014.degree M d = 3) (he3 : OMA.S_oeis_a198014.degree M e = 3) : M.flip (M.turn d) ≠ M.turn e
```

- `OMA.A198014Work.alternating_get` · line 1123 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.alternating_get (n i : ℕ) (hi : i < 2 * n) :
  (List.replicate n [2, 3]).flatten[i] = if i % 2 = 0 then 2 else 3
```

- `OMA.A198014Work.side_get` · line 1137 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.side_get (n i : ℕ) (hi : i < 2 * n + 1) :
  (OMA.S_oeis_a198014.side n)[i] = if i = 0 ∨ i % 2 = 1 then 2 else 3
```

- `OMA.A198014Work.boundary_get` · line 1156 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundary_get (n i : ℕ) (hi : i < 6 * n + 7) :
  (OMA.S_oeis_a198014.boundary n)[i] = if OMA.A198014Work.boundaryThree n i then 3 else 2
```

- `OMA.A198014Work.boundary_mod_step` · line 1178 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundary_mod_step (n i k : ℕ) (hi : i < 6 * n + 7) (hk : k ≤ 2) :
  (i + k) % (6 * n + 7) = if i + k < 6 * n + 7 then i + k else i + k - (6 * n + 7)
```

- `OMA.A198014Work.boundaryThree_no_adjacent` · line 1184 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundaryThree_no_adjacent (n i : ℕ) (hi : i < 6 * n + 7) :
  OMA.A198014Work.boundaryThree n i → ¬OMA.A198014Work.boundaryThree n ((i + 1) % (6 * n + 7))
```

- `OMA.A198014Work.boundaryThree_no_three_twos` · line 1190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundaryThree_no_three_twos (n i : ℕ) (hn : 0 < n) (hi : i < 6 * n + 7) :
  ¬OMA.A198014Work.boundaryThree n i →
    ¬OMA.A198014Work.boundaryThree n ((i + 1) % (6 * n + 7)) → OMA.A198014Work.boundaryThree n ((i + 2) % (6 * n + 7))
```

- `OMA.A198014Work.boundaryThree_reverse_no_adjacent` · line 1197 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundaryThree_reverse_no_adjacent (n i : ℕ) (hi : i < 6 * n + 7) :
  OMA.A198014Work.boundaryThree n (6 * n + 6 - i) → ¬OMA.A198014Work.boundaryThree n (6 * n + 6 - (i + 1) % (6 * n + 7))
```

- `OMA.A198014Work.boundaryThree_reverse_no_three_twos` · line 1203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundaryThree_reverse_no_three_twos (n i : ℕ) (hn : 0 < n) (hi : i < 6 * n + 7) :
  ¬OMA.A198014Work.boundaryThree n (6 * n + 6 - i) →
    ¬OMA.A198014Work.boundaryThree n (6 * n + 6 - (i + 1) % (6 * n + 7)) →
      OMA.A198014Work.boundaryThree n (6 * n + 6 - (i + 2) % (6 * n + 7))
```

- `OMA.A198014Work.boundaryWord_get_degree` · line 1210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundaryWord_get_degree {M : OMA.S_oeis_a198014.MapData} (d : Fin M.size) (i : ℕ)
  (hi : i < (OMA.S_oeis_a198014.outside M).card) :
  (OMA.S_oeis_a198014.boundaryWord M d)[i]! = OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ i) d)
```

- `OMA.A198014Work.outside_pow_mod` · line 1215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.outside_pow_mod {M : OMA.S_oeis_a198014.MapData} {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (i : ℕ) :
  (OMA.S_oeis_a198014.face M ^ (i % (OMA.S_oeis_a198014.outside M).card)) d = (OMA.S_oeis_a198014.face M ^ i) d
```

- `OMA.A198014Work.patch_boundary_coordinate` · line 1221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patch_boundary_coordinate {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) :
  ∃ d ∈ OMA.S_oeis_a198014.outside M,
    (∀ (i : ℕ),
        OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ i) d) =
          if OMA.A198014Work.boundaryThree n (i % (6 * n + 7)) then 3 else 2) ∨
      ∀ (i : ℕ),
        OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ i) d) =
          if OMA.A198014Work.boundaryThree n (6 * n + 6 - i % (6 * n + 7)) then 3 else 2
```

- `OMA.A198014Work.local_pattern_of_coordinates` · line 1247 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.local_pattern_of_coordinates {M : OMA.S_oeis_a198014.MapData} (d₀ : Fin M.size)
  (hd₀ : d₀ ∈ OMA.S_oeis_a198014.outside M) (P : ℕ → Prop) [DecidablePred P]
  (hcoord : ∀ (i : ℕ), OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ i) d₀) = if P i then 3 else 2)
  (hP : ∀ (i : ℕ), P i → ¬P (i + 1)) (hQ : ∀ (i : ℕ), ¬P i → ¬P (i + 1) → P (i + 2)) :
  (∀ d ∈ OMA.S_oeis_a198014.outside M,
      OMA.S_oeis_a198014.degree M d = 3 → OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2) ∧
    ∀ d ∈ OMA.S_oeis_a198014.outside M,
      OMA.S_oeis_a198014.degree M d = 2 →
        OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2 →
          OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) ≠ 2
```

- `OMA.A198014Work.patch_boundary_pattern` · line 1287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patch_boundary_pattern {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) :
  (∀ d ∈ OMA.S_oeis_a198014.outside M,
      OMA.S_oeis_a198014.degree M d = 3 → OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2) ∧
    (∀ d ∈ OMA.S_oeis_a198014.outside M,
        OMA.S_oeis_a198014.degree M d = 2 →
          OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2 →
            OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) ≠ 2) ∧
      ∃ d ∈ OMA.S_oeis_a198014.outside M, OMA.S_oeis_a198014.degree M d = 2
```

- `OMA.A198014Work.patch_no_chord` · line 1325 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patch_no_chord {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d e : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (he : e ∈ OMA.S_oeis_a198014.outside M)
  (hd3 : OMA.S_oeis_a198014.degree M d = 3) (he3 : OMA.S_oeis_a198014.degree M e = 3) : M.flip (M.turn d) ≠ M.turn e
```

- `OMA.A198014Work.spoke_endpoint_on_boundary` · line 1334 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.spoke_endpoint_on_boundary {M : OMA.S_oeis_a198014.MapData} {w : List ℕ}
  (h : OMA.S_oeis_a198014.IsPatch w M) {d e : Fin M.size} (hd : d ∈ OMA.S_oeis_a198014.outside M)
  (he : e ∈ OMA.S_oeis_a198014.outside M) (hd3 : OMA.S_oeis_a198014.degree M d = 3)
  (hv : M.turn.SameCycle e (M.flip (M.turn d))) : OMA.S_oeis_a198014.degree M e = 3 ∧ M.flip (M.turn d) = M.turn e
```

- `OMA.A198014Work.patch_spoke_ends_interior` · line 1377 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patch_spoke_ends_interior {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (hd3 : OMA.S_oeis_a198014.degree M d = 3) (e : Fin M.size) :
  e ∈ OMA.S_oeis_a198014.outside M → ¬M.turn.SameCycle (M.flip (M.turn d)) e
```

- `OMA.A198014Work.corner_face_shape` · line 1390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_face_shape {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M)
  {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a198014.outside M)
  (h1 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2)
  (h2 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) = 2)
  (h3 :
    OMA.S_oeis_a198014.degree M
        ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d))) =
      3) :
  (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.turn d)).card = 5 ∧
      (OMA.S_oeis_a198014.face M) (M.turn d) =
        M.flip (M.turn ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)))) ∨
    (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.turn d)).card = 6 ∧
      (OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) (M.turn d)) =
        M.flip (M.turn ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d))))
```

- `OMA.A198014Work.patch_corner_exists` · line 1445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patch_corner_exists {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) :
  ∃ d ∈ OMA.S_oeis_a198014.outside M,
    OMA.S_oeis_a198014.degree M d = 3 ∧
      OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2 ∧
        OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) = 2 ∧
          OMA.S_oeis_a198014.degree M
              ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d))) =
            3
```

- `OMA.A198014Work.commuting_nat_pow` · line 1521 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.commuting_nat_pow.{u_1, u_2} {α : Type u_1} {β : Type u_2} (r : Equiv.Perm α) (s : Equiv.Perm β)
  (h : α → β) (hh : ∀ (d : α), h (r d) = s (h d)) (n : ℕ) (d : α) : h ((r ^ n) d) = (s ^ n) (h d)
```

- `OMA.A198014Work.commuting_sameCycle` · line 1528 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.commuting_sameCycle.{u_1, u_2} {α : Type u_1} {β : Type u_2} [Finite α] (r : Equiv.Perm α)
  (s : Equiv.Perm β) (h : α → β) (hh : ∀ (d : α), h (r d) = s (h d)) {d e : α} (hc : r.SameCycle d e) :
  s.SameCycle (h d) (h e)
```

- `OMA.A198014Work.map_ext_of_connected` · line 1535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.map_ext_of_connected.{u_1} {M : OMA.S_oeis_a198014.MapData} {β : Type u_1} (f g : Fin M.size → β)
  (r : Equiv.Perm β) (s : β → β) (hfturn : ∀ (d : Fin M.size), f (M.turn d) = r (f d))
  (hgturn : ∀ (d : Fin M.size), g (M.turn d) = r (g d)) (hfflip : ∀ (d : Fin M.size), f (M.flip d) = s (f d))
  (hgflip : ∀ (d : Fin M.size), g (M.flip d) = s (g d))
  (hc : ∀ (d e : Fin M.size), Relation.ReflTransGen (OMA.S_oeis_a198014.adjacent M) d e) (d : Fin M.size)
  (hd : f d = g d) : f = g
```

- `OMA.A198014Work.oriented_map_ext` · line 1553 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.oriented_map_ext {w : List ℕ} {M N : OMA.S_oeis_a198014.MapData} (hM : OMA.S_oeis_a198014.IsPatch w M)
  (f g : Fin M.size ≃ Fin N.size) (hfturn : ∀ (d : Fin M.size), f (M.turn d) = N.turn (f d))
  (hgturn : ∀ (d : Fin M.size), g (M.turn d) = N.turn (g d)) (hfflip : ∀ (d : Fin M.size), f (M.flip d) = N.flip (f d))
  (hgflip : ∀ (d : Fin M.size), g (M.flip d) = N.flip (g d)) (d : Fin M.size) (hd : f d = g d) : f = g
```

- `OMA.A198014Work.commuting_inverse` · line 1569 · verified · axioms `Quot.sound`

```lean
OMA.A198014Work.commuting_inverse.{u_1, u_2} {α : Type u_1} {β : Type u_2} (r : Equiv.Perm α) (s : Equiv.Perm β)
  (h : α → β) (hh : ∀ (d : α), h (r d) = s (h d)) (d : α) : h ((Equiv.symm r) d) = (Equiv.symm s) (h d)
```

- `OMA.A198014Work.inverse_commuting` · line 1575 · verified · axioms `Quot.sound`

```lean
OMA.A198014Work.inverse_commuting.{u_1, u_2} {α : Type u_1} {β : Type u_2} (r : Equiv.Perm α) (s : Equiv.Perm β)
  (h : α ≃ β) (hh : ∀ (d : α), h (r d) = s (h d)) (d : β) : h.symm (s d) = r (h.symm d)
```

- `OMA.A198014Work.face_cycle_preserving` · line 1581 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.face_cycle_preserving {M N : OMA.S_oeis_a198014.MapData} (h : Fin M.size → Fin N.size)
  (hf : ∀ (d : Fin M.size), h (M.flip d) = N.flip (h d)) (ht : ∀ (d : Fin M.size), h (M.turn d) = N.turn (h d))
  {d e : Fin M.size} (he : (OMA.S_oeis_a198014.face M).SameCycle d e) :
  (OMA.S_oeis_a198014.face N).SameCycle (h d) (h e)
```

- `OMA.A198014Work.face_cycle_reversing` · line 1590 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.face_cycle_reversing {M N : OMA.S_oeis_a198014.MapData} (h : Fin M.size → Fin N.size)
  (hMf : ∀ (d : Fin M.size), M.flip (M.flip d) = d) (hf : ∀ (d : Fin M.size), h (M.flip d) = N.flip (h d))
  (ht : ∀ (d : Fin M.size), h (M.turn d) = (Equiv.symm N.turn) (h d)) {d e : Fin M.size}
  (he : (OMA.S_oeis_a198014.face M).SameCycle d e) : (OMA.S_oeis_a198014.face N).SameCycle (N.flip (h d)) (N.flip (h e))
```

- `OMA.A198014Work.isomorphic_refl` · line 1607 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.isomorphic_refl (M : OMA.S_oeis_a198014.MapData) : OMA.S_oeis_a198014.Isomorphic M M
```

- `OMA.A198014Work.isomorphic_trans` · line 1610 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.isomorphic_trans {M N P : OMA.S_oeis_a198014.MapData} (hNf : ∀ (d : Fin N.size), N.flip (N.flip d) = d)
  (hPf : ∀ (d : Fin P.size), P.flip (P.flip d) = d) (hMN : OMA.S_oeis_a198014.Isomorphic M N)
  (hNP : OMA.S_oeis_a198014.Isomorphic N P) : OMA.S_oeis_a198014.Isomorphic M P
```

- `OMA.A198014Work.isomorphic_symm` · line 1652 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.isomorphic_symm {M N : OMA.S_oeis_a198014.MapData} (hNf : ∀ (d : Fin N.size), N.flip (N.flip d) = d)
  (h : OMA.S_oeis_a198014.Isomorphic M N) : OMA.S_oeis_a198014.Isomorphic N M
```

- `OMA.A198014Work.patch_isomorphic_equivalence` · line 1674 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patch_isomorphic_equivalence (w : List ℕ) : Equivalence fun P Q => OMA.S_oeis_a198014.Isomorphic ↑P ↑Q
```

- `OMA.A198014Work.boundary_breaks` · line 1688 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundary_breaks (n i : ℕ) (hn : 0 < n) (hi : i < 6 * n + 7) :
  ¬OMA.A198014Work.boundaryThree n i ∧ ¬OMA.A198014Work.boundaryThree n ((i + 1) % (6 * n + 7)) ↔
    i = 0 ∨ i = 2 * n + 1 ∨ i = 4 * n + 4
```

- `OMA.A198014Work.boundary_short_corner` · line 1695 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundary_short_corner (n i : ℕ) (hn : 0 < n) (hi : i < 6 * n + 7)
  (hi0 : ¬OMA.A198014Work.boundaryThree n i) (hi1 : ¬OMA.A198014Work.boundaryThree n ((i + 1) % (6 * n + 7)))
  (hj0 : ¬OMA.A198014Work.boundaryThree n ((i + (2 * n + 1)) % (6 * n + 7)))
  (hj1 : ¬OMA.A198014Work.boundaryThree n ((i + (2 * n + 2)) % (6 * n + 7))) : i = 0
```

- `OMA.A198014Work.boundary_reflection` · line 1716 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundary_reflection (n i : ℕ) (hi : i < 6 * n + 7) :
  OMA.A198014Work.boundaryThree n (6 * n + 6 - (4 * n + 4 + i) % (6 * n + 7)) ↔ OMA.A198014Work.boundaryThree n i
```

- `OMA.A198014Work.degree_from_boundaryWord` · line 1727 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.degree_from_boundaryWord {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (hw : OMA.S_oeis_a198014.boundaryWord M d = OMA.S_oeis_a198014.boundary n)
  (i : ℕ) :
  OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ i) d) =
    if OMA.A198014Work.boundaryThree n (i % (6 * n + 7)) then 3 else 2
```

- `OMA.A198014Work.canonical_start_unique` · line 1738 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.canonical_start_unique {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d e : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (he : e ∈ OMA.S_oeis_a198014.outside M)
  (hdw : OMA.S_oeis_a198014.boundaryWord M d = OMA.S_oeis_a198014.boundary n)
  (hew : OMA.S_oeis_a198014.boundaryWord M e = OMA.S_oeis_a198014.boundary n) : d = e
```

- `OMA.A198014Work.boundaryWord_of_coordinates` · line 1765 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundaryWord_of_coordinates {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (d : Fin M.size)
  (hc :
    ∀ i < 6 * n + 7,
      OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ i) d) =
        if OMA.A198014Work.boundaryThree n i then 3 else 2) :
  OMA.S_oeis_a198014.boundaryWord M d = OMA.S_oeis_a198014.boundary n
```

- `OMA.A198014Work.canonical_start_exists` · line 1775 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.canonical_start_exists {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) :
  ∃ d ∈ OMA.S_oeis_a198014.outside M, OMA.S_oeis_a198014.boundaryWord M d = OMA.S_oeis_a198014.boundary n
```

- `OMA.A198014Work.orbit_image_of_commuting` · line 1791 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbit_image_of_commuting {k l : ℕ} (r : Equiv.Perm (Fin k)) (s : Equiv.Perm (Fin l)) (h : Fin k ≃ Fin l)
  (hh : ∀ (d : Fin k), h (r d) = s (h d)) (d : Fin k) :
  OMA.S_oeis_a198014.orbit s (h d) = Finset.image (⇑h) (OMA.S_oeis_a198014.orbit r d)
```

- `OMA.A198014Work.degree_preserved` · line 1805 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.degree_preserved {M N : OMA.S_oeis_a198014.MapData} (h : Fin M.size ≃ Fin N.size)
  (ht : ∀ (d : Fin M.size), h (M.turn d) = N.turn (h d)) (d : Fin M.size) :
  OMA.S_oeis_a198014.degree N (h d) = OMA.S_oeis_a198014.degree M d
```

- `OMA.A198014Work.boundaryWord_preserved` · line 1811 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundaryWord_preserved {M N : OMA.S_oeis_a198014.MapData} (h : Fin M.size ≃ Fin N.size)
  (hf : ∀ (d : Fin M.size), h (M.flip d) = N.flip (h d)) (ht : ∀ (d : Fin M.size), h (M.turn d) = N.turn (h d))
  (hc : (OMA.S_oeis_a198014.outside N).card = (OMA.S_oeis_a198014.outside M).card) (d : Fin M.size) :
  OMA.S_oeis_a198014.boundaryWord N (h d) = OMA.S_oeis_a198014.boundaryWord M d
```

- `OMA.A198014Work.oriented_automorphism_trivial` · line 1825 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.oriented_automorphism_trivial {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (hM : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) (h : Equiv.Perm (Fin M.size))
  (hf : ∀ (d : Fin M.size), h (M.flip d) = M.flip (h d)) (ht : ∀ (d : Fin M.size), h (M.turn d) = M.turn (h d))
  (hr : (OMA.S_oeis_a198014.face M).SameCycle (h M.root) M.root) : h = 1
```

- `OMA.A198014Work.orbit_inverse` · line 1845 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbit_inverse {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
  OMA.S_oeis_a198014.orbit (Equiv.symm r) d = OMA.S_oeis_a198014.orbit r d
```

- `OMA.A198014Work.orbits_inverse` · line 1852 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbits_inverse {k : ℕ} (r : Equiv.Perm (Fin k)) :
  OMA.S_oeis_a198014.orbits (Equiv.symm r) = OMA.S_oeis_a198014.orbits r
```

- `OMA.A198014Work.orbits_image_of_commuting` · line 1858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbits_image_of_commuting {k l : ℕ} (r : Equiv.Perm (Fin k)) (s : Equiv.Perm (Fin l))
  (h : Fin k ≃ Fin l) (hh : ∀ (d : Fin k), h (r d) = s (h d)) :
  OMA.S_oeis_a198014.orbits s = Finset.image (fun F => Finset.image (⇑h) F) (OMA.S_oeis_a198014.orbits r)
```

- `OMA.A198014Work.mirror_face_commute` · line 1873 · verified · axioms `Quot.sound`

```lean
OMA.A198014Work.mirror_face_commute {M : OMA.S_oeis_a198014.MapData} (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d)
  (d : Fin M.size) :
  M.turn ((OMA.S_oeis_a198014.face (OMA.A198014Work.mirror M)) d) = (Equiv.symm (OMA.S_oeis_a198014.face M)) (M.turn d)
```

- `OMA.A198014Work.mirror_face_cycle` · line 1880 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.mirror_face_cycle {M : OMA.S_oeis_a198014.MapData} (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d)
  (d e : Fin M.size) :
  (OMA.S_oeis_a198014.face (OMA.A198014Work.mirror M)).SameCycle d e ↔
    (OMA.S_oeis_a198014.face M).SameCycle (M.turn d) (M.turn e)
```

- `OMA.A198014Work.mirror_orbits` · line 1890 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.mirror_orbits {M : OMA.S_oeis_a198014.MapData} (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d) :
  OMA.S_oeis_a198014.orbits (OMA.S_oeis_a198014.face (OMA.A198014Work.mirror M)) =
    Finset.image (fun F => Finset.image (⇑(Equiv.symm M.turn)) F)
      (OMA.S_oeis_a198014.orbits (OMA.S_oeis_a198014.face M))
```

- `OMA.A198014Work.mirror_outside_mem` · line 1895 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.mirror_outside_mem {M : OMA.S_oeis_a198014.MapData} (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d)
  (d : Fin M.size) : d ∈ OMA.S_oeis_a198014.outside (OMA.A198014Work.mirror M) ↔ M.turn d ∈ OMA.S_oeis_a198014.outside M
```

- `OMA.A198014Work.mirror_outside` · line 1903 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.mirror_outside {M : OMA.S_oeis_a198014.MapData} (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d) :
  OMA.S_oeis_a198014.outside (OMA.A198014Work.mirror M) =
    Finset.image (⇑(Equiv.symm M.turn)) (OMA.S_oeis_a198014.outside M)
```

- `OMA.A198014Work.mirror_inside` · line 1913 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.mirror_inside {M : OMA.S_oeis_a198014.MapData} (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d) :
  OMA.S_oeis_a198014.inside (OMA.A198014Work.mirror M) =
    Finset.image (fun F => Finset.image (⇑(Equiv.symm M.turn)) F) (OMA.S_oeis_a198014.inside M)
```

- `OMA.A198014Work.mirror_degree` · line 1918 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.mirror_degree (M : OMA.S_oeis_a198014.MapData) (d : Fin M.size) :
  OMA.S_oeis_a198014.degree (OMA.A198014Work.mirror M) d = OMA.S_oeis_a198014.degree M d
```

- `OMA.A198014Work.degree_sameCycle` · line 1922 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.degree_sameCycle {M : OMA.S_oeis_a198014.MapData} {d e : Fin M.size} (h : M.turn.SameCycle d e) :
  OMA.S_oeis_a198014.degree M d = OMA.S_oeis_a198014.degree M e
```

- `OMA.A198014Work.mirror_boundaryWord` · line 1925 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.mirror_boundaryWord {M : OMA.S_oeis_a198014.MapData} (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d)
  {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a198014.outside M) :
  OMA.S_oeis_a198014.boundaryWord (OMA.A198014Work.mirror M)
      ((Equiv.symm M.turn) ((OMA.S_oeis_a198014.face M ^ ((OMA.S_oeis_a198014.outside M).card - 1)) d)) =
    (OMA.S_oeis_a198014.boundaryWord M d).reverse
```

- `OMA.A198014Work.orbit_family_closed` · line 1949 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbit_family_closed {k : ℕ} (r : Equiv.Perm (Fin k)) {F : Finset (Fin k)}
  (hF : F ∈ OMA.S_oeis_a198014.orbits r) {d : Fin k} (hd : d ∈ F) : r d ∈ F
```

- `OMA.A198014Work.mirror_isPatch` · line 1954 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.mirror_isPatch {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M) :
  OMA.S_oeis_a198014.IsPatch w (OMA.A198014Work.mirror M)
```

- `OMA.A198014Work.mirror_mirror` · line 2030 · verified · axioms `Quot.sound`

```lean
OMA.A198014Work.mirror_mirror {M : OMA.S_oeis_a198014.MapData} (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d) :
  OMA.A198014Work.mirror (OMA.A198014Work.mirror M) = M
```

- `OMA.A198014Work.mirror_isomorphic` · line 2036 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.mirror_isomorphic (M : OMA.S_oeis_a198014.MapData) :
  OMA.S_oeis_a198014.Isomorphic M (OMA.A198014Work.mirror M)
```

- `OMA.A198014Work.OrientedIso.toIso` · line 2050 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.OrientedIso.toIso {M N : OMA.S_oeis_a198014.MapData} (h : OMA.A198014Work.OrientedIso M N) :
  OMA.S_oeis_a198014.Isomorphic M N
```

- `OMA.A198014Work.OrientedIso.refl` · line 2054 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.OrientedIso.refl (M : OMA.S_oeis_a198014.MapData) : OMA.A198014Work.OrientedIso M M
```

- `OMA.A198014Work.OrientedIso.symm` · line 2057 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.OrientedIso.symm {M N : OMA.S_oeis_a198014.MapData} (h : OMA.A198014Work.OrientedIso M N) :
  OMA.A198014Work.OrientedIso N M
```

- `OMA.A198014Work.OrientedIso.trans` · line 2063 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.OrientedIso.trans {M N P : OMA.S_oeis_a198014.MapData} (h : OMA.A198014Work.OrientedIso M N)
  (k : OMA.A198014Work.OrientedIso N P) : OMA.A198014Work.OrientedIso M P
```

- `OMA.A198014Work.negative_face_iff` · line 2071 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.negative_face_iff {N : OMA.S_oeis_a198014.MapData} (hf : ∀ (d : Fin N.size), N.flip (N.flip d) = d)
  (d : Fin N.size) :
  (OMA.S_oeis_a198014.face N).SameCycle (N.flip d) N.root ↔
    (OMA.S_oeis_a198014.face (OMA.A198014Work.mirror N)).SameCycle d (OMA.A198014Work.mirror N).root
```

- `OMA.A198014Work.isomorphic_iff_oriented_or_mirror` · line 2084 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.isomorphic_iff_oriented_or_mirror {M N : OMA.S_oeis_a198014.MapData}
  (hf : ∀ (d : Fin N.size), N.flip (N.flip d) = d) :
  OMA.S_oeis_a198014.Isomorphic M N ↔
    OMA.A198014Work.OrientedIso M N ∨ OMA.A198014Work.OrientedIso M (OMA.A198014Work.mirror N)
```

- `OMA.A198014Work.OrientedIso.mirror` · line 2097 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.OrientedIso.mirror {M N : OMA.S_oeis_a198014.MapData} (hfN : ∀ (d : Fin N.size), N.flip (N.flip d) = d)
  (h : OMA.A198014Work.OrientedIso M N) :
  OMA.A198014Work.OrientedIso (OMA.A198014Work.mirror M) (OMA.A198014Work.mirror N)
```

- `OMA.A198014Work.patchMirror_involutive` · line 2117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchMirror_involutive (w : List ℕ) : Function.Involutive OMA.A198014Work.patchMirror
```

- `OMA.A198014Work.reflectClass_involutive` · line 2125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.reflectClass_involutive (w : List ℕ) : Function.Involutive (OMA.A198014Work.reflectClass w)
```

- `OMA.A198014Work.forgetOrientation_reflect` · line 2135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.forgetOrientation_reflect (w : List ℕ) (c : OMA.A198014Work.OrientedClasses w) :
  OMA.A198014Work.forgetOrientation w (OMA.A198014Work.reflectClass w c) = OMA.A198014Work.forgetOrientation w c
```

- `OMA.A198014Work.connected_of_descent` · line 2149 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.connected_of_descent.{u_1} {α : Type u_1} (r : α → α → Prop) (S : α → Prop) (root : α) (parent : α → α)
  (height : α → ℕ) (symm : ∀ (a b : α), r a b → r b a)
  (desc : ∀ (a : α), S a → a = root ∨ S (parent a) ∧ r a (parent a) ∧ height (parent a) < height a) (a b : α) :
  S a → S b → Relation.ReflTransGen r a b
```

- `OMA.A198014Work.adjacent_symm` · line 2167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.adjacent_symm (M : OMA.S_oeis_a198014.MapData) (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d)
  (a b : Fin M.size) (h : OMA.S_oeis_a198014.adjacent M a b) : OMA.S_oeis_a198014.adjacent M b a
```

- `OMA.A198014Work.avoiding_symm` · line 2173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.avoiding_symm (M : OMA.S_oeis_a198014.MapData) (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d)
  (v a b : Fin M.size) (h : OMA.S_oeis_a198014.avoiding M v a b) : OMA.S_oeis_a198014.avoiding M v b a
```

- `OMA.A198014Work.patchOne_flip` · line 2191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_flip (d : Fin OMA.A198014Work.patchOne.size) :
  OMA.A198014Work.patchOne.flip (OMA.A198014Work.patchOne.flip d) = d ∧ OMA.A198014Work.patchOne.flip d ≠ d
```

- `OMA.A198014Work.patchOne_no_loops` · line 2192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_no_loops (d : Fin OMA.A198014Work.patchOne.size) :
  ¬OMA.A198014Work.patchOne.turn.SameCycle d (OMA.A198014Work.patchOne.flip d)
```

- `OMA.A198014Work.patchOne_simple` · line 2193 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_simple (d e : Fin OMA.A198014Work.patchOne.size) :
  OMA.A198014Work.patchOne.turn.SameCycle d e →
    OMA.A198014Work.patchOne.turn.SameCycle (OMA.A198014Work.patchOne.flip d) (OMA.A198014Work.patchOne.flip e) → d = e
```

- `OMA.A198014Work.sameCycle_iff_color` · line 2199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.sameCycle_iff_color.{u_1, u_2} {α : Type u_1} {β : Type u_2} [Finite α] (r : Equiv.Perm α)
  (color : α → β) (root : β → α) (steps : α → ℕ) (hc : ∀ (a : α), color (r a) = color a)
  (hs : ∀ (a : α), (r ^ steps a) a = root (color a)) (a b : α) : r.SameCycle a b ↔ color a = color b
```

- `OMA.A198014Work.orbit_eq_color_fiber` · line 2223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbit_eq_color_fiber {n m : ℕ} (r : Equiv.Perm (Fin n)) (color : Fin n → Fin m)
  (hc : ∀ (a b : Fin n), r.SameCycle a b ↔ color a = color b) (a : Fin n) :
  OMA.S_oeis_a198014.orbit r a = {d | color d = color a}
```

- `OMA.A198014Work.orbits_eq_color_image` · line 2231 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbits_eq_color_image {n m : ℕ} (r : Equiv.Perm (Fin n)) (color : Fin n → Fin m)
  (hc : ∀ (a b : Fin n), r.SameCycle a b ↔ color a = color b) (hs : Function.Surjective color) :
  OMA.S_oeis_a198014.orbits r = Finset.image (fun i => {d | color d = i}) Finset.univ
```

- `OMA.A198014Work.card_orbits_eq_of_color` · line 2248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.card_orbits_eq_of_color {n m : ℕ} (r : Equiv.Perm (Fin n)) (color : Fin n → Fin m)
  (hc : ∀ (a b : Fin n), r.SameCycle a b ↔ color a = color b) (hs : Function.Surjective color) :
  (OMA.S_oeis_a198014.orbits r).card = m
```

- `OMA.A198014Work.cycleOne` · line 2273 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.cycleOne (d e : Fin 40) :
  OMA.A198014Work.patchOne.turn.SameCycle d e ↔ OMA.A198014Work.vertexOne d = OMA.A198014Work.vertexOne e
```

- `OMA.A198014Work.faceCycleOne` · line 2285 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.faceCycleOne (d e : Fin 40) :
  (OMA.S_oeis_a198014.face OMA.A198014Work.patchOne).SameCycle d e ↔
    OMA.A198014Work.faceOne d = OMA.A198014Work.faceOne e
```

- `OMA.A198014Work.descentOne` · line 2302 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.descentOne (v : Fin 17) (d : Fin 40) :
  OMA.A198014Work.allowedOne v d →
    d = OMA.A198014Work.rootOne v ∨
      OMA.A198014Work.allowedOne v (OMA.A198014Work.parentOne v d) ∧
        OMA.S_oeis_a198014.adjacent OMA.A198014Work.patchOne d (OMA.A198014Work.parentOne v d) ∧
          OMA.A198014Work.heightOne v (OMA.A198014Work.parentOne v d) < OMA.A198014Work.heightOne v d
```

- `OMA.A198014Work.connectedOne` · line 2309 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.connectedOne (d e : Fin 40) :
  Relation.ReflTransGen (OMA.S_oeis_a198014.adjacent OMA.A198014Work.patchOne) d e
```

- `OMA.A198014Work.biconnectedOne` · line 2315 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.biconnectedOne (v d e : Fin 40) (hd : ¬OMA.A198014Work.patchOne.turn.SameCycle v d)
  (he : ¬OMA.A198014Work.patchOne.turn.SameCycle v e) :
  Relation.ReflTransGen (OMA.S_oeis_a198014.avoiding OMA.A198014Work.patchOne v) d e
```

- `OMA.A198014Work.vertexOne_surj` · line 2331 · verified · axioms `propext`

```lean
OMA.A198014Work.vertexOne_surj : Function.Surjective OMA.A198014Work.vertexOne
```

- `OMA.A198014Work.faceOne_surj` · line 2335 · verified · axioms `propext`

```lean
OMA.A198014Work.faceOne_surj : Function.Surjective OMA.A198014Work.faceOne
```

- `OMA.A198014Work.patchOne_vertex_count` · line 2339 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_vertex_count : (OMA.S_oeis_a198014.orbits OMA.A198014Work.patchOne.turn).card = 16
```

- `OMA.A198014Work.patchOne_face_count` · line 2342 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_face_count :
  (OMA.S_oeis_a198014.orbits (OMA.S_oeis_a198014.face OMA.A198014Work.patchOne)).card = 6
```

- `OMA.A198014Work.patchOne_orbits` · line 2345 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_orbits :
  OMA.S_oeis_a198014.orbits (OMA.S_oeis_a198014.face OMA.A198014Work.patchOne) =
    Finset.image (fun i => {d | OMA.A198014Work.faceOne d = i}) Finset.univ
```

- `OMA.A198014Work.orbitOne` · line 2358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbitOne (d : Fin 40) :
  OMA.S_oeis_a198014.orbit OMA.A198014Work.patchOne.turn d =
    {e | OMA.A198014Work.vertexOne e = OMA.A198014Work.vertexOne d}
```

- `OMA.A198014Work.faceOrbitOne` · line 2362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.faceOrbitOne (d : Fin 40) :
  OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face OMA.A198014Work.patchOne) d =
    {e | OMA.A198014Work.faceOne e = OMA.A198014Work.faceOne d}
```

- `OMA.A198014Work.outsideOne` · line 2366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.outsideOne : OMA.S_oeis_a198014.outside OMA.A198014Work.patchOne = {e | OMA.A198014Work.faceOne e = 0}
```

- `OMA.A198014Work.degreeOne` · line 2369 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.degreeOne (d : Fin 40) :
  OMA.S_oeis_a198014.degree OMA.A198014Work.patchOne d =
    {e | OMA.A198014Work.vertexOne e = OMA.A198014Work.vertexOne d}.card
```

- `OMA.A198014Work.insideOne` · line 2373 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.insideOne :
  OMA.S_oeis_a198014.inside OMA.A198014Work.patchOne =
    (Finset.image (fun i => {d | OMA.A198014Work.faceOne d = i}) Finset.univ).erase {d | OMA.A198014Work.faceOne d = 0}
```

- `OMA.A198014Work.patchOne_vertices` · line 2379 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_vertices : 3 ≤ (OMA.S_oeis_a198014.orbits OMA.A198014Work.patchOne.turn).card
```

- `OMA.A198014Work.patchOne_euler` · line 2383 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_euler :
  (OMA.S_oeis_a198014.orbits OMA.A198014Work.patchOne.turn).card +
      (OMA.S_oeis_a198014.orbits (OMA.S_oeis_a198014.face OMA.A198014Work.patchOne)).card =
    OMA.A198014Work.patchOne.size / 2 + 2
```

- `OMA.A198014Work.patchOne_face_simple` · line 2388 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_face_simple (d e : Fin OMA.A198014Work.patchOne.size) :
  (OMA.S_oeis_a198014.face OMA.A198014Work.patchOne).SameCycle d e → OMA.A198014Work.patchOne.turn.SameCycle d e → d = e
```

- `OMA.A198014Work.patchOne_degrees` · line 2394 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_degrees (d : Fin OMA.A198014Work.patchOne.size) :
  OMA.S_oeis_a198014.degree OMA.A198014Work.patchOne d = 3 ∨
    OMA.S_oeis_a198014.degree OMA.A198014Work.patchOne d = 2 ∧
      ∃ e ∈ OMA.S_oeis_a198014.outside OMA.A198014Work.patchOne, OMA.A198014Work.patchOne.turn.SameCycle d e
```

- `OMA.A198014Work.patchOne_face_sizes` · line 2406 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_face_sizes (F : Finset (Fin OMA.A198014Work.patchOne.size)) :
  F ∈ OMA.S_oeis_a198014.inside OMA.A198014Work.patchOne → F.card = 5 ∨ F.card = 6
```

- `OMA.A198014Work.patchOne_pentagons` · line 2416 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_pentagons : {F ∈ OMA.S_oeis_a198014.inside OMA.A198014Work.patchOne | F.card = 5}.card = 3
```

- `OMA.A198014Work.patchOne_rim` · line 2421 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_rim :
  ∃ d ∈ OMA.S_oeis_a198014.outside OMA.A198014Work.patchOne,
    ∃ F ∈ OMA.S_oeis_a198014.inside OMA.A198014Work.patchOne, F.card = 5 ∧ OMA.A198014Work.patchOne.flip d ∈ F
```

- `OMA.A198014Work.patchOne_boundary` · line 2432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_boundary :
  ∃ d ∈ OMA.S_oeis_a198014.outside OMA.A198014Work.patchOne,
    OMA.S_oeis_a198014.boundaryWord OMA.A198014Work.patchOne d = OMA.S_oeis_a198014.boundary 1 ∨
      OMA.S_oeis_a198014.boundaryWord OMA.A198014Work.patchOne d = (OMA.S_oeis_a198014.boundary 1).reverse
```

- `OMA.A198014Work.isPatchOne` · line 2447 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.isPatchOne : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary 1) OMA.A198014Work.patchOne
```

- `OMA.A198014Work.patchTwo_flip` · line 2473 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_flip (d : Fin OMA.A198014Work.patchTwo.size) :
  OMA.A198014Work.patchTwo.flip (OMA.A198014Work.patchTwo.flip d) = d ∧ OMA.A198014Work.patchTwo.flip d ≠ d
```

- `OMA.A198014Work.patchTwo_no_loops` · line 2474 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_no_loops (d : Fin OMA.A198014Work.patchTwo.size) :
  ¬OMA.A198014Work.patchTwo.turn.SameCycle d (OMA.A198014Work.patchTwo.flip d)
```

- `OMA.A198014Work.patchTwo_simple` · line 2475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_simple (d e : Fin OMA.A198014Work.patchTwo.size) :
  OMA.A198014Work.patchTwo.turn.SameCycle d e →
    OMA.A198014Work.patchTwo.turn.SameCycle (OMA.A198014Work.patchTwo.flip d) (OMA.A198014Work.patchTwo.flip e) → d = e
```

- `OMA.A198014Work.cycleTwo` · line 2487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.cycleTwo (d e : Fin 46) :
  OMA.A198014Work.patchTwo.turn.SameCycle d e ↔ OMA.A198014Work.vertexTwo d = OMA.A198014Work.vertexTwo e
```

- `OMA.A198014Work.faceCycleTwo` · line 2499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.faceCycleTwo (d e : Fin 46) :
  (OMA.S_oeis_a198014.face OMA.A198014Work.patchTwo).SameCycle d e ↔
    OMA.A198014Work.faceTwo d = OMA.A198014Work.faceTwo e
```

- `OMA.A198014Work.descentTwo` · line 2516 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.descentTwo (v : Fin 19) (d : Fin 46) :
  OMA.A198014Work.allowedTwo v d →
    d = OMA.A198014Work.rootTwo v ∨
      OMA.A198014Work.allowedTwo v (OMA.A198014Work.parentTwo v d) ∧
        OMA.S_oeis_a198014.adjacent OMA.A198014Work.patchTwo d (OMA.A198014Work.parentTwo v d) ∧
          OMA.A198014Work.heightTwo v (OMA.A198014Work.parentTwo v d) < OMA.A198014Work.heightTwo v d
```

- `OMA.A198014Work.connectedTwo` · line 2523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.connectedTwo (d e : Fin 46) :
  Relation.ReflTransGen (OMA.S_oeis_a198014.adjacent OMA.A198014Work.patchTwo) d e
```

- `OMA.A198014Work.biconnectedTwo` · line 2529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.biconnectedTwo (v d e : Fin 46) (hd : ¬OMA.A198014Work.patchTwo.turn.SameCycle v d)
  (he : ¬OMA.A198014Work.patchTwo.turn.SameCycle v e) :
  Relation.ReflTransGen (OMA.S_oeis_a198014.avoiding OMA.A198014Work.patchTwo v) d e
```

- `OMA.A198014Work.vertexTwo_surj` · line 2545 · verified · axioms `propext`

```lean
OMA.A198014Work.vertexTwo_surj : Function.Surjective OMA.A198014Work.vertexTwo
```

- `OMA.A198014Work.faceTwo_surj` · line 2549 · verified · axioms `propext`

```lean
OMA.A198014Work.faceTwo_surj : Function.Surjective OMA.A198014Work.faceTwo
```

- `OMA.A198014Work.patchTwo_vertex_count` · line 2553 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_vertex_count : (OMA.S_oeis_a198014.orbits OMA.A198014Work.patchTwo.turn).card = 18
```

- `OMA.A198014Work.patchTwo_face_count` · line 2556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_face_count :
  (OMA.S_oeis_a198014.orbits (OMA.S_oeis_a198014.face OMA.A198014Work.patchTwo)).card = 7
```

- `OMA.A198014Work.patchTwo_orbits` · line 2559 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_orbits :
  OMA.S_oeis_a198014.orbits (OMA.S_oeis_a198014.face OMA.A198014Work.patchTwo) =
    Finset.image (fun i => {d | OMA.A198014Work.faceTwo d = i}) Finset.univ
```

- `OMA.A198014Work.orbitTwo` · line 2572 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbitTwo (d : Fin 46) :
  OMA.S_oeis_a198014.orbit OMA.A198014Work.patchTwo.turn d =
    {e | OMA.A198014Work.vertexTwo e = OMA.A198014Work.vertexTwo d}
```

- `OMA.A198014Work.faceOrbitTwo` · line 2576 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.faceOrbitTwo (d : Fin 46) :
  OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face OMA.A198014Work.patchTwo) d =
    {e | OMA.A198014Work.faceTwo e = OMA.A198014Work.faceTwo d}
```

- `OMA.A198014Work.outsideTwo` · line 2580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.outsideTwo : OMA.S_oeis_a198014.outside OMA.A198014Work.patchTwo = {e | OMA.A198014Work.faceTwo e = 0}
```

- `OMA.A198014Work.degreeTwo` · line 2583 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.degreeTwo (d : Fin 46) :
  OMA.S_oeis_a198014.degree OMA.A198014Work.patchTwo d =
    {e | OMA.A198014Work.vertexTwo e = OMA.A198014Work.vertexTwo d}.card
```

- `OMA.A198014Work.insideTwo` · line 2587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.insideTwo :
  OMA.S_oeis_a198014.inside OMA.A198014Work.patchTwo =
    (Finset.image (fun i => {d | OMA.A198014Work.faceTwo d = i}) Finset.univ).erase {d | OMA.A198014Work.faceTwo d = 0}
```

- `OMA.A198014Work.patchTwo_vertices` · line 2593 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_vertices : 3 ≤ (OMA.S_oeis_a198014.orbits OMA.A198014Work.patchTwo.turn).card
```

- `OMA.A198014Work.patchTwo_euler` · line 2597 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_euler :
  (OMA.S_oeis_a198014.orbits OMA.A198014Work.patchTwo.turn).card +
      (OMA.S_oeis_a198014.orbits (OMA.S_oeis_a198014.face OMA.A198014Work.patchTwo)).card =
    OMA.A198014Work.patchTwo.size / 2 + 2
```

- `OMA.A198014Work.patchTwo_face_simple` · line 2602 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_face_simple (d e : Fin OMA.A198014Work.patchTwo.size) :
  (OMA.S_oeis_a198014.face OMA.A198014Work.patchTwo).SameCycle d e → OMA.A198014Work.patchTwo.turn.SameCycle d e → d = e
```

- `OMA.A198014Work.patchTwo_degrees` · line 2608 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_degrees (d : Fin OMA.A198014Work.patchTwo.size) :
  OMA.S_oeis_a198014.degree OMA.A198014Work.patchTwo d = 3 ∨
    OMA.S_oeis_a198014.degree OMA.A198014Work.patchTwo d = 2 ∧
      ∃ e ∈ OMA.S_oeis_a198014.outside OMA.A198014Work.patchTwo, OMA.A198014Work.patchTwo.turn.SameCycle d e
```

- `OMA.A198014Work.patchTwo_face_sizes` · line 2620 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_face_sizes (F : Finset (Fin OMA.A198014Work.patchTwo.size)) :
  F ∈ OMA.S_oeis_a198014.inside OMA.A198014Work.patchTwo → F.card = 5 ∨ F.card = 6
```

- `OMA.A198014Work.patchTwo_pentagons` · line 2630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_pentagons : {F ∈ OMA.S_oeis_a198014.inside OMA.A198014Work.patchTwo | F.card = 5}.card = 3
```

- `OMA.A198014Work.patchTwo_rim` · line 2635 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_rim :
  ∃ d ∈ OMA.S_oeis_a198014.outside OMA.A198014Work.patchTwo,
    ∃ F ∈ OMA.S_oeis_a198014.inside OMA.A198014Work.patchTwo, F.card = 5 ∧ OMA.A198014Work.patchTwo.flip d ∈ F
```

- `OMA.A198014Work.patchTwo_boundary` · line 2646 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_boundary :
  ∃ d ∈ OMA.S_oeis_a198014.outside OMA.A198014Work.patchTwo,
    OMA.S_oeis_a198014.boundaryWord OMA.A198014Work.patchTwo d = OMA.S_oeis_a198014.boundary 1 ∨
      OMA.S_oeis_a198014.boundaryWord OMA.A198014Work.patchTwo d = (OMA.S_oeis_a198014.boundary 1).reverse
```

- `OMA.A198014Work.isPatchTwo` · line 2661 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.isPatchTwo : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary 1) OMA.A198014Work.patchTwo
```

- `OMA.A198014Work.firstClass_ne_secondClass` · line 2675 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.firstClass_ne_secondClass : OMA.A198014Work.firstClass ≠ OMA.A198014Work.secondClass
```

- `OMA.A198014Work.first_classes_nontrivial` · line 2682 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.first_classes_nontrivial : Nontrivial (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary 1))
```

- `OMA.A198014Work.first_count_lower_bound` · line 2685 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.first_count_lower_bound [Finite (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary 1))] :
  2 ≤ Nat.card (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary 1))
```

- `OMA.A198014Work.canonical_start_preserved` · line 2703 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.canonical_start_preserved {M N : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (hM : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M)
  (hN : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) N) (hn : 0 < n) (h : Fin M.size ≃ Fin N.size)
  (hf : ∀ (d : Fin M.size), h (M.flip d) = N.flip (h d)) (ht : ∀ (d : Fin M.size), h (M.turn d) = N.turn (h d))
  (hr : (OMA.S_oeis_a198014.face N).SameCycle (h M.root) N.root) {d : Fin M.size} {e : Fin N.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (he : e ∈ OMA.S_oeis_a198014.outside N)
  (hdw : OMA.S_oeis_a198014.boundaryWord M d = OMA.S_oeis_a198014.boundary n)
  (hew : OMA.S_oeis_a198014.boundaryWord N e = OMA.S_oeis_a198014.boundary n) : h d = e
```

- `OMA.A198014Work.mirror_face_card` · line 2717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.mirror_face_card {M : OMA.S_oeis_a198014.MapData} (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d)
  (d : Fin M.size) :
  (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face (OMA.A198014Work.mirror M)) d).card =
    (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.turn d)).card
```

- `OMA.A198014Work.patchOne_start` · line 2723 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_start :
  3 ∈ OMA.S_oeis_a198014.outside OMA.A198014Work.patchOne ∧
    OMA.S_oeis_a198014.boundaryWord OMA.A198014Work.patchOne 3 = OMA.S_oeis_a198014.boundary 1
```

- `OMA.A198014Work.mirrorOne_start` · line 2735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.mirrorOne_start :
  25 ∈ OMA.S_oeis_a198014.outside (OMA.A198014Work.mirror OMA.A198014Work.patchOne) ∧
    OMA.S_oeis_a198014.boundaryWord (OMA.A198014Work.mirror OMA.A198014Work.patchOne) 25 = OMA.S_oeis_a198014.boundary 1
```

- `OMA.A198014Work.patchOne_chiral` · line 2747 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_chiral :
  ¬OMA.A198014Work.OrientedIso OMA.A198014Work.patchOne (OMA.A198014Work.mirror OMA.A198014Work.patchOne)
```

- `OMA.A198014Work.patchTwo_symmetric` · line 2772 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchTwo_symmetric :
  OMA.A198014Work.OrientedIso OMA.A198014Work.patchTwo (OMA.A198014Work.mirror OMA.A198014Work.patchTwo)
```

- `OMA.A198014Work.flipGroup_cases` · line 2806 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.flipGroup_cases (g : OMA.A198014Work.flipGroup) : g = 1 ∨ g = OMA.A198014Work.flipSwap
```

- `OMA.A198014Work.involution_orbitRel` · line 2822 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.involution_orbitRel.{u_1} {α : Type u_1} (f : α → α) (hf : Function.Involutive f) (a b : α) :
  (MulAction.orbitRel OMA.A198014Work.flipGroup α) a b ↔ (OMA.A198014Work.involutionSetoid f hf) a b
```

- `OMA.A198014Work.involution_quotient_count` · line 2837 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.involution_quotient_count.{u_1} {α : Type u_1} [Finite α] (f : α → α) (hf : Function.Involutive f) :
  Nat.card α + Nat.card { a // f a = a } = 2 * Nat.card (Quotient (OMA.A198014Work.involutionSetoid f hf))
```

- `OMA.A198014Work.predicted_zero` · line 2888 · verified · axioms `propext`

```lean
OMA.A198014Work.predicted_zero : OMA.A198014Work.predicted 0 = 0
```

- `OMA.A198014Work.predicted_pos` · line 2890 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.predicted_pos {n : ℕ} (hn : 0 < n) : 0 < OMA.A198014Work.predicted n
```

- `OMA.A198014Work.predicted_rec` · line 2902 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.predicted_rec (n : ℕ) :
  ↑(OMA.A198014Work.predicted (n + 8)) - ↑(OMA.A198014Work.predicted (n + 7)) -
                  2 * ↑(OMA.A198014Work.predicted (n + 6)) +
                ↑(OMA.A198014Work.predicted (n + 5)) +
              2 * ↑(OMA.A198014Work.predicted (n + 4)) +
            ↑(OMA.A198014Work.predicted (n + 3)) -
          2 * ↑(OMA.A198014Work.predicted (n + 2)) -
        ↑(OMA.A198014Work.predicted (n + 1)) +
      ↑(OMA.A198014Work.predicted n) =
    0
```

- `OMA.A198014Work.predicted_series_identity` · line 2918 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.predicted_series_identity :
  OMA.A198014Work.predictedSeries *
      ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
    (3 * PowerSeries.X ^ 5 + 2 * PowerSeries.X ^ 4 + 5 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 2 + 6 * PowerSeries.X +
        2) *
      PowerSeries.X
```

- `OMA.A198014Work.series_eq_predicted_iff` · line 2956 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.series_eq_predicted_iff :
  OMA.S_oeis_a198014.series = OMA.A198014Work.predictedSeries ↔
    ∀ (n : ℕ),
      0 < n → Nat.card (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary n)) = OMA.A198014Work.predicted n
```

- `OMA.A198014Work.finite_of_count_formula` · line 2969 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.finite_of_count_formula
  (h :
    ∀ (n : ℕ),
      0 < n → Nat.card (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary n)) = OMA.A198014Work.predicted n)
  (n : ℕ) (hn : 0 < n) : Finite (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary n))
```

- `OMA.A198014Work.identity_iff_count_formula` · line 2974 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.identity_iff_count_formula :
  OMA.S_oeis_a198014.series *
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      (3 * PowerSeries.X ^ 5 + 2 * PowerSeries.X ^ 4 + 5 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 2 +
            6 * PowerSeries.X +
          2) *
        PowerSeries.X ↔
    ∀ (n : ℕ),
      0 < n → Nat.card (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary n)) = OMA.A198014Work.predicted n
```

- `OMA.A198014Work.target_iff_count_formula` · line 2990 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.target_iff_count_formula :
  (∀ (n : ℕ), 0 < n → Finite (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary n))) ∧
      OMA.S_oeis_a198014.series *
          ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
        (3 * PowerSeries.X ^ 5 + 2 * PowerSeries.X ^ 4 + 5 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 2 +
              6 * PowerSeries.X +
            2) *
          PowerSeries.X ↔
    ∀ (n : ℕ),
      0 < n → Nat.card (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary n)) = OMA.A198014Work.predicted n
```

- `OMA.A198014Work.reflectedCount_even` · line 3016 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.reflectedCount_even (n : ℕ) (h : n % 2 = 0) :
  OMA.A198014Work.reflectedCount n = n + (n + 1) / 3 + 2 * n / 3
```

- `OMA.A198014Work.reflectedCount_odd` · line 3025 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.reflectedCount_odd (n : ℕ) (h : n % 2 = 1) :
  OMA.A198014Work.reflectedCount n = (n + 1) / 2 + (n + 1) / 3 + (n + 3) / 6
```

- `OMA.A198014Work.instFiniteReflectionCode` · line 3040 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.instFiniteReflectionCode (n : ℕ) : Finite (OMA.A198014Work.ReflectionCode n)
```

- `OMA.A198014Work.card_ReflectionCode` · line 3044 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.card_ReflectionCode (n : ℕ) :
  Nat.card (OMA.A198014Work.ReflectionCode n) = OMA.A198014Work.reflectedCount n
```

- `OMA.A198014Work.predicted_double` · line 3054 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.predicted_double (n : ℕ) :
  2 * OMA.A198014Work.predicted n = OMA.A198014Work.markedCount n + OMA.A198014Work.reflectedCount n
```

- `OMA.A198014Work.forgetOrientation_surjective` · line 3100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.forgetOrientation_surjective (w : List ℕ) : Function.Surjective (OMA.A198014Work.forgetOrientation w)
```

- `OMA.A198014Work.classes_finite_of_oriented` · line 3106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.classes_finite_of_oriented (w : List ℕ) [Finite (OMA.A198014Work.OrientedClasses w)] :
  Finite (OMA.S_oeis_a198014.Classes w)
```

- `OMA.A198014Work.count_by_reflection` · line 3109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.count_by_reflection (w : List ℕ) [Finite (OMA.A198014Work.OrientedClasses w)] :
  Nat.card (OMA.A198014Work.OrientedClasses w) + Nat.card { c // OMA.A198014Work.reflectClass w c = c } =
    2 * Nat.card (OMA.S_oeis_a198014.Classes w)
```

- `OMA.A198014Work.markedCount_pos` · line 3119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.markedCount_pos {n : ℕ} (hn : 0 < n) : 0 < OMA.A198014Work.markedCount n
```

- `OMA.A198014Work.target_of_oriented_and_reflection_counts` · line 3125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.target_of_oriented_and_reflection_counts
  (hm :
    ∀ (n : ℕ),
      0 < n →
        Nat.card (OMA.A198014Work.OrientedClasses (OMA.S_oeis_a198014.boundary n)) = OMA.A198014Work.markedCount n)
  (hr :
    ∀ (n : ℕ),
      0 < n →
        Nat.card { c // OMA.A198014Work.reflectClass (OMA.S_oeis_a198014.boundary n) c = c } =
          OMA.A198014Work.reflectedCount n) :
  (∀ (n : ℕ), 0 < n → Finite (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary n))) ∧
    OMA.S_oeis_a198014.series *
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      (3 * PowerSeries.X ^ 5 + 2 * PowerSeries.X ^ 4 + 5 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 2 +
            6 * PowerSeries.X +
          2) *
        PowerSeries.X
```

- `OMA.A198014Work.firstOriented_chiral` · line 3150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.firstOriented_chiral :
  OMA.A198014Work.firstOriented ≠
    OMA.A198014Work.reflectClass (OMA.S_oeis_a198014.boundary 1) OMA.A198014Work.firstOriented
```

- `OMA.A198014Work.firstOriented_ne_second` · line 3154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.firstOriented_ne_second : OMA.A198014Work.firstOriented ≠ OMA.A198014Work.secondOriented
```

- `OMA.A198014Work.reflectedFirst_ne_second` · line 3158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.reflectedFirst_ne_second :
  OMA.A198014Work.reflectClass (OMA.S_oeis_a198014.boundary 1) OMA.A198014Work.firstOriented ≠
    OMA.A198014Work.secondOriented
```

- `OMA.A198014Work.secondOriented_fixed` · line 3164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.secondOriented_fixed :
  OMA.A198014Work.reflectClass (OMA.S_oeis_a198014.boundary 1) OMA.A198014Work.secondOriented =
    OMA.A198014Work.secondOriented
```

- `OMA.A198014Work.first_oriented_count_lower_bound` · line 3167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.first_oriented_count_lower_bound
  [Finite (OMA.A198014Work.OrientedClasses (OMA.S_oeis_a198014.boundary 1))] :
  3 ≤ Nat.card (OMA.A198014Work.OrientedClasses (OMA.S_oeis_a198014.boundary 1))
```

- `OMA.A198014Work.first_reflection_count_lower_bound` · line 3179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.first_reflection_count_lower_bound
  [Finite (OMA.A198014Work.OrientedClasses (OMA.S_oeis_a198014.boundary 1))] :
  1 ≤ Nat.card { c // OMA.A198014Work.reflectClass (OMA.S_oeis_a198014.boundary 1) c = c }
```

- `OMA.A198014Work.boundary_vertex_dart` · line 3194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundary_vertex_dart {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M)
  {d e : Fin M.size} (hv : M.turn.SameCycle e d) :
  d = e ∨ d = (Equiv.symm M.turn) e ∨ OMA.S_oeis_a198014.degree M e = 3 ∧ d = M.turn e
```

- `OMA.A198014Work.flip_turn_inverse` · line 3211 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.flip_turn_inverse {M : OMA.S_oeis_a198014.MapData} (hf : ∀ (d : Fin M.size), M.flip (M.flip d) = d)
  (e : Fin M.size) : M.flip ((Equiv.symm M.turn) e) = (Equiv.symm (OMA.S_oeis_a198014.face M)) e
```

- `OMA.A198014Work.edge_between_boundary_vertices` · line 3216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.edge_between_boundary_vertices {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hd : OMA.A198014Work.OnBoundary M d) (he : OMA.A198014Work.OnBoundary M (M.flip d)) :
  d ∈ OMA.S_oeis_a198014.outside M ∨ M.flip d ∈ OMA.S_oeis_a198014.outside M
```

- `OMA.A198014Work.onBoundary_of_outside` · line 3228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.onBoundary_of_outside {M : OMA.S_oeis_a198014.MapData} {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) : OMA.A198014Work.OnBoundary M d
```

- `OMA.A198014Work.onBoundary_sameCycle` · line 3231 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.onBoundary_sameCycle {M : OMA.S_oeis_a198014.MapData} {d e : Fin M.size}
  (hd : OMA.A198014Work.OnBoundary M d) (he : M.turn.SameCycle d e) : OMA.A198014Work.OnBoundary M e
```

- `OMA.A198014Work.inside_face_not_outside` · line 3236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.inside_face_not_outside {M : OMA.S_oeis_a198014.MapData} {d : Fin M.size}
  (hd : OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) d ∈ OMA.S_oeis_a198014.inside M) :
  d ∉ OMA.S_oeis_a198014.outside M
```

- `OMA.A198014Work.boundary_face_edge_at_vertex` · line 3242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundary_face_edge_at_vertex {M : OMA.S_oeis_a198014.MapData} {w : List ℕ}
  (h : OMA.S_oeis_a198014.IsPatch w M) {d : Fin M.size}
  (hd : OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) d ∈ OMA.S_oeis_a198014.inside M)
  (hb : OMA.A198014Work.OnBoundary M d) :
  M.flip d ∈ OMA.S_oeis_a198014.outside M ∨
    M.flip ((Equiv.symm (OMA.S_oeis_a198014.face M)) d) ∈ OMA.S_oeis_a198014.outside M
```

- `OMA.A198014Work.rim_onBoundary` · line 3268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.rim_onBoundary {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M)
  {d : Fin M.size} (hd : OMA.A198014Work.RimEdge M d) : OMA.A198014Work.OnBoundary M d
```

- `OMA.A198014Work.rim_no_single_gap` · line 3275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.rim_no_single_gap {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hi : OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) d ∈ OMA.S_oeis_a198014.inside M)
  (hp : OMA.A198014Work.RimEdge M ((Equiv.symm (OMA.S_oeis_a198014.face M)) d))
  (hs : OMA.A198014Work.RimEdge M ((OMA.S_oeis_a198014.face M) d)) : OMA.A198014Work.RimEdge M d
```

- `OMA.A198014Work.rim_no_single_edge` · line 3291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.rim_no_single_edge {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hd : OMA.A198014Work.RimEdge M d) :
  OMA.A198014Work.RimEdge M ((Equiv.symm (OMA.S_oeis_a198014.face M)) d) ∨
    OMA.A198014Work.RimEdge M ((OMA.S_oeis_a198014.face M) d)
```

- `OMA.A198014Work.consecutive_rim_edges` · line 3318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.consecutive_rim_edges {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M)
  {d : Fin M.size} (hd : OMA.A198014Work.RimEdge M d) (he : OMA.A198014Work.RimEdge M ((OMA.S_oeis_a198014.face M) d)) :
  OMA.S_oeis_a198014.degree M (M.flip d) = 2 ∧
    (OMA.S_oeis_a198014.face M) (M.flip ((OMA.S_oeis_a198014.face M) d)) = M.flip d
```

- `OMA.A198014Work.rim_no_four` · line 3329 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.rim_no_four {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) (d : Fin M.size)
  (h0 : OMA.A198014Work.RimEdge M d) (h1 : OMA.A198014Work.RimEdge M ((OMA.S_oeis_a198014.face M) d))
  (h2 : OMA.A198014Work.RimEdge M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d))) :
  ¬OMA.A198014Work.RimEdge M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)))
```

- `OMA.A198014Work.binary_rim_five` · line 3362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.binary_rim_five (b : Fin 5 → Bool) :
  OMA.A198014Work.BinaryRimPattern b → (∃ i, b i = true) → OMA.A198014Work.BinaryRimArc b
```

- `OMA.A198014Work.binary_rim_six` · line 3365 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.binary_rim_six (b : Fin 6 → Bool) :
  OMA.A198014Work.BinaryRimPattern b → (∃ i, b i = true) → OMA.A198014Work.BinaryRimArc b
```

- `OMA.A198014Work.fin56_one_add_one` · line 3374 · verified · axioms `propext`

```lean
OMA.A198014Work.fin56_one_add_one {k : ℕ} [NeZero k] (hk : k = 5 ∨ k = 6) : 1 + 1 = 2
```

- `OMA.A198014Work.fin56_two_add_one` · line 3377 · verified · axioms `propext`

```lean
OMA.A198014Work.fin56_two_add_one {k : ℕ} [NeZero k] (hk : k = 5 ∨ k = 6) : 2 + 1 = 3
```

- `OMA.A198014Work.orbit_pow_mod` · line 3380 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.orbit_pow_mod {s : ℕ} (r : Equiv.Perm (Fin s)) (d : Fin s) (i : ℕ) :
  (r ^ (i % (OMA.S_oeis_a198014.orbit r d).card)) d = (r ^ i) d
```

- `OMA.A198014Work.cycle_coordinate_step` · line 3385 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.cycle_coordinate_step {s k : ℕ} [NeZero k] (r : Equiv.Perm (Fin s)) (d : Fin s) (hk : 1 < k)
  (hc : (OMA.S_oeis_a198014.orbit r d).card = k) (i : Fin k) : (r ^ ↑(i + 1)) d = r ((r ^ ↑i) d)
```

- `OMA.A198014Work.rim_arc_coordinates` · line 3394 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.rim_arc_coordinates {M : OMA.S_oeis_a198014.MapData} {n k : ℕ} [NeZero k]
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hi : OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) d ∈ OMA.S_oeis_a198014.inside M)
  (hr : OMA.A198014Work.RimEdge M d) (hc : (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) d).card = k)
  (hk : k = 5 ∨ k = 6) :
  OMA.A198014Work.BinaryRimArc fun i => decide (OMA.A198014Work.RimEdge M ((OMA.S_oeis_a198014.face M ^ ↑i) d))
```

- `OMA.A198014Work.filter_orbit_image` · line 3437 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.filter_orbit_image {s : ℕ} (r : Equiv.Perm (Fin s)) (d : Fin s) (P : Fin s → Prop) [DecidablePred P] :
  Finset.filter P (OMA.S_oeis_a198014.orbit r d) = Finset.image (fun i => (r ^ ↑i) d) {i | P ((r ^ ↑i) d)}
```

- `OMA.A198014Work.inner_face_rim_arc` · line 3451 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.inner_face_rim_arc {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hi : OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) d ∈ OMA.S_oeis_a198014.inside M)
  (hr : OMA.A198014Work.RimEdge M d) :
  ∃ s,
    Finset.filter (OMA.A198014Work.RimEdge M) (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) d) =
        {s, (OMA.S_oeis_a198014.face M) s} ∨
      Finset.filter (OMA.A198014Work.RimEdge M) (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) d) =
        {s, (OMA.S_oeis_a198014.face M) s, (OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) s)}
```

- `OMA.A198014Work.fin56_arc_card` · line 3489 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.fin56_arc_card {k : ℕ} [NeZero k] (hk : k = 5 ∨ k = 6) (b : Fin k → Bool)
  (hb : OMA.A198014Work.BinaryRimArc b) : {i | b i = true}.card = 2 ∨ {i | b i = true}.card = 3
```

- `OMA.A198014Work.inner_face_rim_card` · line 3523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.inner_face_rim_card {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hi : OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) d ∈ OMA.S_oeis_a198014.inside M)
  (hr : OMA.A198014Work.RimEdge M d) :
  (Finset.filter (OMA.A198014Work.RimEdge M) (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) d)).card = 2 ∨
    (Finset.filter (OMA.A198014Work.RimEdge M) (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) d)).card = 3
```

- `OMA.A198014Work.ite_three_two_eq_two` · line 3545 · verified · axioms `propext`

```lean
OMA.A198014Work.ite_three_two_eq_two (P : Prop) [Decidable P] : (if P then 3 else 2) = 2 ↔ ¬P
```

- `OMA.A198014Work.boundary_corners_card` · line 3548 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.boundary_corners_card {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) :
  (OMA.A198014Work.boundaryCorners M).card = 3
```

- `OMA.A198014Work.inner_face_eq_of_mem` · line 3580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.inner_face_eq_of_mem {M : OMA.S_oeis_a198014.MapData} {F : Finset (Fin M.size)}
  (hF : F ∈ OMA.S_oeis_a198014.inside M) {d : Fin M.size} (hd : d ∈ F) :
  OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) d = F
```

- `OMA.A198014Work.inner_face_rim_card_cases` · line 3585 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.inner_face_rim_card_cases {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {F : Finset (Fin M.size)}
  (hF : F ∈ OMA.S_oeis_a198014.inside M) :
  (Finset.filter (OMA.A198014Work.RimEdge M) F).card = 0 ∨
    (Finset.filter (OMA.A198014Work.RimEdge M) F).card = 2 ∨ (Finset.filter (OMA.A198014Work.RimEdge M) F).card = 3
```

- `OMA.A198014Work.rim_union` · line 3597 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.rim_union {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M) :
  ((OMA.S_oeis_a198014.inside M).biUnion fun F => Finset.filter (OMA.A198014Work.RimEdge M) F) =
    Finset.image (⇑M.flip) (OMA.S_oeis_a198014.outside M)
```

- `OMA.A198014Work.sum_rim_card` · line 3608 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.sum_rim_card {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (h : OMA.S_oeis_a198014.IsPatch w M) :
  ∑ F ∈ OMA.S_oeis_a198014.inside M, (Finset.filter (OMA.A198014Work.RimEdge M) F).card =
    (OMA.S_oeis_a198014.outside M).card
```

- `OMA.A198014Work.exists_corner_of_three_rim` · line 3620 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.exists_corner_of_three_rim {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {F : Finset (Fin M.size)}
  (hF : F ∈ OMA.S_oeis_a198014.inside M) (h3 : (Finset.filter (OMA.A198014Work.RimEdge M) F).card = 3) :
  ∃ e ∈ OMA.A198014Work.boundaryCorners M, OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.flip e) = F
```

- `OMA.A198014Work.three_rim_faces_le_three` · line 3646 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.three_rim_faces_le_three {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) :
  (OMA.A198014Work.threeRimFaces M).card ≤ 3
```

- `OMA.A198014Work.hexagons_rim_lower_bound` · line 3666 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.hexagons_rim_lower_bound {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) :
  3 * n ≤ OMA.A198014Work.hexagons M + 1
```

- `OMA.A198014Work.outside_pow_ne` · line 3687 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.outside_pow_ne {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) {j : ℕ} (hj : 0 < j) (hjL : j < 6 * n + 7) :
  (OMA.S_oeis_a198014.face M ^ j) d ≠ d
```

- `OMA.A198014Work.corner_face_edges` · line 3697 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_face_edges {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {e : Fin M.size}
  (he : e ∈ OMA.A198014Work.boundaryCorners M) :
  Finset.filter (OMA.A198014Work.RimEdge M) (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.flip e)) =
    {M.flip ((OMA.S_oeis_a198014.face M) e), M.flip e, M.flip ((Equiv.symm (OMA.S_oeis_a198014.face M)) e)}
```

- `OMA.A198014Work.corner_face_unique` · line 3746 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_face_unique {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {e g : Fin M.size}
  (he : e ∈ OMA.A198014Work.boundaryCorners M) (hg : g ∈ OMA.A198014Work.boundaryCorners M)
  (hF :
    OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.flip e) =
      OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.flip g)) :
  e = g
```

- `OMA.A198014Work.corner_face_three` · line 3769 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_face_three {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {e : Fin M.size}
  (he : e ∈ OMA.A198014Work.boundaryCorners M) :
  OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.flip e) ∈ OMA.A198014Work.threeRimFaces M
```

- `OMA.A198014Work.three_rim_faces_card` · line 3786 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.three_rim_faces_card {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) :
  (OMA.A198014Work.threeRimFaces M).card = 3
```

- `OMA.A198014Work.rim_faces_card` · line 3801 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.rim_faces_card {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) :
  (OMA.A198014Work.rimFaces M).card = 3 * n + 2
```

- `OMA.A198014Work.rim_faces_hexagon_bound` · line 3819 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.rim_faces_hexagon_bound {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) :
  (OMA.A198014Work.rimFaces M).card ≤ OMA.A198014Work.hexagons M + 3
```

- `OMA.A198014Work.finite_of_finite_involution_quotient` · line 3830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.finite_of_finite_involution_quotient.{u_1} {α : Type u_1} (f : α → α) (hf : Function.Involutive f)
  [Finite (Quotient (OMA.A198014Work.involutionSetoid f hf))] : Finite α
```

- `OMA.A198014Work.oriented_finite_iff` · line 3848 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.oriented_finite_iff (w : List ℕ) :
  Finite (OMA.A198014Work.OrientedClasses w) ↔ Finite (OMA.S_oeis_a198014.Classes w)
```

- `OMA.A198014Work.reversing_automorphism_involutive` · line 3864 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.reversing_automorphism_involutive {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (hM : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) (h : Equiv.Perm (Fin M.size))
  (hf : ∀ (d : Fin M.size), h (M.flip d) = M.flip (h d))
  (ht : ∀ (d : Fin M.size), h (M.turn d) = (Equiv.symm M.turn) (h d))
  (hr : (OMA.S_oeis_a198014.face M).SameCycle (M.flip (h M.root)) M.root) : Function.Involutive ⇑h
```

- `OMA.A198014Work.reversing_automorphism_unique` · line 3885 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.reversing_automorphism_unique {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (hM : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) (h g : Equiv.Perm (Fin M.size))
  (hf : ∀ (d : Fin M.size), h (M.flip d) = M.flip (h d))
  (ht : ∀ (d : Fin M.size), h (M.turn d) = (Equiv.symm M.turn) (h d))
  (hr : (OMA.S_oeis_a198014.face M).SameCycle (M.flip (h M.root)) M.root)
  (gf : ∀ (d : Fin M.size), g (M.flip d) = M.flip (g d))
  (gt : ∀ (d : Fin M.size), g (M.turn d) = (Equiv.symm M.turn) (g d))
  (gr : (OMA.S_oeis_a198014.face M).SameCycle (M.flip (g M.root)) M.root) : h = g
```

- `OMA.A198014Work.reverse_index_sum` · line 3918 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.reverse_index_sum (n i : ℕ) (hi : i < 6 * n + 7) :
  (i + (6 * n + 6 - (4 * n + 4 + i) % (6 * n + 7))) % (6 * n + 7) = 2 * n + 2
```

- `OMA.A198014Work.mirror_canonical_start` · line 3933 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.mirror_canonical_start {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (hw : OMA.S_oeis_a198014.boundaryWord M d = OMA.S_oeis_a198014.boundary n) :
  (Equiv.symm M.turn) ((OMA.S_oeis_a198014.face M ^ (2 * n + 2)) d) ∈
      OMA.S_oeis_a198014.outside (OMA.A198014Work.mirror M) ∧
    OMA.S_oeis_a198014.boundaryWord (OMA.A198014Work.mirror M)
        ((Equiv.symm M.turn) ((OMA.S_oeis_a198014.face M ^ (2 * n + 2)) d)) =
      OMA.S_oeis_a198014.boundary n
```

- `OMA.A198014Work.reversing_canonical_image` · line 3965 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.reversing_canonical_image {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (hM : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) (h : Equiv.Perm (Fin M.size))
  (hf : ∀ (x : Fin M.size), h (M.flip x) = M.flip (h x))
  (ht : ∀ (x : Fin M.size), h (M.turn x) = (Equiv.symm M.turn) (h x))
  (hr : (OMA.S_oeis_a198014.face M).SameCycle (M.flip (h M.root)) M.root) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (hw : OMA.S_oeis_a198014.boundaryWord M d = OMA.S_oeis_a198014.boundary n) :
  M.turn (h d) = (OMA.S_oeis_a198014.face M ^ (2 * n + 2)) d
```

- `OMA.A198014Work.reversing_boundary_step` · line 3977 · verified · axioms `Quot.sound`

```lean
OMA.A198014Work.reversing_boundary_step {M : OMA.S_oeis_a198014.MapData} (h : Equiv.Perm (Fin M.size))
  (hf : ∀ (x : Fin M.size), M.flip (M.flip x) = x) (hflip : ∀ (x : Fin M.size), h (M.flip x) = M.flip (h x))
  (ht : ∀ (x : Fin M.size), h (M.turn x) = (Equiv.symm M.turn) (h x)) (d : Fin M.size) :
  M.turn (h ((OMA.S_oeis_a198014.face M) d)) = (Equiv.symm (OMA.S_oeis_a198014.face M)) (M.turn (h d))
```

- `OMA.A198014Work.reversing_fixed_boundary_vertex` · line 3987 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.reversing_fixed_boundary_vertex {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (hM : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) (h : Equiv.Perm (Fin M.size))
  (hf : ∀ (x : Fin M.size), h (M.flip x) = M.flip (h x))
  (ht : ∀ (x : Fin M.size), h (M.turn x) = (Equiv.symm M.turn) (h x))
  (hr : (OMA.S_oeis_a198014.face M).SameCycle (M.flip (h M.root)) M.root) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (hw : OMA.S_oeis_a198014.boundaryWord M d = OMA.S_oeis_a198014.boundary n) :
  M.turn (h ((OMA.S_oeis_a198014.face M ^ (n + 1)) d)) = (OMA.S_oeis_a198014.face M ^ (n + 1)) d
```

- `OMA.A198014Work.reflection_index_unique` · line 4011 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A198014Work.reflection_index_unique (n i : ℕ) (hi : i < 6 * n + 7) (hh : (i + i) % (6 * n + 7) = 2 * n + 2) :
  i = n + 1
```

- `OMA.A198014Work.reversing_fixed_boundary_vertex_unique` · line 4019 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.reversing_fixed_boundary_vertex_unique {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (hM : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) (h : Equiv.Perm (Fin M.size))
  (hf : ∀ (x : Fin M.size), h (M.flip x) = M.flip (h x))
  (ht : ∀ (x : Fin M.size), h (M.turn x) = (Equiv.symm M.turn) (h x))
  (hr : (OMA.S_oeis_a198014.face M).SameCycle (M.flip (h M.root)) M.root) {d e : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (hw : OMA.S_oeis_a198014.boundaryWord M d = OMA.S_oeis_a198014.boundary n)
  (he : e ∈ OMA.S_oeis_a198014.outside M) (hefix : M.turn (h e) = e) : e = (OMA.S_oeis_a198014.face M ^ (n + 1)) d
```

- `OMA.A198014Work.axis_vertex_degree` · line 4046 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.axis_vertex_degree {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (hM : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (hw : OMA.S_oeis_a198014.boundaryWord M d = OMA.S_oeis_a198014.boundary n) :
  OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ (n + 1)) d) = if n % 2 = 1 then 3 else 2
```

- `OMA.A198014Work.reversing_fixed_boundary_edge` · line 4054 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.reversing_fixed_boundary_edge {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (hM : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) (h : Equiv.Perm (Fin M.size))
  (hf : ∀ (x : Fin M.size), h (M.flip x) = M.flip (h x))
  (ht : ∀ (x : Fin M.size), h (M.turn x) = (Equiv.symm M.turn) (h x))
  (hr : (OMA.S_oeis_a198014.face M).SameCycle (M.flip (h M.root)) M.root) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (hw : OMA.S_oeis_a198014.boundaryWord M d = OMA.S_oeis_a198014.boundary n) :
  h ((OMA.S_oeis_a198014.face M ^ (4 * n + 4)) d) = M.flip ((OMA.S_oeis_a198014.face M ^ (4 * n + 4)) d)
```

- `OMA.A198014Work.deleteCyclePoint_fixed` · line 4093 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCyclePoint_fixed.{u_1} {α : Type u_1} [DecidableEq α] (p : Equiv.Perm α) (x : α) :
  (OMA.A198014Work.deleteCyclePoint p x) x = x
```

- `OMA.A198014Work.deleteCyclePoint_apply` · line 4096 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCyclePoint_apply.{u_1} {α : Type u_1} [DecidableEq α] (p : Equiv.Perm α) (x y : α) (hy : y ≠ x) :
  (OMA.A198014Work.deleteCyclePoint p x) y = if p y = x then p x else p y
```

- `OMA.A198014Work.collapsed_step_sameCycle` · line 4106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.collapsed_step_sameCycle.{u_1} {α : Type u_1} [DecidableEq α] (p : Equiv.Perm α) (x y : α) :
  (OMA.A198014Work.deleteCyclePoint p x).SameCycle (OMA.A198014Work.collapseCyclePoint p x y)
    (OMA.A198014Work.collapseCyclePoint p x (p y))
```

- `OMA.A198014Work.delete_step_sameCycle` · line 4115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.delete_step_sameCycle.{u_1} {α : Type u_1} [DecidableEq α] (p : Equiv.Perm α) (x y : α) :
  p.SameCycle y ((OMA.A198014Work.deleteCyclePoint p x) y)
```

- `OMA.A198014Work.deleteCyclePoint_sameCycle` · line 4126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCyclePoint_sameCycle {s : ℕ} (p : Equiv.Perm (Fin s)) (x : Fin s) {y z : Fin s} (hy : y ≠ x)
  (hz : z ≠ x) : (OMA.A198014Work.deleteCyclePoint p x).SameCycle y z ↔ p.SameCycle y z
```

- `OMA.A198014Work.deleteCyclePointRestrict_sameCycle` · line 4164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCyclePointRestrict_sameCycle {s : ℕ} (p : Equiv.Perm (Fin s)) (x : Fin s) (y z : { y // y ≠ x }) :
  (OMA.A198014Work.deleteCyclePointRestrict p x).SameCycle y z ↔ p.SameCycle ↑y ↑z
```

- `OMA.A198014Work.deleteCyclePoint_preserves_fixed` · line 4180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCyclePoint_preserves_fixed.{u_1} {α : Type u_1} [DecidableEq α] (p : Equiv.Perm α) (x y : α)
  (hy : p y = y) : (OMA.A198014Work.deleteCyclePoint p x) y = y
```

- `OMA.A198014Work.deleteCyclePoints_preserves_fixed` · line 4187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCyclePoints_preserves_fixed.{u_1} {α : Type u_1} [DecidableEq α] (xs : List α) (p : Equiv.Perm α)
  (y : α) (hy : p y = y) : (OMA.A198014Work.deleteCyclePoints xs p) y = y
```

- `OMA.A198014Work.deleteCyclePoints_fixed` · line 4193 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCyclePoints_fixed.{u_1} {α : Type u_1} [DecidableEq α] (xs : List α) (p : Equiv.Perm α) {y : α}
  (hy : y ∈ xs) : (OMA.A198014Work.deleteCyclePoints xs p) y = y
```

- `OMA.A198014Work.deleteCyclePoints_mem_iff` · line 4202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCyclePoints_mem_iff.{u_1} {α : Type u_1} [DecidableEq α] (xs : List α) (p : Equiv.Perm α)
  (y : α) : (OMA.A198014Work.deleteCyclePoints xs p) y ∈ xs ↔ y ∈ xs
```

- `OMA.A198014Work.deleteCyclePoints_sameCycle` · line 4212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCyclePoints_sameCycle {s : ℕ} (xs : List (Fin s)) (p : Equiv.Perm (Fin s)) {y z : Fin s}
  (hy : y ∉ xs) (hz : z ∉ xs) : (OMA.A198014Work.deleteCyclePoints xs p).SameCycle y z ↔ p.SameCycle y z
```

- `OMA.A198014Work.deleteCyclePointsRestrict_sameCycle` · line 4228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCyclePointsRestrict_sameCycle {s : ℕ} (xs : List (Fin s)) (p : Equiv.Perm (Fin s))
  (y z : { y // y ∉ xs }) : (OMA.A198014Work.deleteCyclePointsRestrict xs p).SameCycle y z ↔ p.SameCycle ↑y ↑z
```

- `OMA.A198014Work.deleteCyclePoints_apply_of_retained` · line 4234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCyclePoints_apply_of_retained.{u_1} {α : Type u_1} [DecidableEq α] (xs : List α)
  (p : Equiv.Perm α) {y : α} (hy : y ∉ xs) (hpy : p y ∉ xs) : (OMA.A198014Work.deleteCyclePoints xs p) y = p y
```

- `OMA.A198014Work.deleteCyclePoints_skip_one` · line 4247 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCyclePoints_skip_one.{u_1} {α : Type u_1} [DecidableEq α] (xs : List α) (p : Equiv.Perm α) {y : α}
  (hy : y ∉ xs) (hpy : p y ∈ xs) (hppy : p (p y) ∉ xs) : (OMA.A198014Work.deleteCyclePoints xs p) y = p (p y)
```

- `OMA.A198014Work.trimDart_injective` · line 4294 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimDart_injective (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size)) :
  Function.Injective (OMA.A198014Work.trimDart M xs)
```

- `OMA.A198014Work.trimDart_retained` · line 4298 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimDart_retained (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (d : Fin (Fintype.card (OMA.A198014Work.RetainedDarts M xs))) : OMA.A198014Work.trimDart M xs d ∉ xs
```

- `OMA.A198014Work.trimDart_flip` · line 4302 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimDart_flip (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d : Fin (OMA.A198014Work.trimMap M xs hf r).size) :
  OMA.A198014Work.trimDart M xs ((OMA.A198014Work.trimMap M xs hf r).flip d) = M.flip (OMA.A198014Work.trimDart M xs d)
```

- `OMA.A198014Work.conjugated_sameCycle` · line 4308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.conjugated_sameCycle.{u_1, u_2} {α : Type u_1} {β : Type u_2} [Finite α] [Finite β] (e : α ≃ β)
  (p : Equiv.Perm α) (a b : β) :
  Equiv.Perm.SameCycle (e.symm.trans (Equiv.trans p e)) a b ↔ p.SameCycle (e.symm a) (e.symm b)
```

- `OMA.A198014Work.trimDart_turn_cycle` · line 4320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimDart_turn_cycle (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d e : Fin (OMA.A198014Work.trimMap M xs hf r).size) :
  (OMA.A198014Work.trimMap M xs hf r).turn.SameCycle d e ↔
    M.turn.SameCycle (OMA.A198014Work.trimDart M xs d) (OMA.A198014Work.trimDart M xs e)
```

- `OMA.A198014Work.trimMap_flip` · line 4327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimMap_flip {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (hM : OMA.S_oeis_a198014.IsPatch w M)
  (xs : List (Fin M.size)) (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d : Fin (OMA.A198014Work.trimMap M xs hf r).size) :
  (OMA.A198014Work.trimMap M xs hf r).flip ((OMA.A198014Work.trimMap M xs hf r).flip d) = d ∧
    (OMA.A198014Work.trimMap M xs hf r).flip d ≠ d
```

- `OMA.A198014Work.trimMap_no_loops` · line 4339 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimMap_no_loops {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (hM : OMA.S_oeis_a198014.IsPatch w M)
  (xs : List (Fin M.size)) (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d : Fin (OMA.A198014Work.trimMap M xs hf r).size) :
  ¬(OMA.A198014Work.trimMap M xs hf r).turn.SameCycle d ((OMA.A198014Work.trimMap M xs hf r).flip d)
```

- `OMA.A198014Work.trimMap_simple` · line 4346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimMap_simple {M : OMA.S_oeis_a198014.MapData} {w : List ℕ} (hM : OMA.S_oeis_a198014.IsPatch w M)
  (xs : List (Fin M.size)) (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d e : Fin (OMA.A198014Work.trimMap M xs hf r).size) :
  (OMA.A198014Work.trimMap M xs hf r).turn.SameCycle d e →
    (OMA.A198014Work.trimMap M xs hf r).turn.SameCycle ((OMA.A198014Work.trimMap M xs hf r).flip d)
        ((OMA.A198014Work.trimMap M xs hf r).flip e) →
      d = e
```

- `OMA.A198014Work.trimMap_degree_le` · line 4355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimMap_degree_le (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d : Fin (OMA.A198014Work.trimMap M xs hf r).size) :
  OMA.S_oeis_a198014.degree (OMA.A198014Work.trimMap M xs hf r) d ≤
    OMA.S_oeis_a198014.degree M (OMA.A198014Work.trimDart M xs d)
```

- `OMA.A198014Work.trimMap_adjacent` · line 4367 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimMap_adjacent (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d e : Fin (OMA.A198014Work.trimMap M xs hf r).size) :
  OMA.S_oeis_a198014.adjacent (OMA.A198014Work.trimMap M xs hf r) d e ↔
    OMA.S_oeis_a198014.adjacent M (OMA.A198014Work.trimDart M xs d) (OMA.A198014Work.trimDart M xs e)
```

- `OMA.A198014Work.trimMap_avoiding` · line 4378 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimMap_avoiding (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (v d e : Fin (OMA.A198014Work.trimMap M xs hf r).size) :
  OMA.S_oeis_a198014.avoiding (OMA.A198014Work.trimMap M xs hf r) v d e ↔
    OMA.S_oeis_a198014.avoiding M (OMA.A198014Work.trimDart M xs v) (OMA.A198014Work.trimDart M xs d)
      (OMA.A198014Work.trimDart M xs e)
```

- `OMA.A198014Work.trimMap_orbit_image` · line 4385 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimMap_orbit_image (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d : Fin (OMA.A198014Work.trimMap M xs hf r).size) :
  Finset.image (OMA.A198014Work.trimDart M xs) (OMA.S_oeis_a198014.orbit (OMA.A198014Work.trimMap M xs hf r).turn d) =
    {e ∈ OMA.S_oeis_a198014.orbit M.turn (OMA.A198014Work.trimDart M xs d) | e ∉ xs}
```

- `OMA.A198014Work.trimMap_degree` · line 4401 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimMap_degree (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d : Fin (OMA.A198014Work.trimMap M xs hf r).size) :
  OMA.S_oeis_a198014.degree (OMA.A198014Work.trimMap M xs hf r) d =
    {e ∈ OMA.S_oeis_a198014.orbit M.turn (OMA.A198014Work.trimDart M xs d) | e ∉ xs}.card
```

- `OMA.A198014Work.trimMap_size` · line 4409 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimMap_size (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs) :
  (OMA.A198014Work.trimMap M xs hf r).size = M.size - xs.toFinset.card
```

- `OMA.A198014Work.outside_flip_not_outside` · line 4429 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.outside_flip_not_outside {M : OMA.S_oeis_a198014.MapData} {w : List ℕ}
  (h : OMA.S_oeis_a198014.IsPatch w M) {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a198014.outside M) :
  M.flip d ∉ OMA.S_oeis_a198014.outside M
```

- `OMA.A198014Work.corner_edges_outside` · line 4434 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_edges_outside {M : OMA.S_oeis_a198014.MapData} {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) : OMA.A198014Work.cornerBoundaryEdges M d ⊆ OMA.S_oeis_a198014.outside M
```

- `OMA.A198014Work.corner_deleted_flip` · line 4443 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_deleted_flip {M : OMA.S_oeis_a198014.MapData} (hf : ∀ (e : Fin M.size), M.flip (M.flip e) = e)
  (d e : Fin M.size) : M.flip e ∈ OMA.A198014Work.cornerDeleted M d ↔ e ∈ OMA.A198014Work.cornerDeleted M d
```

- `OMA.A198014Work.corner_edges_card` · line 4454 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_edges_card {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) : (OMA.A198014Work.cornerBoundaryEdges M d).card = 3
```

- `OMA.A198014Work.corner_deleted_card` · line 4461 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_deleted_card {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) : (OMA.A198014Work.cornerDeleted M d).toFinset.card = 6
```

- `OMA.A198014Work.corner_deleted_root_retained` · line 4471 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_deleted_root_retained {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) : (OMA.S_oeis_a198014.face M ^ 3) d ∉ OMA.A198014Work.cornerDeleted M d
```

- `OMA.A198014Work.deleteCornerMap_size` · line 4496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCornerMap_size {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) : (OMA.A198014Work.deleteCornerMap h hd).size = M.size - 6
```

- `OMA.A198014Work.trimDart_turn` · line 4506 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimDart_turn (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d : Fin (OMA.A198014Work.trimMap M xs hf r).size) :
  OMA.A198014Work.trimDart M xs ((OMA.A198014Work.trimMap M xs hf r).turn d) =
    (OMA.A198014Work.deleteCyclePoints xs M.turn) (OMA.A198014Work.trimDart M xs d)
```

- `OMA.A198014Work.trimDart_face_of_retained` · line 4513 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimDart_face_of_retained (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d : Fin (OMA.A198014Work.trimMap M xs hf r).size)
  (hkeep : (OMA.S_oeis_a198014.face M) (OMA.A198014Work.trimDart M xs d) ∉ xs) :
  OMA.A198014Work.trimDart M xs ((OMA.S_oeis_a198014.face (OMA.A198014Work.trimMap M xs hf r)) d) =
    (OMA.S_oeis_a198014.face M) (OMA.A198014Work.trimDart M xs d)
```

- `OMA.A198014Work.trimDart_face_pow` · line 4523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimDart_face_pow (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d : Fin (OMA.A198014Work.trimMap M xs hf r).size)
  (hkeep : ∀ e ∈ OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (OMA.A198014Work.trimDart M xs d), e ∉ xs)
  (k : ℕ) :
  OMA.A198014Work.trimDart M xs ((OMA.S_oeis_a198014.face (OMA.A198014Work.trimMap M xs hf r) ^ k) d) =
    (OMA.S_oeis_a198014.face M ^ k) (OMA.A198014Work.trimDart M xs d)
```

- `OMA.A198014Work.trimDart_face_cycle_of_retained` · line 4537 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimDart_face_cycle_of_retained (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d e : Fin (OMA.A198014Work.trimMap M xs hf r).size)
  (hkeep : ∀ a ∈ OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (OMA.A198014Work.trimDart M xs d), a ∉ xs) :
  (OMA.S_oeis_a198014.face (OMA.A198014Work.trimMap M xs hf r)).SameCycle d e ↔
    (OMA.S_oeis_a198014.face M).SameCycle (OMA.A198014Work.trimDart M xs d) (OMA.A198014Work.trimDart M xs e)
```

- `OMA.A198014Work.trimMap_face_orbit_image` · line 4555 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimMap_face_orbit_image (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d : Fin (OMA.A198014Work.trimMap M xs hf r).size)
  (hkeep : ∀ a ∈ OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (OMA.A198014Work.trimDart M xs d), a ∉ xs) :
  Finset.image (OMA.A198014Work.trimDart M xs)
      (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face (OMA.A198014Work.trimMap M xs hf r)) d) =
    OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (OMA.A198014Work.trimDart M xs d)
```

- `OMA.A198014Work.trimMap_face_card` · line 4572 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimMap_face_card (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d : Fin (OMA.A198014Work.trimMap M xs hf r).size)
  (hkeep : ∀ a ∈ OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (OMA.A198014Work.trimDart M xs d), a ∉ xs) :
  (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face (OMA.A198014Work.trimMap M xs hf r)) d).card =
    (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (OMA.A198014Work.trimDart M xs d)).card
```

- `OMA.A198014Work.trimDart_face_skip_one` · line 4580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.trimDart_face_skip_one (M : OMA.S_oeis_a198014.MapData) (xs : List (Fin M.size))
  (hf : ∀ (d : Fin M.size), M.flip d ∈ xs ↔ d ∈ xs) (r : OMA.A198014Work.RetainedDarts M xs)
  (d : Fin (OMA.A198014Work.trimMap M xs hf r).size)
  (hdel : (OMA.S_oeis_a198014.face M) (OMA.A198014Work.trimDart M xs d) ∈ xs)
  (hkeep : M.turn ((OMA.S_oeis_a198014.face M) (OMA.A198014Work.trimDart M xs d)) ∉ xs) :
  OMA.A198014Work.trimDart M xs ((OMA.S_oeis_a198014.face (OMA.A198014Work.trimMap M xs hf r)) d) =
    M.turn ((OMA.S_oeis_a198014.face M) (OMA.A198014Work.trimDart M xs d))
```

- `OMA.A198014Work.corner_deleted_faces` · line 4598 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_deleted_faces {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (h1 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2)
  (h2 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) = 2) {e : Fin M.size}
  (he : e ∈ OMA.A198014Work.cornerDeleted M d) :
  e ∈ OMA.S_oeis_a198014.outside M ∨ e ∈ OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.flip d)
```

- `OMA.A198014Work.corner_other_face_retained` · line 4625 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_other_face_retained {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (h1 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2)
  (h2 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) = 2)
  {F : Finset (Fin M.size)} (hF : F ∈ OMA.S_oeis_a198014.inside M)
  (hne : F ≠ OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.flip d)) {e : Fin M.size} (he : e ∈ F) :
  e ∉ OMA.A198014Work.cornerDeleted M d
```

- `OMA.A198014Work.deleteCornerMap_other_face_card` · line 4639 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCornerMap_other_face_card {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (h1 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2)
  (h2 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) = 2)
  (e : Fin (OMA.A198014Work.deleteCornerMap h hd).size)
  (hF :
    OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M)
        (OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d) e) ∈
      OMA.S_oeis_a198014.inside M)
  (hne :
    OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M)
        (OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d) e) ≠
      OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.flip d)) :
  (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face (OMA.A198014Work.deleteCornerMap h hd)) e).card =
    (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M)
        (OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d) e)).card
```

- `OMA.A198014Work.corner_deleted_neither_outside` · line 4657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_deleted_neither_outside {M : OMA.S_oeis_a198014.MapData} {w : List ℕ}
  (h : OMA.S_oeis_a198014.IsPatch w M) {d e : Fin M.size} (hd : d ∈ OMA.S_oeis_a198014.outside M)
  (he : e ∉ OMA.S_oeis_a198014.outside M) (hef : M.flip e ∉ OMA.S_oeis_a198014.outside M) :
  e ∉ OMA.A198014Work.cornerDeleted M d
```

- `OMA.A198014Work.corner_spokes_retained` · line 4668 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_spokes_retained {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d e : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (he : e ∈ OMA.S_oeis_a198014.outside M)
  (he3 : OMA.S_oeis_a198014.degree M e = 3) :
  M.turn e ∉ OMA.A198014Work.cornerDeleted M d ∧ M.flip (M.turn e) ∉ OMA.A198014Work.cornerDeleted M d
```

- `OMA.A198014Work.deleteCornerMap_first_junction` · line 4678 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCornerMap_first_junction {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (hd3 : OMA.S_oeis_a198014.degree M d = 3)
  (z : Fin (OMA.A198014Work.deleteCornerMap h hd).size)
  (hz : (OMA.S_oeis_a198014.face M) (OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d) z) = d) :
  OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d)
      ((OMA.S_oeis_a198014.face (OMA.A198014Work.deleteCornerMap h hd)) z) =
    M.turn d
```

- `OMA.A198014Work.deleteCornerMap_second_junction` · line 4692 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCornerMap_second_junction {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (he3 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ 3) d) = 3)
  (z : Fin (OMA.A198014Work.deleteCornerMap h hd).size)
  (hz :
    OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d) z =
      M.flip (M.turn ((OMA.S_oeis_a198014.face M ^ 3) d))) :
  OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d)
      ((OMA.S_oeis_a198014.face (OMA.A198014Work.deleteCornerMap h hd)) z) =
    (OMA.S_oeis_a198014.face M ^ 3) d
```

- `OMA.A198014Work.face_apply_pow` · line 4724 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.face_apply_pow (M : OMA.S_oeis_a198014.MapData) (d : Fin M.size) (i : ℕ) :
  (OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M ^ i) d) = (OMA.S_oeis_a198014.face M ^ (i + 1)) d
```

- `OMA.A198014Work.outside_powers_injective_nat` · line 4728 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.outside_powers_injective_nat {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) {i j : ℕ} (hi : i < 6 * n + 7) (hj : j < 6 * n + 7)
  (he : (OMA.S_oeis_a198014.face M ^ i) d = (OMA.S_oeis_a198014.face M ^ j) d) : i = j
```

- `OMA.A198014Work.corner_outer_retained` · line 4735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.corner_outer_retained {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) {i : ℕ} (hi : 3 ≤ i) (hiL : i < 6 * n + 7) :
  (OMA.S_oeis_a198014.face M ^ i) d ∉ OMA.A198014Work.cornerDeleted M d
```

- `OMA.A198014Work.deleteCornerMap_root_embed` · line 4753 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCornerMap_root_embed {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) :
  OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d) (OMA.A198014Work.deleteCornerMap h hd).root =
    (OMA.S_oeis_a198014.face M ^ 3) d
```

- `OMA.A198014Work.deleteCornerMap_outer_walk` · line 4758 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCornerMap_outer_walk {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (i : ℕ) :
  i ≤ 6 * n + 3 →
    OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d)
        ((OMA.S_oeis_a198014.face (OMA.A198014Work.deleteCornerMap h hd) ^ i)
          (OMA.A198014Work.deleteCornerMap h hd).root) =
      (OMA.S_oeis_a198014.face M ^ (i + 3)) d
```

- `OMA.A198014Work.deleteCornerMap_pentagonal_walk` · line 4780 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCornerMap_pentagonal_walk {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (h0 : OMA.S_oeis_a198014.degree M d = 3)
  (h1 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2)
  (h2 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) = 2)
  (h3 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ 3) d) = 3)
  (h5 : (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.turn d)).card = 5) :
  OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d)
        ((OMA.S_oeis_a198014.face (OMA.A198014Work.deleteCornerMap h hd) ^ (6 * n + 4))
          (OMA.A198014Work.deleteCornerMap h hd).root) =
      M.turn d ∧
    OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d)
          ((OMA.S_oeis_a198014.face (OMA.A198014Work.deleteCornerMap h hd) ^ (6 * n + 5))
            (OMA.A198014Work.deleteCornerMap h hd).root) =
        M.flip (M.turn ((OMA.S_oeis_a198014.face M ^ 3) d)) ∧
      (OMA.S_oeis_a198014.face (OMA.A198014Work.deleteCornerMap h hd) ^ (6 * n + 6))
            (OMA.A198014Work.deleteCornerMap h hd).root =
          (OMA.A198014Work.deleteCornerMap h hd).root ∧
        ∀ (j : ℕ),
          0 < j →
            j < 6 * n + 6 →
              (OMA.S_oeis_a198014.face (OMA.A198014Work.deleteCornerMap h hd) ^ j)
                  (OMA.A198014Work.deleteCornerMap h hd).root ≠
                (OMA.A198014Work.deleteCornerMap h hd).root
```

- `OMA.A198014Work.deleteCornerMap_pentagonal_period` · line 4841 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCornerMap_pentagonal_period {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (h0 : OMA.S_oeis_a198014.degree M d = 3)
  (h1 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2)
  (h2 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) = 2)
  (h3 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ 3) d) = 3)
  (h5 : (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.turn d)).card = 5) :
  (OMA.S_oeis_a198014.face (OMA.A198014Work.deleteCornerMap h hd) ^ (6 * n + 6))
        (OMA.A198014Work.deleteCornerMap h hd).root =
      (OMA.A198014Work.deleteCornerMap h hd).root ∧
    ∀ (j : ℕ),
      0 < j →
        j < 6 * n + 6 →
          (OMA.S_oeis_a198014.face (OMA.A198014Work.deleteCornerMap h hd) ^ j)
              (OMA.A198014Work.deleteCornerMap h hd).root ≠
            (OMA.A198014Work.deleteCornerMap h hd).root
```

- `OMA.A198014Work.deleteCornerMap_pentagonal_outside_card` · line 4851 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCornerMap_pentagonal_outside_card {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (h0 : OMA.S_oeis_a198014.degree M d = 3)
  (h1 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2)
  (h2 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) = 2)
  (h3 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ 3) d) = 3)
  (h5 : (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.turn d)).card = 5) :
  (OMA.S_oeis_a198014.outside (OMA.A198014Work.deleteCornerMap h hd)).card = 6 * n + 6
```

- `OMA.A198014Work.deleteCornerMap_outside_cases` · line 4873 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCornerMap_outside_cases {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (h0 : OMA.S_oeis_a198014.degree M d = 3)
  (h1 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2)
  (h2 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) = 2)
  (h3 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ 3) d) = 3)
  (h5 : (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.turn d)).card = 5)
  {e : Fin (OMA.A198014Work.deleteCornerMap h hd).size}
  (he : e ∈ OMA.S_oeis_a198014.outside (OMA.A198014Work.deleteCornerMap h hd)) :
  OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d) e ∈ OMA.S_oeis_a198014.outside M ∨
    OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d) e = M.turn d ∨
      OMA.A198014Work.trimDart M (OMA.A198014Work.cornerDeleted M d) e =
        M.flip (M.turn ((OMA.S_oeis_a198014.face M ^ 3) d))
```

- `OMA.A198014Work.deleteCornerMap_outside_vertex_unique` · line 4896 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.deleteCornerMap_outside_vertex_unique {M : OMA.S_oeis_a198014.MapData} {n : ℕ}
  (h : OMA.S_oeis_a198014.IsPatch (OMA.S_oeis_a198014.boundary n) M) (hn : 0 < n) {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a198014.outside M) (h0 : OMA.S_oeis_a198014.degree M d = 3)
  (h1 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) d) = 2)
  (h2 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M) ((OMA.S_oeis_a198014.face M) d)) = 2)
  (h3 : OMA.S_oeis_a198014.degree M ((OMA.S_oeis_a198014.face M ^ 3) d) = 3)
  (h5 : (OMA.S_oeis_a198014.orbit (OMA.S_oeis_a198014.face M) (M.turn d)).card = 5)
  {e f : Fin (OMA.A198014Work.deleteCornerMap h hd).size}
  (he : e ∈ OMA.S_oeis_a198014.outside (OMA.A198014Work.deleteCornerMap h hd))
  (hf : f ∈ OMA.S_oeis_a198014.outside (OMA.A198014Work.deleteCornerMap h hd))
  (hv : (OMA.A198014Work.deleteCornerMap h hd).turn.SameCycle e f) : e = f
```

- `OMA.A198014Work.patchOne_two_outside` · line 4948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.patchOne_two_outside : 2 ∈ OMA.S_oeis_a198014.outside OMA.A198014Work.patchOne
```

- `OMA.A198014Work.cutOne_three_degree_twos` · line 4954 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.cutOne_three_degree_twos :
  OMA.S_oeis_a198014.degree OMA.A198014Work.cutOne OMA.A198014Work.cutOne.root = 2 ∧
    OMA.S_oeis_a198014.degree OMA.A198014Work.cutOne
          ((OMA.S_oeis_a198014.face OMA.A198014Work.cutOne) OMA.A198014Work.cutOne.root) =
        2 ∧
      OMA.S_oeis_a198014.degree OMA.A198014Work.cutOne
          ((OMA.S_oeis_a198014.face OMA.A198014Work.cutOne)
            ((OMA.S_oeis_a198014.face OMA.A198014Work.cutOne) OMA.A198014Work.cutOne.root)) =
        2
```

- `OMA.A198014Work.cutOne_not_strict_boundary_pattern` · line 4967 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A198014Work.cutOne_not_strict_boundary_pattern :
  ¬∀ d ∈ OMA.S_oeis_a198014.outside OMA.A198014Work.cutOne,
      OMA.S_oeis_a198014.degree OMA.A198014Work.cutOne d = 2 →
        OMA.S_oeis_a198014.degree OMA.A198014Work.cutOne ((OMA.S_oeis_a198014.face OMA.A198014Work.cutOne) d) = 2 →
          OMA.S_oeis_a198014.degree OMA.A198014Work.cutOne
              ((OMA.S_oeis_a198014.face OMA.A198014Work.cutOne) ((OMA.S_oeis_a198014.face OMA.A198014Work.cutOne) d)) ≠
            2
```

## Beaten and unfiled work

- [`oeis-a198014.lean`](unfiled/oeis-a198014.lean) · unfiled · Proof attempt for A198014: Number of isomorphism classes of nanocones with 3 pentagons and a nearsymmetric boundary of length n. · `type_of% @OMA.S_oeis_a198014.main` · **rejected · unsolved goals** · axioms unavailable · Unknown (no submission recorded)
