# oeis-a197988

A197988: Number of isomorphism classes of nanocones with 3 pentagons and a symmetric boundary of length n.

[Left to Solve](https://lefttosolve.com/p/oeis-a197988) · [OEIS A197988](https://oeis.org/A197988)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T09:22:09Z
- Time spent · 150 min
- Outcome · released (formalization)

**Approach.** Audit the rotation-system axioms by Euler counting; classify the n=1 maps directly; certify distinct n=2 maps; prove boundary-symmetry rigidity and the four automorphism profiles; derive the marked and reflection strip counts by finite sums and formal power-series identities; reduce the target to the actual symmetry-weighted class totals.

**Where it broke.** The missing step is the exhaustive map-to-strip classification: direct-isomorphism classes of IsPatch (boundary n) maps with a selected directed break-edge must admit unique finite strip encodings, compatible with rotations and reflection of the marking; every valid encoding must reconstruct exactly one marked isomorphism class. In particular the chosen strip must be proved not to overlap or create unaccounted components, and the remaining all-hexagon patch must be proved unique from its ordered boundary. No uniform upper bound on the number of hexagons has been proved for arbitrary n. The retained finite_classes_iff_hexagon_bound shows that this is already necessary for general finiteness. The actual weightedMarkedTotal, weightedReflectionTotal and weightedRotationTotal have not been identified with markedCount n, reflectionCount n and n.

**Salvage.** `OMA.S_oeis_a197988.length_side`, `OMA.S_oeis_a197988.length_boundary`, `OMA.S_oeis_a197988.length_boundaryWord`, `OMA.S_oeis_a197988.outside_card`, `OMA.S_oeis_a197988.mem_orbit`, `OMA.S_oeis_a197988.mem_own_orbit`, `OMA.S_oeis_a197988.orbit_mem_orbits`, `OMA.S_oeis_a197988.orbit_eq_of_mem`, `OMA.S_oeis_a197988.orbits_disjoint`, `OMA.S_oeis_a197988.union_orbits`, `OMA.S_oeis_a197988.sum_card_orbits`, `OMA.S_oeis_a197988.face_counting`, `OMA.S_oeis_a197988.interior_counting`, `OMA.S_oeis_a197988.size_eq`, `OMA.S_oeis_a197988.size_lower_bound`, `OMA.S_oeis_a197988.finite_patches_of_bound`, `OMA.S_oeis_a197988.finite_classes_of_bound`, `OMA.S_oeis_a197988.number_faces`, `OMA.S_oeis_a197988.number_vertices`, `OMA.S_oeis_a197988.finite_classes_of_hexagon_bound`, `OMA.S_oeis_a197988.isomorphic_size`, `OMA.S_oeis_a197988.classSize_mk`, `OMA.S_oeis_a197988.bounded_of_finite_classes`, `OMA.S_oeis_a197988.finite_classes_iff_bounded`, `OMA.S_oeis_a197988.finite_classes_iff_hexagon_bound`, `reach_of_rank`, `OMA.S_oeis_a197988.sample_flip`, `OMA.S_oeis_a197988.sample_no_loop`, `OMA.S_oeis_a197988.sample_no_multiple`, `OMA.S_oeis_a197988.sample_vertices`, `OMA.S_oeis_a197988.sample_euler`, `OMA.S_oeis_a197988.sample_faces_simple`, `OMA.S_oeis_a197988.sample_degrees`, `OMA.S_oeis_a197988.sample_inside`, `OMA.S_oeis_a197988.sample_face_sizes`, `OMA.S_oeis_a197988.sample_pentagons`, `OMA.S_oeis_a197988.sample_rim`, `OMA.S_oeis_a197988.sample_word`, `OMA.S_oeis_a197988.sample_rank_zero`, `OMA.S_oeis_a197988.sample_rank_step`, `OMA.S_oeis_a197988.sample_two_connected`, `OMA.S_oeis_a197988.sample_spare_vertex`, `OMA.S_oeis_a197988.sample_connected`, `OMA.S_oeis_a197988.sample_isPatch`, `OMA.S_oeis_a197988.classes_one_nonempty`, `OMA.S_oeis_a197988.BoundaryAudit.orbit_eq_iff`, `OMA.S_oeis_a197988.BoundaryAudit.orbit_mem_orbits`, `OMA.S_oeis_a197988.BoundaryAudit.sum_card_orbits`, `OMA.S_oeis_a197988.BoundaryAudit.isCycleOn_orbit`, `OMA.S_oeis_a197988.BoundaryAudit.count_boundaryWord`, `OMA.S_oeis_a197988.BoundaryAudit.count_degreeTwo`, `OMA.S_oeis_a197988.BoundaryAudit.sum_card_add_filter`, `OMA.S_oeis_a197988.BoundaryAudit.patch_boundary_count`, `OMA.S_oeis_a197988.degree_two_cycle`, `OMA.S_oeis_a197988.degree_two_turn_twice`, `OMA.S_oeis_a197988.degree_two_inverse`, `OMA.S_oeis_a197988.outside_apply`, `OMA.S_oeis_a197988.outside_symm_apply`, `OMA.S_oeis_a197988.size_le_twice_boundary_of_degree_two`, `OMA.S_oeis_a197988.no_zero_patch`, `OMA.S_oeis_a197988.classes_zero_isEmpty`, `OMA.S_oeis_a197988.map_perm_pow`, `OMA.S_oeis_a197988.map_perm_sameCycle`, `OMA.S_oeis_a197988.map_connected_surjective`, `OMA.S_oeis_a197988.degree_sameCycle`, `OMA.S_oeis_a197988.degree_three_turn_thrice`, `OMA.S_oeis_a197988.degree_three_cycle`, `OMA.S_oeis_a197988.turn_ne_of_degree_gt_one`, `OMA.S_oeis_a197988.degree_three_inverse_ne`, `OMA.S_oeis_a197988.pentagon_triangle_forces_three`, `OMA.S_oeis_a197988.face_reverse`, `OMA.S_oeis_a197988.face_inner`, `OMA.S_oeis_a197988.face_cycle_inside`, `OMA.S_oeis_a197988.interior_no_four_cycle`, `OMA.S_oeis_a197988.turn_not_outside`, `OMA.S_oeis_a197988.inverse_turn_not_outside`, `OMA.S_oeis_a197988.inward_degree_three`, `OMA.S_oeis_a197988.exists_firstFrame`, `OMA.S_oeis_a197988.FirstFrame.corner_mem`, `OMA.S_oeis_a197988.FirstFrame.corner_degree`, `OMA.S_oeis_a197988.FirstFrame.inward_degree`, `OMA.S_oeis_a197988.FirstFrame.previous`, `OMA.S_oeis_a197988.FirstFrame.reverse_step`, `OMA.S_oeis_a197988.FirstFrame.arc`, `OMA.S_oeis_a197988.FirstFrame.power_eq`, `OMA.S_oeis_a197988.FirstFrame.covers`, `OMA.S_oeis_a197988.FirstFrame.flip_boundary`, `OMA.S_oeis_a197988.FirstFrame.reverse_samecycle`, `OMA.S_oeis_a197988.FirstFrame.rim_supplies_pentagon`, `OMA.S_oeis_a197988.FirstFrame.arc_alternatives`, `OMA.S_oeis_a197988.FirstFrame.arc_pentagon`, `OMA.S_oeis_a197988.FirstFrame.all_arcs_pentagonal`, `OMA.S_oeis_a197988.FirstFrame.inward_turn`, `OMA.S_oeis_a197988.FirstFrame.canonicalMap_turn`, `OMA.S_oeis_a197988.FirstFrame.canonicalMap_flip`, `OMA.S_oeis_a197988.FirstFrame.canonicalMap_surjective`, `OMA.S_oeis_a197988.FirstFrame.size_eq_twenty_four`, `OMA.S_oeis_a197988.FirstFrame.canonicalMap_bijective`, `OMA.S_oeis_a197988.size_first_patch`, `OMA.S_oeis_a197988.finite_classes_one`, `OMA.S_oeis_a197988.first_patches_isomorphic`, `OMA.S_oeis_a197988.classes_one_subsingleton`, `OMA.S_oeis_a197988.card_classes_one`, `OMA.S_oeis_a197988.linearSeries_gf`, `OMA.S_oeis_a197988.cubicSeries_gf`, `OMA.S_oeis_a197988.epsilonSeries_gf`, `OMA.S_oeis_a197988.evenSeries_gf`, `OMA.S_oeis_a197988.multiplesSeries_gf`, `OMA.S_oeis_a197988.markedSeries_gf`, `OMA.S_oeis_a197988.reflectionSeries_gf`, `OMA.S_oeis_a197988.target_gf_of_explicit_fixed_counts`, `OMA.S_oeis_a197988.coeff_markedSeries`, `OMA.S_oeis_a197988.coeff_reflectionSeries`, `OMA.S_oeis_a197988.coeff_nat_mul`, `OMA.S_oeis_a197988.main_of_integer_counts`, `OMA.S_oeis_a197988.explicit_fixed_counts_of_target_gf`, `OMA.S_oeis_a197988.integer_counts_of_target_gf`, `OMA.S_oeis_a197988.main_iff_integer_counts`, `OMA.S_oeis_a197988.residue_count_identity`, `OMA.S_oeis_a197988.integer_counts_iff_residue_counts`, `OMA.S_oeis_a197988.equiv_commutes_inverse`, `OMA.S_oeis_a197988.walks_transport`, `OMA.S_oeis_a197988.isomorphic_walkTrace`, `OMA.S_oeis_a197988.classTrace_mk`, `OMA.S_oeis_a197988.sameCycle_iff_label`, `OMA.S_oeis_a197988.connected_maps_equal`, `OMA.S_oeis_a197988.directIsomorphism_ext`, `OMA.S_oeis_a197988.finite_directIsomorphisms`, `OMA.S_oeis_a197988.directIsomorphism_count_le`, `OMA.S_oeis_a197988.directIsomorphism_preserves_face`, `OMA.S_oeis_a197988.directIsomorphism_preserves_degree`, `OMA.S_oeis_a197988.boundaryWord_next`, `OMA.S_oeis_a197988.pairTwos_boundaryWord`, `OMA.S_oeis_a197988.zip_count_path`, `OMA.S_oeis_a197988.pairTwos_cons`, `OMA.S_oeis_a197988.pathTwos_23`, `OMA.S_oeis_a197988.pathTwos_32`, `OMA.S_oeis_a197988.pairTwos_boundary`, `OMA.S_oeis_a197988.pairTwos_boundary_reverse`, `OMA.S_oeis_a197988.card_breaks`, `OMA.S_oeis_a197988.RimDirectIsomorphism.maps_outside`, `OMA.S_oeis_a197988.RimDirectIsomorphism.maps_breaks`, `OMA.S_oeis_a197988.RimDirectIsomorphism.ext`, `OMA.S_oeis_a197988.RimDirectIsomorphism.mem_outside_iff`, `OMA.S_oeis_a197988.RimDirectIsomorphism.image_orbit`, `OMA.S_oeis_a197988.RimDirectIsomorphism.maps_inside`, `OMA.S_oeis_a197988.rim_direct_count_le_three`, `OMA.S_oeis_a197988.fixedPointFree_perm_three`, `OMA.S_oeis_a197988.fixedPointFree_perm_card_three`, `OMA.S_oeis_a197988.rim_direct_cube`, `OMA.S_oeis_a197988.rim_direct_no_fixed_dart`, `OMA.S_oeis_a197988.rim_direct_moves_pentagon`, `OMA.S_oeis_a197988.fixedPointFree_perm_card_three_orbit`, `OMA.S_oeis_a197988.maps_meetsRim`, `OMA.S_oeis_a197988.rotation_pentagons_on_rim`, `OMA.S_oeis_a197988.commuting_power_at`, `OMA.S_oeis_a197988.rim_direct_boundary_shift`, `OMA.S_oeis_a197988.nontrivial_rim_direct_boundary_shift`, `OMA.S_oeis_a197988.orbit_card_transport`, `OMA.S_oeis_a197988.orbit_inverse`, `OMA.S_oeis_a197988.flip_inverse`, `OMA.S_oeis_a197988.isomorphic_pentagonEdgeCount`, `OMA.S_oeis_a197988.classPentagonEdgeCount_mk`, `OMA.S_oeis_a197988.Two0.turn_label_invariant`, `OMA.S_oeis_a197988.Two0.turn_paths`, `OMA.S_oeis_a197988.Two0.turn_label_membership`, `OMA.S_oeis_a197988.Two0.turn_orbit_table`, `OMA.S_oeis_a197988.Two0.turn_sameCycle`, `OMA.S_oeis_a197988.Two0.turn_orbits`, `OMA.S_oeis_a197988.Two0.face_label_invariant`, `OMA.S_oeis_a197988.Two0.face_paths`, `OMA.S_oeis_a197988.Two0.face_label_membership`, `OMA.S_oeis_a197988.Two0.face_orbit_table`, `OMA.S_oeis_a197988.Two0.face_sameCycle`, `OMA.S_oeis_a197988.Two0.face_orbits`, `OMA.S_oeis_a197988.Two0.sample_outside`, `OMA.S_oeis_a197988.Two0.sample_flip`, `OMA.S_oeis_a197988.Two0.sample_no_loop`, `OMA.S_oeis_a197988.Two0.sample_no_multiple`, `OMA.S_oeis_a197988.Two0.sample_vertices`, `OMA.S_oeis_a197988.Two0.sample_euler`, `OMA.S_oeis_a197988.Two0.sample_faces_simple`, `OMA.S_oeis_a197988.Two0.sample_degrees`, `OMA.S_oeis_a197988.Two0.sample_inside`, `OMA.S_oeis_a197988.Two0.sample_face_sizes`, `OMA.S_oeis_a197988.Two0.sample_pentagons`, `OMA.S_oeis_a197988.Two0.sample_rim`, `OMA.S_oeis_a197988.Two0.sample_word`, `OMA.S_oeis_a197988.Two0.sample_rank_zero`, `OMA.S_oeis_a197988.Two0.sample_rank_step`, `OMA.S_oeis_a197988.Two0.sample_two_connected`, `OMA.S_oeis_a197988.Two0.sample_spare_vertex`, `OMA.S_oeis_a197988.Two0.sample_connected`, `OMA.S_oeis_a197988.Two0.sample_isPatch`, `OMA.S_oeis_a197988.Two1.turn_label_invariant`, `OMA.S_oeis_a197988.Two1.turn_paths`, `OMA.S_oeis_a197988.Two1.turn_label_membership`, `OMA.S_oeis_a197988.Two1.turn_orbit_table`, `OMA.S_oeis_a197988.Two1.turn_sameCycle`, `OMA.S_oeis_a197988.Two1.turn_orbits`, `OMA.S_oeis_a197988.Two1.face_label_invariant`, `OMA.S_oeis_a197988.Two1.face_paths`, `OMA.S_oeis_a197988.Two1.face_label_membership`, `OMA.S_oeis_a197988.Two1.face_orbit_table`, `OMA.S_oeis_a197988.Two1.face_sameCycle`, `OMA.S_oeis_a197988.Two1.face_orbits`, `OMA.S_oeis_a197988.Two1.sample_outside`, `OMA.S_oeis_a197988.Two1.sample_flip`, `OMA.S_oeis_a197988.Two1.sample_no_loop`, `OMA.S_oeis_a197988.Two1.sample_no_multiple`, `OMA.S_oeis_a197988.Two1.sample_vertices`, `OMA.S_oeis_a197988.Two1.sample_euler`, `OMA.S_oeis_a197988.Two1.sample_faces_simple`, `OMA.S_oeis_a197988.Two1.sample_degrees`, `OMA.S_oeis_a197988.Two1.sample_inside`, `OMA.S_oeis_a197988.Two1.sample_face_sizes`, `OMA.S_oeis_a197988.Two1.sample_pentagons`, `OMA.S_oeis_a197988.Two1.sample_rim`, `OMA.S_oeis_a197988.Two1.sample_word`, `OMA.S_oeis_a197988.Two1.sample_rank_zero`, `OMA.S_oeis_a197988.Two1.sample_rank_step`, `OMA.S_oeis_a197988.Two1.sample_two_connected`, `OMA.S_oeis_a197988.Two1.sample_spare_vertex`, `OMA.S_oeis_a197988.Two1.sample_connected`, `OMA.S_oeis_a197988.Two1.sample_isPatch`, `OMA.S_oeis_a197988.Two2.turn_label_invariant`, `OMA.S_oeis_a197988.Two2.turn_paths`, `OMA.S_oeis_a197988.Two2.turn_label_membership`, `OMA.S_oeis_a197988.Two2.turn_orbit_table`, `OMA.S_oeis_a197988.Two2.turn_sameCycle`, `OMA.S_oeis_a197988.Two2.turn_orbits`, `OMA.S_oeis_a197988.Two2.face_label_invariant`, `OMA.S_oeis_a197988.Two2.face_paths`, `OMA.S_oeis_a197988.Two2.face_label_membership`, `OMA.S_oeis_a197988.Two2.face_orbit_table`, `OMA.S_oeis_a197988.Two2.face_sameCycle`, `OMA.S_oeis_a197988.Two2.face_orbits`, `OMA.S_oeis_a197988.Two2.sample_outside`, `OMA.S_oeis_a197988.Two2.sample_flip`, `OMA.S_oeis_a197988.Two2.sample_no_loop`, `OMA.S_oeis_a197988.Two2.sample_no_multiple`, `OMA.S_oeis_a197988.Two2.sample_vertices`, `OMA.S_oeis_a197988.Two2.sample_euler`, `OMA.S_oeis_a197988.Two2.sample_faces_simple`, `OMA.S_oeis_a197988.Two2.sample_degrees`, `OMA.S_oeis_a197988.Two2.sample_inside`, `OMA.S_oeis_a197988.Two2.sample_face_sizes`, `OMA.S_oeis_a197988.Two2.sample_pentagons`, `OMA.S_oeis_a197988.Two2.sample_rim`, `OMA.S_oeis_a197988.Two2.sample_word`, `OMA.S_oeis_a197988.Two2.sample_rank_zero`, `OMA.S_oeis_a197988.Two2.sample_rank_step`, `OMA.S_oeis_a197988.Two2.sample_two_connected`, `OMA.S_oeis_a197988.Two2.sample_spare_vertex`, `OMA.S_oeis_a197988.Two2.sample_connected`, `OMA.S_oeis_a197988.Two2.sample_isPatch`, `OMA.S_oeis_a197988.two0_pentagonEdges`, `OMA.S_oeis_a197988.two2_pentagonEdges`, `OMA.S_oeis_a197988.threeTwoClasses_injective`, `OMA.S_oeis_a197988.three_le_card_classes_two`, `OMA.S_oeis_a197988.residue_three`, `OMA.S_oeis_a197988.residueLine_add_three`, `OMA.S_oeis_a197988.three_residueLines`, `OMA.S_oeis_a197988.residuePlane_add_three`, `OMA.S_oeis_a197988.three_residuePlanes`, `OMA.S_oeis_a197988.excludedCube_add_three`, `OMA.S_oeis_a197988.markedCount_add_three`, `OMA.S_oeis_a197988.excludedCube_add_markedCount`, `OMA.S_oeis_a197988.card_excludedCube`, `OMA.S_oeis_a197988.card_cubeModel`, `OMA.S_oeis_a197988.cubeRotation_mem`, `OMA.S_oeis_a197988.cubeRotation_cube`, `OMA.S_oeis_a197988.card_cubeRotation_fixed`, `OMA.S_oeis_a197988.cube_naive_reflection_three`, `OMA.S_oeis_a197988.true_reflection_formula_three`, `OMA.S_oeis_a197988.RimReverseIsomorphism.preserves_degree`, `OMA.S_oeis_a197988.RimReverseIsomorphism.conjugates_face`, `OMA.S_oeis_a197988.RimReverseIsomorphism.maps_outside`, `OMA.S_oeis_a197988.RimReverseIsomorphism.maps_breaks`, `OMA.S_oeis_a197988.RimReverseIsomorphism.ext`, `OMA.S_oeis_a197988.rim_reverse_count_le_three`, `OMA.S_oeis_a197988.finite_rim_direct`, `OMA.S_oeis_a197988.finite_rim_reverse`, `OMA.S_oeis_a197988.signed_isomorphism_count_le_six`, `OMA.S_oeis_a197988.isomorphic_iff_signed`, `OMA.S_oeis_a197988.reversing_square_at`, `OMA.S_oeis_a197988.rim_reverse_square`, `OMA.S_oeis_a197988.exists_degree_three`, `OMA.S_oeis_a197988.rim_reverse_not_direct`, `OMA.S_oeis_a197988.involutive_card_three_fixed`, `OMA.S_oeis_a197988.RimReverseIsomorphism.onFaces_involutive`, `OMA.S_oeis_a197988.RimReverseIsomorphism.onFaces_image_orbit`, `OMA.S_oeis_a197988.RimReverseIsomorphism.onFaces_maps_inside`, `OMA.S_oeis_a197988.reflection_fixed_pentagon`, `OMA.S_oeis_a197988.reversing_boundary_fixed_unique`, `OMA.S_oeis_a197988.reflection_unique_axis`, `OMA.S_oeis_a197988.boundary_vertices_card`, `OMA.S_oeis_a197988.boundary_vertices_subset`, `OMA.S_oeis_a197988.boundary_le_vertices`, `OMA.S_oeis_a197988.hexagon_lower_bound`, `OMA.S_oeis_a197988.interior_vertices_count`, `OMA.S_oeis_a197988.zero_hexagons_iff_first`, `OMA.S_oeis_a197988.reflectionPairs_early`, `OMA.S_oeis_a197988.reflectionPairs_late`, `OMA.S_oeis_a197988.firstReflectionCount_early`, `OMA.S_oeis_a197988.firstReflectionCount_late`, `OMA.S_oeis_a197988.sum_odds_range`, `OMA.S_oeis_a197988.even_prefix_sum`, `OMA.S_oeis_a197988.descending_sum`, `OMA.S_oeis_a197988.even_descending_sum`, `OMA.S_oeis_a197988.allReflectionStrips_sum`, `OMA.S_oeis_a197988.allReflectionStrips_closed`, `OMA.S_oeis_a197988.allReflectionStrips_step`, `OMA.S_oeis_a197988.reflectionCount_from_strip_rules`, `OMA.S_oeis_a197988.triangularCount_step`, `OMA.S_oeis_a197988.compositionCount_step`, `OMA.S_oeis_a197988.tailTriangleCount_step`, `OMA.S_oeis_a197988.triangularSeries_step`, `OMA.S_oeis_a197988.triangularSeries_gf`, `OMA.S_oeis_a197988.compositionSeries_step`, `OMA.S_oeis_a197988.compositionSeries_gf`, `OMA.S_oeis_a197988.tailTriangleSeries_step`, `OMA.S_oeis_a197988.tailTriangleSeries_gf`, `OMA.S_oeis_a197988.markedSeries_from_strip_sums`, `OMA.S_oeis_a197988.coeff_tailTriangle_shift`, `OMA.S_oeis_a197988.coeff_composition_shift`, `OMA.S_oeis_a197988.markedCount_from_strip_sums`, `OMA.S_oeis_a197988.weighted_pair_line_count`, `OMA.S_oeis_a197988.rectangle_coordinates`, `OMA.S_oeis_a197988.reverse_turn_inverse`, `OMA.S_oeis_a197988.reverse_face_map`, `OMA.S_oeis_a197988.isomorphic_refl`, `OMA.S_oeis_a197988.isomorphic_symm`, `OMA.S_oeis_a197988.isomorphic_trans`, `OMA.S_oeis_a197988.patch_isomorphic_equivalence`, `OMA.S_oeis_a197988.class_eq_iff_isomorphic`, `OMA.S_oeis_a197988.direct_aut_count_one_or_three`, `OMA.S_oeis_a197988.reverse_aut_count_if_nonempty`, `OMA.S_oeis_a197988.signed_aut_count_cases`, `OMA.S_oeis_a197988.automorphism_profile_cases`, `OMA.S_oeis_a197988.automorphism_weight_balance`, `OMA.S_oeis_a197988.class_weight_balance`, `OMA.S_oeis_a197988.weighted_class_count`, `OMA.S_oeis_a197988.main_of_symmetry_sums`, `OMA.S_oeis_a197988.boundary_curvature`, `OMA.S_oeis_a197988.side_degree_excess`, `OMA.S_oeis_a197988.sides_degree_excess`, `OMA.S_oeis_a197988.pentagons_plus_sides`, `OMA.S_oeis_a197988.involutive_odd_fixed`, `OMA.S_oeis_a197988.reversing_odd_cycle_fixed_unique`, `OMA.S_oeis_a197988.reflection_pentagon_unique_axis_dart`

**Closeness (self-estimate).** The n=1 case is complete: every patch has 24 darts and the quotient has cardinality one. Three pairwise distinct n=2 classes are certified, but no n=2 upper bound or finiteness proof is retained. General symmetry restrictions, the exact weighted class-count reduction, the strip-sum arithmetic and the generating-function assembly are proved. The general geometric classification and finiteness remain unresolved.

**Recorded Lean result.** The target check rejects the existing OMA.solution placeholder: REJECTED: lint: forbidden: 'sorry'. The self-contained salvage.lean compiles successfully and has no sorry, native_decide or new axioms. The remaining issue is the absent geometric theorem, not an elaboration error in a retained lemma.

**Dead-end summary.**

DEAD END: the geometric classification of arbitrary IsPatch maps is still missing.

The target is not proved. The precise gap is the bijection between direct-isomorphism classes of
permutation maps with a selected directed break-edge and the finite
boundary-strip parameters. Removing the chosen
strip must be proved to preserve the required patch structure, without overlaps
or extra components, and the ordered boundary must determine the remaining
flat hexagonal patch uniquely. General finiteness is also unproved in the retained Lean development; it is
formally equivalent to a uniform hexagon bound. Numerical enumeration of a
finite parameter model does not establish that bound for all IsPatch maps.

The self-contained salvage.lean contains the following verified results:

- Exact n=1 classification: every patch has 24 darts; Classes(boundary 1) is
  finite and has cardinality one.
- Three explicit n=2 patches, pairwise nonisomorphic. Dart count distinguishes
  one; the number of pentagon-pentagon edges distinguishes the other two.
  The lower bound of three on Nat.card is conditional on finiteness.
- Face and vertex counts, the boundary-curvature identity, finiteness iff a
  size bound, and finiteness iff a hexagon bound.
- Isomorphic is an equivalence relation on valid patches. Quotient equality
  is equivalent to an actual Isomorphic witness.
- Exactly three break-edges; rigidity from one dart; direct symmetry order
  dividing three; all pentagons lie on the rim under a nontrivial rotation.
- Reversing symmetries are involutions, fix a pentagon, and have a unique
  boundary break-edge axis. A preserved pentagon has a unique axis dart.
- The four automorphism profiles (1,0), (1,1), (3,0), (3,3), the weighted
  class-count identity, and main_of_symmetry_sums with its hypotheses explicit.
- Exact elementary evaluations of the marked and reflection strip sums,
  generating-function assembly, and the six cubic residue formulas.

Writing m(n)=floor((2n^3+1)/3) and
r(n)=n-[3 divides n]+[2 divides n](n-1), the missing weighted totals are m(n),
r(n), and n. Once finiteness and these three actual-class totals are established,
main_of_symmetry_sums completes the target. The finite-sum lemmas do not supply
the missing map-to-parameter correspondence.

The auxiliary cube model is not an equivariant replacement: at n=3 its ordinary
coordinate reflection fixes six elements, whereas the required reflection
count is two. The exact n=1 proof instead closes the local dart system and
uses connectivity; that argument does not yet generalize to arbitrary n.

No counterexample or well-known-open-problem implication was found. The final
target still contains its original unproved placeholder and is rejected by the
checker. The salvage file uses only propext, Classical.choice and Quot.sound.

The self-contained salvage.lean imports Mathlib and includes the unchanged
statement definitions, without the conjecture. When importing the original
statement module instead, omit those copied definitions and retain the helper
declarations.

**Logged details.**

- 2026-12-09T09:22:09Z · released · 150m

**Lean files.** [`Arithmetic.lean`](lean/Arithmetic.lean), [`AutomorphismCounts.lean`](lean/AutomorphismCounts.lean), [`AxiomAudit.lean`](lean/AxiomAudit.lean), [`Basic.lean`](lean/Basic.lean), [`BoundaryAudit.lean`](lean/BoundaryAudit.lean), [`BreakEdges.lean`](lean/BreakEdges.lean), [`BreakProbe.lean`](lean/unverified/BreakProbe.lean), [`CanonicalOne.lean`](lean/CanonicalOne.lean), [`Checks.lean`](lean/unverified/Checks.lean), [`CubeModel.lean`](lean/CubeModel.lean), [`FirstBoundary.lean`](lean/FirstBoundary.lean), [`GeneralCurvature.lean`](lean/GeneralCurvature.lean), [`InteriorCounts.lean`](lean/InteriorCounts.lean), [`IsomorphismEquivalence.lean`](lean/IsomorphismEquivalence.lean), [`LemmaIndexCheck.lean`](lean/LemmaIndexCheck.lean), [`LocalGeometry.lean`](lean/LocalGeometry.lean), [`MarkedStrips.lean`](lean/MarkedStrips.lean), [`ModuleAxiomAudit.lean`](lean/ModuleAxiomAudit.lean), [`ModuleIndexCheck.lean`](lean/ModuleIndexCheck.lean), [`MoreChecks.lean`](lean/unverified/MoreChecks.lean), [`Morphisms.lean`](lean/Morphisms.lean), [`NanoconeOrbits-external.lean`](lean/NanoconeOrbits-external.lean), [`NoZero.lean`](lean/NoZero.lean), [`OrbitCertificate.lean`](lean/OrbitCertificate.lean), [`PentagonInvariant.lean`](lean/PentagonInvariant.lean), [`ProbeFlip.lean`](lean/ProbeFlip.lean), [`ProbeFlipArray.lean`](lean/ProbeFlipArray.lean), [`ProbeSimple.lean`](lean/ProbeSimple.lean), [`ProbeTwo.lean`](lean/ProbeTwo.lean), [`ProductProbe.lean`](lean/unverified/ProductProbe.lean), [`QuasiPolynomial.lean`](lean/QuasiPolynomial.lean), [`Reach.lean`](lean/Reach.lean), [`ReflectionAxis.lean`](lean/ReflectionAxis.lean), [`ReflectionFace.lean`](lean/ReflectionFace.lean), [`ReflectionPentagons.lean`](lean/ReflectionPentagons.lean), [`ReflectionSquare.lean`](lean/ReflectionSquare.lean), [`ReflectionStrips.lean`](lean/ReflectionStrips.lean), [`Reflections.lean`](lean/Reflections.lean), [`RimRotation.lean`](lean/RimRotation.lean), [`RimSymmetry.lean`](lean/RimSymmetry.lean), [`RootRigidity.lean`](lean/RootRigidity.lean), [`Sample.lean`](lean/Sample.lean), [`SmallCounts.lean`](lean/SmallCounts.lean), [`Structural.lean`](lean/Structural.lean), [`SymmetryProbe.lean`](lean/unverified/SymmetryProbe.lean), [`Two0.lean`](lean/Two0.lean), [`Two0Data.lean`](lean/Two0Data.lean), [`Two0Wrap.lean`](lean/unverified/Two0Wrap.lean), [`Two1.lean`](lean/Two1.lean), [`Two1Data.lean`](lean/Two1Data.lean), [`Two2.lean`](lean/Two2.lean), [`Two2Data.lean`](lean/Two2Data.lean), [`TwoProbe.lean`](lean/unverified/TwoProbe.lean), [`WalkInvariant.lean`](lean/WalkInvariant.lean), [`WeightedReduction.lean`](lean/WeightedReduction.lean), [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Arithmetic.lean`](lean/Arithmetic.lean)

**verified (not standalone, imports `Basic.lean`).**

- `OMA.S_oeis_a197988.linearSeries_gf` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.linearSeries_gf : OMA.S_oeis_a197988.linearSeries * (1 - PowerSeries.X) ^ 2 = PowerSeries.X
```

- `OMA.S_oeis_a197988.cubicSeries_gf` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.cubicSeries_gf :
  OMA.S_oeis_a197988.cubicSeries * (1 - PowerSeries.X) ^ 4 = PowerSeries.X + 4 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3
```

- `OMA.S_oeis_a197988.epsilonSeries_gf` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.epsilonSeries_gf :
  OMA.S_oeis_a197988.epsilonSeries * (1 - PowerSeries.X ^ 3) = PowerSeries.X - PowerSeries.X ^ 2
```

- `OMA.S_oeis_a197988.evenSeries_gf` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.evenSeries_gf :
  OMA.S_oeis_a197988.evenSeries * (1 - PowerSeries.X ^ 2) ^ 2 = PowerSeries.X ^ 2 + PowerSeries.X ^ 4
```

- `OMA.S_oeis_a197988.multiplesSeries_gf` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.multiplesSeries_gf : OMA.S_oeis_a197988.multiplesSeries * (1 - PowerSeries.X ^ 3) = PowerSeries.X ^ 3
```

- `OMA.S_oeis_a197988.markedSeries_gf` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.markedSeries_gf :
  OMA.S_oeis_a197988.markedSeries * ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
    PowerSeries.X * (PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 2 + 2 * PowerSeries.X + 1)
```

- `OMA.S_oeis_a197988.reflectionSeries_gf` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.reflectionSeries_gf :
  OMA.S_oeis_a197988.reflectionSeries *
      ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
    PowerSeries.X *
      (2 * PowerSeries.X ^ 5 + 3 * PowerSeries.X ^ 4 + 4 * PowerSeries.X ^ 3 + 4 * PowerSeries.X ^ 2 +
          4 * PowerSeries.X +
        1)
```

- `OMA.S_oeis_a197988.target_gf_of_explicit_fixed_counts` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.target_gf_of_explicit_fixed_counts (S : PowerSeries ℚ)
  (h :
    6 * S =
      OMA.S_oeis_a197988.markedSeries + 3 * OMA.S_oeis_a197988.reflectionSeries + 2 * OMA.S_oeis_a197988.linearSeries) :
  S * ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
    (PowerSeries.X ^ 7 + PowerSeries.X ^ 5 + PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 3 + 2 * PowerSeries.X + 1) *
      PowerSeries.X
```

- `OMA.S_oeis_a197988.coeff_markedSeries` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.coeff_markedSeries (n : ℕ) :
  (PowerSeries.coeff n) OMA.S_oeis_a197988.markedSeries = ↑(OMA.S_oeis_a197988.markedCount n)
```

- `OMA.S_oeis_a197988.coeff_reflectionSeries` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.coeff_reflectionSeries (n : ℕ) :
  (PowerSeries.coeff n) OMA.S_oeis_a197988.reflectionSeries = ↑(OMA.S_oeis_a197988.reflectionCount n)
```

- `OMA.S_oeis_a197988.coeff_nat_mul` · line 153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.coeff_nat_mul (c n : ℕ) (S : PowerSeries ℚ) :
  (PowerSeries.coeff n) (↑c * S) = ↑c * (PowerSeries.coeff n) S
```

- `OMA.S_oeis_a197988.main_of_integer_counts` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.main_of_integer_counts
  (hc :
    ∀ (n : ℕ),
      0 < n →
        6 * Nat.card (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n)) =
          OMA.S_oeis_a197988.markedCount n + 3 * OMA.S_oeis_a197988.reflectionCount n + 2 * n) :
  (∀ (n : ℕ), 0 < n → Finite (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n))) ∧
    OMA.S_oeis_a197988.series *
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      (PowerSeries.X ^ 7 + PowerSeries.X ^ 5 + PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 3 + 2 * PowerSeries.X + 1) *
        PowerSeries.X
```

- `OMA.S_oeis_a197988.explicit_fixed_counts_of_target_gf` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.explicit_fixed_counts_of_target_gf (S : PowerSeries ℚ)
  (h :
    S * ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      (PowerSeries.X ^ 7 + PowerSeries.X ^ 5 + PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 3 + 2 * PowerSeries.X + 1) *
        PowerSeries.X) :
  6 * S =
    OMA.S_oeis_a197988.markedSeries + 3 * OMA.S_oeis_a197988.reflectionSeries + 2 * OMA.S_oeis_a197988.linearSeries
```

- `OMA.S_oeis_a197988.integer_counts_of_target_gf` · line 194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.integer_counts_of_target_gf
  (h :
    OMA.S_oeis_a197988.series *
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      (PowerSeries.X ^ 7 + PowerSeries.X ^ 5 + PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 3 + 2 * PowerSeries.X + 1) *
        PowerSeries.X)
  (n : ℕ) :
  0 < n →
    6 * Nat.card (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n)) =
      OMA.S_oeis_a197988.markedCount n + 3 * OMA.S_oeis_a197988.reflectionCount n + 2 * n
```

- `OMA.S_oeis_a197988.main_iff_integer_counts` · line 206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.main_iff_integer_counts :
  (∀ (n : ℕ), 0 < n → Finite (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n))) ∧
      OMA.S_oeis_a197988.series *
          ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
        (PowerSeries.X ^ 7 + PowerSeries.X ^ 5 + PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 3 + 2 * PowerSeries.X + 1) *
          PowerSeries.X ↔
    ∀ (n : ℕ),
      0 < n →
        6 * Nat.card (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n)) =
          OMA.S_oeis_a197988.markedCount n + 3 * OMA.S_oeis_a197988.reflectionCount n + 2 * n
```

### [`AutomorphismCounts.lean`](lean/AutomorphismCounts.lean)

**verified (not standalone, imports `IsomorphismEquivalence.lean`, `ReflectionSquare.lean`).**

- `OMA.S_oeis_a197988.direct_aut_count_one_or_three` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.direct_aut_count_one_or_three {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) :
  Nat.card (OMA.S_oeis_a197988.RimDirectIsomorphism M M) = 1 ∨
    Nat.card (OMA.S_oeis_a197988.RimDirectIsomorphism M M) = 3
```

- `OMA.S_oeis_a197988.reverse_aut_count_if_nonempty` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.reverse_aut_count_if_nonempty {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) (f : OMA.S_oeis_a197988.RimReverseIsomorphism M M) :
  Nat.card (OMA.S_oeis_a197988.RimReverseIsomorphism M M) = Nat.card (OMA.S_oeis_a197988.RimDirectIsomorphism M M)
```

- `OMA.S_oeis_a197988.signed_aut_count_cases` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.signed_aut_count_cases {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) :
  have c := Nat.card (OMA.S_oeis_a197988.RimDirectIsomorphism M M ⊕ OMA.S_oeis_a197988.RimReverseIsomorphism M M);
  c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 6
```

- `OMA.S_oeis_a197988.automorphism_profile_cases` · line 153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.automorphism_profile_cases {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) :
  have d := Nat.card (OMA.S_oeis_a197988.RimDirectIsomorphism M M);
  have r := Nat.card (OMA.S_oeis_a197988.RimReverseIsomorphism M M);
  d = 1 ∧ r = 0 ∨ d = 1 ∧ r = 1 ∨ d = 3 ∧ r = 0 ∨ d = 3 ∧ r = 3
```

- `OMA.S_oeis_a197988.automorphism_weight_balance` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.automorphism_weight_balance {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) :
  have d := Nat.card (OMA.S_oeis_a197988.RimDirectIsomorphism M M);
  have r := Nat.card (OMA.S_oeis_a197988.RimReverseIsomorphism M M);
  6 / (d + r) + 3 * (2 * r / (d + r)) + 2 * (3 * (d - 1) / (d + r)) = 6
```

### [`AxiomAudit.lean`](lean/AxiomAudit.lean)

**verified (not standalone, imports `salvage.lean`).**

No named theorems or lemmas found.

### [`Basic.lean`](lean/Basic.lean)

**verified.**

No named theorems or lemmas found.

### [`BoundaryAudit.lean`](lean/BoundaryAudit.lean)

**verified (not standalone, imports `Basic.lean`).**

- `OMA.S_oeis_a197988.BoundaryAudit.mem_orbit` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.BoundaryAudit.mem_orbit {k : ℕ} {r : Equiv.Perm (Fin k)} {d e : Fin k} :
  e ∈ OMA.S_oeis_a197988.orbit r d ↔ r.SameCycle d e
```

- `OMA.S_oeis_a197988.BoundaryAudit.orbit_eq_iff` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.BoundaryAudit.orbit_eq_iff {k : ℕ} {r : Equiv.Perm (Fin k)} {d e : Fin k} :
  OMA.S_oeis_a197988.orbit r d = OMA.S_oeis_a197988.orbit r e ↔ r.SameCycle d e
```

- `OMA.S_oeis_a197988.BoundaryAudit.orbit_mem_orbits` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.BoundaryAudit.orbit_mem_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
  OMA.S_oeis_a197988.orbit r d ∈ OMA.S_oeis_a197988.orbits r
```

- `OMA.S_oeis_a197988.BoundaryAudit.sum_card_orbits` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.BoundaryAudit.sum_card_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) :
  ∑ S ∈ OMA.S_oeis_a197988.orbits r, S.card = k
```

- `OMA.S_oeis_a197988.BoundaryAudit.isCycleOn_orbit` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.BoundaryAudit.isCycleOn_orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
  r.IsCycleOn ↑(OMA.S_oeis_a197988.orbit r d)
```

- `OMA.S_oeis_a197988.BoundaryAudit.count_boundaryWord` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.BoundaryAudit.count_boundaryWord (M : OMA.S_oeis_a197988.MapData) (d : Fin M.size)
  (hd : d ∈ OMA.S_oeis_a197988.outside M) :
  List.count 2 (OMA.S_oeis_a197988.boundaryWord M d) =
    {e ∈ OMA.S_oeis_a197988.outside M | OMA.S_oeis_a197988.degree M e = 2}.card
```

- `OMA.S_oeis_a197988.BoundaryAudit.count_degreeTwo` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.BoundaryAudit.count_degreeTwo (M : OMA.S_oeis_a197988.MapData)
  (hsimple : ∀ (d e : Fin M.size), (OMA.S_oeis_a197988.face M).SameCycle d e → M.turn.SameCycle d e → d = e)
  (hboundary :
    ∀ (d : Fin M.size), OMA.S_oeis_a197988.degree M d = 2 → ∃ e ∈ OMA.S_oeis_a197988.outside M, M.turn.SameCycle d e) :
  {d ∈ OMA.S_oeis_a197988.outside M | OMA.S_oeis_a197988.degree M d = 2}.card =
    {V ∈ OMA.S_oeis_a197988.orbits M.turn | V.card = 2}.card
```

- `OMA.S_oeis_a197988.BoundaryAudit.sum_card_add_filter` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.BoundaryAudit.sum_card_add_filter {k : ℕ} (S : Finset (Finset (Fin k))) (a : ℕ)
  (h : ∀ F ∈ S, F.card = a ∨ F.card = a + 1) : ∑ F ∈ S, F.card + {F ∈ S | F.card = a}.card = (a + 1) * S.card
```

- `OMA.S_oeis_a197988.BoundaryAudit.patch_boundary_count` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.BoundaryAudit.patch_boundary_count (word : List ℕ) (M : OMA.S_oeis_a197988.MapData)
  (h : OMA.S_oeis_a197988.IsPatch word M) : 2 * List.count 2 word = word.length + 3
```

### [`BreakEdges.lean`](lean/BreakEdges.lean)

**verified (not standalone, imports `BoundaryAudit.lean`, `RootRigidity.lean`).**

- `OMA.S_oeis_a197988.boundaryWord_next` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.boundaryWord_next {M : OMA.S_oeis_a197988.MapData} {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a197988.outside M) :
  OMA.S_oeis_a197988.boundaryWord M ((OMA.S_oeis_a197988.face M) d) = (OMA.S_oeis_a197988.boundaryWord M d).rotate 1
```

- `OMA.S_oeis_a197988.pairTwos_boundaryWord` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.pairTwos_boundaryWord {M : OMA.S_oeis_a197988.MapData} {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a197988.outside M) :
  OMA.S_oeis_a197988.pairTwos (OMA.S_oeis_a197988.boundaryWord M d) = (OMA.S_oeis_a197988.breaks M).card
```

- `OMA.S_oeis_a197988.zip_count_path` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.zip_count_path (a b : ℕ) (w : List ℕ) :
  List.count (2, 2) ((a :: w).zip (w ++ [b])) = OMA.S_oeis_a197988.pathTwos a (w ++ [b])
```

- `OMA.S_oeis_a197988.pairTwos_cons` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.pairTwos_cons (a : ℕ) (w : List ℕ) :
  OMA.S_oeis_a197988.pairTwos (a :: w) = OMA.S_oeis_a197988.pathTwos a (w ++ [a])
```

- `OMA.S_oeis_a197988.pathTwos_23` · line 76 · verified · axioms `propext`

```lean
OMA.S_oeis_a197988.pathTwos_23 (a n : ℕ) (w : List ℕ) :
  OMA.S_oeis_a197988.pathTwos a ((List.replicate n [2, 3]).flatten ++ w) =
    if n = 0 then OMA.S_oeis_a197988.pathTwos a w else (if a = 2 then 1 else 0) + OMA.S_oeis_a197988.pathTwos 3 w
```

- `OMA.S_oeis_a197988.pathTwos_32` · line 87 · verified · axioms `propext`

```lean
OMA.S_oeis_a197988.pathTwos_32 (a n : ℕ) (w : List ℕ) :
  OMA.S_oeis_a197988.pathTwos a ((List.replicate n [3, 2]).flatten ++ w) =
    if n = 0 then OMA.S_oeis_a197988.pathTwos a w else OMA.S_oeis_a197988.pathTwos 2 w
```

- `OMA.S_oeis_a197988.pairTwos_boundary` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.pairTwos_boundary (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a197988.pairTwos (OMA.S_oeis_a197988.boundary n) = 3
```

- `OMA.S_oeis_a197988.pairTwos_boundary_reverse` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.pairTwos_boundary_reverse (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a197988.pairTwos (OMA.S_oeis_a197988.boundary n).reverse = 3
```

- `OMA.S_oeis_a197988.card_breaks` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.card_breaks {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) : (OMA.S_oeis_a197988.breaks M).card = 3
```

### [`BreakProbe.lean`](lean/unverified/BreakProbe.lean)

**unverified (not standalone, imports `Basic.lean`) — fails.**

First error

> Unknown identifier `beq_eq_decide_eq`

No named theorems or lemmas found.

### [`CanonicalOne.lean`](lean/CanonicalOne.lean)

**verified (not standalone, imports `FirstBoundary.lean`, `Sample.lean`).**

- `OMA.S_oeis_a197988.FirstFrame.inward_turn` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.inward_turn {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 1) M) (i : Fin 3) :
  M.turn (B.inward i) = B.inward (i + 1)
```

- `OMA.S_oeis_a197988.FirstFrame.canonicalMap_turn` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.canonicalMap_turn {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 1) M)
  (d : Fin OMA.S_oeis_a197988.CanonicalOne.map.size) :
  B.canonicalMap (OMA.S_oeis_a197988.CanonicalOne.map.turn d) = M.turn (B.canonicalMap d)
```

- `OMA.S_oeis_a197988.FirstFrame.canonicalMap_flip` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.canonicalMap_flip {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 1) M)
  (d : Fin OMA.S_oeis_a197988.CanonicalOne.map.size) :
  B.canonicalMap (OMA.S_oeis_a197988.CanonicalOne.map.flip d) = M.flip (B.canonicalMap d)
```

- `OMA.S_oeis_a197988.FirstFrame.canonicalMap_surjective` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.canonicalMap_surjective {M : OMA.S_oeis_a197988.MapData}
  (B : OMA.S_oeis_a197988.FirstFrame M) (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 1) M) :
  Function.Surjective B.canonicalMap
```

- `OMA.S_oeis_a197988.FirstFrame.size_eq_twenty_four` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.size_eq_twenty_four {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 1) M) : M.size = 24
```

- `OMA.S_oeis_a197988.FirstFrame.canonicalMap_bijective` · line 172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.canonicalMap_bijective {M : OMA.S_oeis_a197988.MapData}
  (B : OMA.S_oeis_a197988.FirstFrame M) (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 1) M) :
  Function.Bijective B.canonicalMap
```

- `OMA.S_oeis_a197988.size_first_patch` · line 182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.size_first_patch {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 1) M) : M.size = 24
```

- `OMA.S_oeis_a197988.finite_classes_one` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.finite_classes_one : Finite (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary 1))
```

- `OMA.S_oeis_a197988.first_patches_isomorphic` · line 189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.first_patches_isomorphic {M N : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 1) M)
  (hN : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 1) N) : OMA.S_oeis_a197988.Isomorphic M N
```

- `OMA.S_oeis_a197988.classes_one_subsingleton` · line 222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.classes_one_subsingleton : Subsingleton (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary 1))
```

- `OMA.S_oeis_a197988.card_classes_one` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.card_classes_one : Nat.card (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary 1)) = 1
```

### [`Checks.lean`](lean/unverified/Checks.lean)

**unverified (not standalone, imports `Basic.lean`) — fails.**

First error

> Unknown constant `Relation.ReflTransGen.symm`

No named theorems or lemmas found.

### [`CubeModel.lean`](lean/CubeModel.lean)

**verified (not standalone, imports `Arithmetic.lean`).**

- `OMA.S_oeis_a197988.residue_three` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.residue_three (t : ℕ) : OMA.S_oeis_a197988.residueLine 3 t = 1
```

- `OMA.S_oeis_a197988.residueLine_add_three` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.residueLine_add_three (n t : ℕ) :
  OMA.S_oeis_a197988.residueLine (n + 3) t = OMA.S_oeis_a197988.residueLine n t + 1
```

- `OMA.S_oeis_a197988.three_residueLines` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.three_residueLines (n t : ℕ) : ∑ b ∈ Finset.range 3, OMA.S_oeis_a197988.residueLine n (t + b) = n
```

- `OMA.S_oeis_a197988.residuePlane_add_three` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.residuePlane_add_three (n t : ℕ) :
  OMA.S_oeis_a197988.residuePlane (n + 3) t = OMA.S_oeis_a197988.residuePlane n t + 2 * n + 3
```

- `OMA.S_oeis_a197988.three_residuePlanes` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.three_residuePlanes (n t : ℕ) :
  ∑ a ∈ Finset.range 3, OMA.S_oeis_a197988.residuePlane n (t + a) = n ^ 2
```

- `OMA.S_oeis_a197988.excludedCube_add_three` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.excludedCube_add_three (n : ℕ) :
  OMA.S_oeis_a197988.excludedCube (n + 3) = OMA.S_oeis_a197988.excludedCube n + 3 * n ^ 2 + 9 * n + 9
```

- `OMA.S_oeis_a197988.markedCount_add_three` · line 57 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.markedCount_add_three (n : ℕ) :
  OMA.S_oeis_a197988.markedCount (n + 3) = OMA.S_oeis_a197988.markedCount n + 6 * n ^ 2 + 18 * n + 18
```

- `OMA.S_oeis_a197988.excludedCube_add_markedCount` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.excludedCube_add_markedCount (n : ℕ) :
  OMA.S_oeis_a197988.excludedCube n + OMA.S_oeis_a197988.markedCount n = n ^ 3
```

- `OMA.S_oeis_a197988.card_excludedCube` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.card_excludedCube (n : ℕ) :
  {t ∈ OMA.S_oeis_a197988.cubeBox n | (t.1 + t.2.1 + t.2.2) % 3 = 1}.card = OMA.S_oeis_a197988.excludedCube n
```

- `OMA.S_oeis_a197988.card_cubeModel` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.card_cubeModel (n : ℕ) : (OMA.S_oeis_a197988.cubeModel n).card = OMA.S_oeis_a197988.markedCount n
```

- `OMA.S_oeis_a197988.cubeRotation_mem` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.cubeRotation_mem {n : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ OMA.S_oeis_a197988.cubeModel n) :
  OMA.S_oeis_a197988.cubeRotation t ∈ OMA.S_oeis_a197988.cubeModel n
```

- `OMA.S_oeis_a197988.cubeRotation_cube` · line 109 · verified · axioms none

```lean
OMA.S_oeis_a197988.cubeRotation_cube (t : ℕ × ℕ × ℕ) :
  OMA.S_oeis_a197988.cubeRotation (OMA.S_oeis_a197988.cubeRotation (OMA.S_oeis_a197988.cubeRotation t)) = t
```

- `OMA.S_oeis_a197988.card_cubeRotation_fixed` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.card_cubeRotation_fixed (n : ℕ) :
  {t ∈ OMA.S_oeis_a197988.cubeModel n | OMA.S_oeis_a197988.cubeRotation t = t}.card = n
```

- `OMA.S_oeis_a197988.cube_naive_reflection_three` · line 137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.cube_naive_reflection_three : {t ∈ OMA.S_oeis_a197988.cubeModel 3 | (t.1, t.2.2, t.2.1) = t}.card = 6
```

- `OMA.S_oeis_a197988.true_reflection_formula_three` · line 140 · verified · axioms none

```lean
OMA.S_oeis_a197988.true_reflection_formula_three : OMA.S_oeis_a197988.reflectionCount 3 = 2
```

### [`FirstBoundary.lean`](lean/FirstBoundary.lean)

**verified (not standalone, imports `LocalGeometry.lean`).**

- `OMA.S_oeis_a197988.turn_not_outside` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.turn_not_outside {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a197988.outside M) :
  M.turn d ∉ OMA.S_oeis_a197988.outside M
```

- `OMA.S_oeis_a197988.inverse_turn_not_outside` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.inverse_turn_not_outside {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a197988.outside M) :
  (Equiv.symm M.turn) d ∉ OMA.S_oeis_a197988.outside M
```

- `OMA.S_oeis_a197988.inward_degree_three` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.inward_degree_three {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a197988.outside M)
  (hdeg : OMA.S_oeis_a197988.degree M d = 3) : OMA.S_oeis_a197988.degree M (M.flip (M.turn d)) = 3
```

- `OMA.S_oeis_a197988.FirstFrame.onBoundary` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.onBoundary {M : OMA.S_oeis_a197988.MapData} (self : OMA.S_oeis_a197988.FirstFrame M)
  (i : Fin 9) : self.x i ∈ OMA.S_oeis_a197988.outside M
```

- `OMA.S_oeis_a197988.FirstFrame.next` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.next {M : OMA.S_oeis_a197988.MapData} (self : OMA.S_oeis_a197988.FirstFrame M)
  (i : Fin 9) : (OMA.S_oeis_a197988.face M) (self.x i) = self.x (i + 1)
```

- `OMA.S_oeis_a197988.FirstFrame.valence` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.valence {M : OMA.S_oeis_a197988.MapData} (self : OMA.S_oeis_a197988.FirstFrame M)
  (i : Fin 9) : OMA.S_oeis_a197988.degree M (self.x i) = if ↑i % 3 = 2 then 3 else 2
```

- `OMA.S_oeis_a197988.exists_firstFrame` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.exists_firstFrame {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 1) M) : Nonempty (OMA.S_oeis_a197988.FirstFrame M)
```

- `OMA.S_oeis_a197988.FirstFrame.corner_mem` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.corner_mem {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  (i : Fin 3) : B.corner i ∈ OMA.S_oeis_a197988.outside M
```

- `OMA.S_oeis_a197988.FirstFrame.corner_degree` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.corner_degree {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  (i : Fin 3) : OMA.S_oeis_a197988.degree M (B.corner i) = 3
```

- `OMA.S_oeis_a197988.FirstFrame.inward_degree` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.inward_degree {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  {word : List ℕ} (hM : OMA.S_oeis_a197988.IsPatch word M) (i : Fin 3) : OMA.S_oeis_a197988.degree M (B.inward i) = 3
```

- `OMA.S_oeis_a197988.FirstFrame.previous` · line 144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.previous {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  (i : Fin 9) : (Equiv.symm (OMA.S_oeis_a197988.face M)) (B.x (i + 1)) = B.x i
```

- `OMA.S_oeis_a197988.FirstFrame.reverse_step` · line 148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.reverse_step {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  {word : List ℕ} (hM : OMA.S_oeis_a197988.IsPatch word M) (i : Fin 9) :
  (OMA.S_oeis_a197988.face M) ((Equiv.symm M.turn) (B.x (i + 1))) = M.turn (B.x i)
```

- `OMA.S_oeis_a197988.FirstFrame.arc` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.arc {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M) {word : List ℕ}
  (hM : OMA.S_oeis_a197988.IsPatch word M) (i : Fin 3) :
  (OMA.S_oeis_a197988.face M ^ 4) (B.inward (i + 1)) = M.turn (B.corner i)
```

- `OMA.S_oeis_a197988.FirstFrame.power_eq` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.power_eq {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M) (k : ℕ)
  (hk : k < 9) : (OMA.S_oeis_a197988.face M ^ k) (B.x 0) = B.x ⟨k, hk⟩
```

- `OMA.S_oeis_a197988.FirstFrame.covers` · line 205 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.covers {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  (hcard : (OMA.S_oeis_a197988.outside M).card = 9) {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a197988.outside M) :
  ∃ i, B.x i = d
```

- `OMA.S_oeis_a197988.FirstFrame.flip_boundary` · line 213 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.flip_boundary {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  (i : Fin 9) : M.flip (B.x i) = (Equiv.symm M.turn) (B.x (i + 1))
```

- `OMA.S_oeis_a197988.FirstFrame.reverse_samecycle` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.reverse_samecycle {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  {word : List ℕ} (hM : OMA.S_oeis_a197988.IsPatch word M) (j : Fin 9) :
  ∃ i, (OMA.S_oeis_a197988.face M).SameCycle ((Equiv.symm M.turn) (B.x j)) (M.turn (B.corner i))
```

- `OMA.S_oeis_a197988.FirstFrame.rim_supplies_pentagon` · line 265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.rim_supplies_pentagon {M : OMA.S_oeis_a197988.MapData}
  (B : OMA.S_oeis_a197988.FirstFrame M) (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 1) M) :
  ∃ i, (OMA.S_oeis_a197988.orbit (OMA.S_oeis_a197988.face M) (M.turn (B.corner i))).card = 5
```

- `OMA.S_oeis_a197988.FirstFrame.arc_alternatives` · line 279 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.arc_alternatives {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  {word : List ℕ} (hM : OMA.S_oeis_a197988.IsPatch word M) (i : Fin 3) :
  M.turn (B.inward i) = B.inward (i + 1) ∨ M.turn (M.flip (M.turn (B.inward i))) = B.inward (i + 1)
```

- `OMA.S_oeis_a197988.FirstFrame.arc_pentagon` · line 300 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.arc_pentagon {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  {word : List ℕ} (hM : OMA.S_oeis_a197988.IsPatch word M) (i : Fin 3)
  (hp : (OMA.S_oeis_a197988.orbit (OMA.S_oeis_a197988.face M) (M.turn (B.corner i))).card = 5) :
  M.turn (B.inward i) = B.inward (i + 1)
```

- `OMA.S_oeis_a197988.FirstFrame.all_arcs_pentagonal` · line 311 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.all_arcs_pentagonal {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  {word : List ℕ} (hM : OMA.S_oeis_a197988.IsPatch word M) (hp : ∃ i, M.turn (B.inward i) = B.inward (i + 1))
  (i : Fin 3) : M.turn (B.inward i) = B.inward (i + 1)
```

### [`GeneralCurvature.lean`](lean/GeneralCurvature.lean)

**verified (not standalone, imports `BoundaryAudit.lean`).**

- `OMA.S_oeis_a197988.boundary_curvature` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.boundary_curvature (p : ℕ) (word : List ℕ) (M : OMA.S_oeis_a197988.MapData)
  (hflip : ∀ (d : Fin M.size), M.flip (M.flip d) = d ∧ M.flip d ≠ d)
  (heuler :
    (OMA.S_oeis_a197988.orbits M.turn).card + (OMA.S_oeis_a197988.orbits (OMA.S_oeis_a197988.face M)).card =
      M.size / 2 + 2)
  (hsimple : ∀ (d e : Fin M.size), (OMA.S_oeis_a197988.face M).SameCycle d e → M.turn.SameCycle d e → d = e)
  (hdegree :
    ∀ (d : Fin M.size),
      OMA.S_oeis_a197988.degree M d = 3 ∨
        OMA.S_oeis_a197988.degree M d = 2 ∧ ∃ e ∈ OMA.S_oeis_a197988.outside M, M.turn.SameCycle d e)
  (hfaces : ∀ F ∈ OMA.S_oeis_a197988.inside M, F.card = 5 ∨ F.card = 6)
  (hpent : {F ∈ OMA.S_oeis_a197988.inside M | F.card = 5}.card = p) (d : Fin M.size)
  (hd : d ∈ OMA.S_oeis_a197988.outside M)
  (hword : OMA.S_oeis_a197988.boundaryWord M d = word ∨ OMA.S_oeis_a197988.boundaryWord M d = word.reverse) :
  2 * List.count 2 word + p = word.length + 6
```

- `OMA.S_oeis_a197988.side_degree_excess` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.side_degree_excess (s : ℕ) :
  2 * List.count 2 (OMA.S_oeis_a197988.side s) = (OMA.S_oeis_a197988.side s).length + 1
```

- `OMA.S_oeis_a197988.sides_degree_excess` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sides_degree_excess (ss : List ℕ) :
  2 * List.count 2 (List.flatMap OMA.S_oeis_a197988.side ss) =
    (List.flatMap OMA.S_oeis_a197988.side ss).length + ss.length
```

- `OMA.S_oeis_a197988.pentagons_plus_sides` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.pentagons_plus_sides (p : ℕ) (ss : List ℕ)
  (h :
    2 * List.count 2 (List.flatMap OMA.S_oeis_a197988.side ss) + p =
      (List.flatMap OMA.S_oeis_a197988.side ss).length + 6) :
  p + ss.length = 6
```

### [`InteriorCounts.lean`](lean/InteriorCounts.lean)

**verified (not standalone, imports `CanonicalOne.lean`).**

- `OMA.S_oeis_a197988.boundary_vertices_card` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.boundary_vertices_card {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) :
  (OMA.S_oeis_a197988.boundaryVertices M).card = (OMA.S_oeis_a197988.outside M).card
```

- `OMA.S_oeis_a197988.boundary_vertices_subset` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.boundary_vertices_subset (M : OMA.S_oeis_a197988.MapData) :
  OMA.S_oeis_a197988.boundaryVertices M ⊆ OMA.S_oeis_a197988.orbits M.turn
```

- `OMA.S_oeis_a197988.boundary_le_vertices` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.boundary_le_vertices {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) :
  (OMA.S_oeis_a197988.outside M).card ≤ (OMA.S_oeis_a197988.orbits M.turn).card
```

- `OMA.S_oeis_a197988.hexagon_lower_bound` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.hexagon_lower_bound {n : ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) :
  3 * n ≤ 2 * {F ∈ OMA.S_oeis_a197988.inside M | F.card = 6}.card + 4
```

- `OMA.S_oeis_a197988.interior_vertices_count` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.interior_vertices_count {n : ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) :
  (OMA.S_oeis_a197988.interiorVertices M).card + 3 * n = 2 * {F ∈ OMA.S_oeis_a197988.inside M | F.card = 6}.card + 4
```

- `OMA.S_oeis_a197988.zero_hexagons_iff_first` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.zero_hexagons_iff_first {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) :
  {F ∈ OMA.S_oeis_a197988.inside M | F.card = 6}.card = 0 ↔ n = 1
```

### [`IsomorphismEquivalence.lean`](lean/IsomorphismEquivalence.lean)

**verified (not standalone, imports `Reflections.lean`).**

- `OMA.S_oeis_a197988.reverse_turn_inverse` · line 5 · verified · axioms `Quot.sound`

```lean
OMA.S_oeis_a197988.reverse_turn_inverse {M N : OMA.S_oeis_a197988.MapData} (e : Fin M.size ≃ Fin N.size)
  (ht : ∀ (d : Fin M.size), e (M.turn d) = (Equiv.symm N.turn) (e d)) (d : Fin M.size) :
  e ((Equiv.symm M.turn) d) = N.turn (e d)
```

- `OMA.S_oeis_a197988.reverse_face_map` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.reverse_face_map {M N : OMA.S_oeis_a197988.MapData} {word : List ℕ}
  (hN : OMA.S_oeis_a197988.IsPatch word N) (e : Fin M.size ≃ Fin N.size)
  (hf : ∀ (d : Fin M.size), e (M.flip d) = N.flip (e d))
  (ht : ∀ (d : Fin M.size), e (M.turn d) = (Equiv.symm N.turn) (e d)) (d : Fin M.size) :
  N.flip (e ((OMA.S_oeis_a197988.face M) d)) = (Equiv.symm (OMA.S_oeis_a197988.face N)) (N.flip (e d))
```

- `OMA.S_oeis_a197988.isomorphic_refl` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.isomorphic_refl (M : OMA.S_oeis_a197988.MapData) : OMA.S_oeis_a197988.Isomorphic M M
```

- `OMA.S_oeis_a197988.isomorphic_symm` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.isomorphic_symm {word : List ℕ} {M N : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) (h : OMA.S_oeis_a197988.Isomorphic M N) : OMA.S_oeis_a197988.Isomorphic N M
```

- `OMA.S_oeis_a197988.isomorphic_trans` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.isomorphic_trans {word : List ℕ} {M N P : OMA.S_oeis_a197988.MapData}
  (hP : OMA.S_oeis_a197988.IsPatch word P) (hMN : OMA.S_oeis_a197988.Isomorphic M N)
  (hNP : OMA.S_oeis_a197988.Isomorphic N P) : OMA.S_oeis_a197988.Isomorphic M P
```

- `OMA.S_oeis_a197988.patch_isomorphic_equivalence` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.patch_isomorphic_equivalence (word : List ℕ) :
  Equivalence fun M N => OMA.S_oeis_a197988.Isomorphic ↑M ↑N
```

- `OMA.S_oeis_a197988.class_eq_iff_isomorphic` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.class_eq_iff_isomorphic {word : List ℕ} (M N : { M // OMA.S_oeis_a197988.IsPatch word M }) :
  Quot.mk (fun P Q => OMA.S_oeis_a197988.Isomorphic ↑P ↑Q) M =
      Quot.mk (fun P Q => OMA.S_oeis_a197988.Isomorphic ↑P ↑Q) N ↔
    OMA.S_oeis_a197988.Isomorphic ↑M ↑N
```

### [`LemmaIndexCheck.lean`](lean/LemmaIndexCheck.lean)

**verified (not standalone, imports `salvage.lean`).**

No named theorems or lemmas found.

### [`LocalGeometry.lean`](lean/LocalGeometry.lean)

**verified (not standalone, imports `Morphisms.lean`).**

- `OMA.S_oeis_a197988.pentagon_triangle_forces_three` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.pentagon_triangle_forces_three {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) (a b c : Fin M.size) (ha : OMA.S_oeis_a197988.degree M a = 3)
  (hc : OMA.S_oeis_a197988.degree M c = 3) (hab : M.turn a = b) (hbc : M.turn b = c ∨ M.turn (M.flip (M.turn b)) = c)
  (hca : M.turn c = a ∨ M.turn (M.flip (M.turn c)) = a) : M.turn b = c ∧ M.turn c = a
```

- `OMA.S_oeis_a197988.face_reverse` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.face_reverse {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) (d : Fin M.size) :
  (OMA.S_oeis_a197988.face M) ((Equiv.symm M.turn) d) = M.turn ((Equiv.symm (OMA.S_oeis_a197988.face M)) d)
```

- `OMA.S_oeis_a197988.face_inner` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.face_inner {word : List ℕ} {M : OMA.S_oeis_a197988.MapData} (hM : OMA.S_oeis_a197988.IsPatch word M)
  {d : Fin M.size} (hd : OMA.S_oeis_a197988.degree M d = 3) :
  (OMA.S_oeis_a197988.face M) (M.flip (M.turn d)) = (Equiv.symm M.turn) d
```

- `OMA.S_oeis_a197988.face_cycle_inside` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.face_cycle_inside {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) {d : Fin M.size} (hd : d ∉ OMA.S_oeis_a197988.outside M) :
  (OMA.S_oeis_a197988.orbit (OMA.S_oeis_a197988.face M) d).card = 5 ∨
    (OMA.S_oeis_a197988.orbit (OMA.S_oeis_a197988.face M) d).card = 6
```

- `OMA.S_oeis_a197988.interior_no_four_cycle` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.interior_no_four_cycle {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) {d : Fin M.size} (hd : d ∉ OMA.S_oeis_a197988.outside M) :
  (OMA.S_oeis_a197988.face M ^ 4) d ≠ d
```

### [`MarkedStrips.lean`](lean/MarkedStrips.lean)

**verified (not standalone, imports `Arithmetic.lean`).**

- `OMA.S_oeis_a197988.triangularCount_step` · line 12 · verified · axioms `propext`

```lean
OMA.S_oeis_a197988.triangularCount_step (n : ℕ) :
  OMA.S_oeis_a197988.triangularCount (n + 1) = OMA.S_oeis_a197988.triangularCount n + n + 1
```

- `OMA.S_oeis_a197988.compositionCount_step` · line 16 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.compositionCount_step (n : ℕ) :
  OMA.S_oeis_a197988.compositionCount (n + 1) =
    OMA.S_oeis_a197988.compositionCount n + 2 * OMA.S_oeis_a197988.triangularCount (n + 1)
```

- `OMA.S_oeis_a197988.tailTriangleCount_step` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.tailTriangleCount_step (n : ℕ) :
  OMA.S_oeis_a197988.tailTriangleCount (n + 3) =
    OMA.S_oeis_a197988.tailTriangleCount n + OMA.S_oeis_a197988.triangularCount (n + 3)
```

- `OMA.S_oeis_a197988.triangularSeries_step` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.triangularSeries_step :
  OMA.S_oeis_a197988.triangularSeries * (1 - PowerSeries.X) = OMA.S_oeis_a197988.linearSeries
```

- `OMA.S_oeis_a197988.triangularSeries_gf` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.triangularSeries_gf : OMA.S_oeis_a197988.triangularSeries * (1 - PowerSeries.X) ^ 3 = PowerSeries.X
```

- `OMA.S_oeis_a197988.compositionSeries_step` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.compositionSeries_step :
  OMA.S_oeis_a197988.compositionSeries * (1 - PowerSeries.X) = 2 * OMA.S_oeis_a197988.triangularSeries
```

- `OMA.S_oeis_a197988.compositionSeries_gf` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.compositionSeries_gf :
  OMA.S_oeis_a197988.compositionSeries * (1 - PowerSeries.X) ^ 4 = 2 * PowerSeries.X
```

- `OMA.S_oeis_a197988.tailTriangleSeries_step` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.tailTriangleSeries_step :
  OMA.S_oeis_a197988.tailTriangleSeries * (1 - PowerSeries.X ^ 3) = OMA.S_oeis_a197988.triangularSeries
```

- `OMA.S_oeis_a197988.tailTriangleSeries_gf` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.tailTriangleSeries_gf :
  OMA.S_oeis_a197988.tailTriangleSeries * ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
    PowerSeries.X
```

- `OMA.S_oeis_a197988.markedSeries_from_strip_sums` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.markedSeries_from_strip_sums :
  OMA.S_oeis_a197988.markedSeries +
      (1 + 2 * PowerSeries.X + 2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4) * OMA.S_oeis_a197988.tailTriangleSeries =
    (1 + PowerSeries.X + PowerSeries.X ^ 2) * OMA.S_oeis_a197988.compositionSeries
```

- `OMA.S_oeis_a197988.coeff_tailTriangle_shift` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.coeff_tailTriangle_shift (n k : ℕ) :
  (PowerSeries.coeff n) (OMA.S_oeis_a197988.tailTriangleSeries * PowerSeries.X ^ k) =
    ↑(OMA.S_oeis_a197988.tailTriangleCount (n - k))
```

- `OMA.S_oeis_a197988.coeff_composition_shift` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.coeff_composition_shift (n k : ℕ) :
  (PowerSeries.coeff n) (OMA.S_oeis_a197988.compositionSeries * PowerSeries.X ^ k) =
    ↑(OMA.S_oeis_a197988.compositionCount (n - k))
```

- `OMA.S_oeis_a197988.markedCount_from_strip_sums` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.markedCount_from_strip_sums (n : ℕ) :
  OMA.S_oeis_a197988.markedCount n + OMA.S_oeis_a197988.tailTriangleCount n +
          2 * OMA.S_oeis_a197988.tailTriangleCount (n - 1) +
        2 * OMA.S_oeis_a197988.tailTriangleCount (n - 3) +
      OMA.S_oeis_a197988.tailTriangleCount (n - 4) =
    OMA.S_oeis_a197988.compositionCount n + OMA.S_oeis_a197988.compositionCount (n - 1) +
      OMA.S_oeis_a197988.compositionCount (n - 2)
```

- `OMA.S_oeis_a197988.weighted_pair_line_count` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.weighted_pair_line_count (m : ℕ) :
  {k ∈ Finset.range (m + 1) | 0 < k ∧ 2 * k ≤ m}.card + {k ∈ Finset.range (m + 1) | 2 * k < m}.card = m
```

- `OMA.S_oeis_a197988.rectangle_coordinates` · line 160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.rectangle_coordinates (N A B k l : ℕ) (hAB : A + B = 3 * N) :
  2 * k + l ≤ A ∧ k + 2 * l ≤ B ∧ (2 * k + l) % 3 = A % 3 ↔ ∃! t, k + l + t.1 + t.2 = N ∧ 2 * k + l + 3 * t.1 = A
```

### [`ModuleAxiomAudit.lean`](lean/ModuleAxiomAudit.lean)

**verified (not standalone, imports `CubeModel.lean`, `GeneralCurvature.lean`, `InteriorCounts.lean`, `MarkedStrips.lean`, `QuasiPolynomial.lean`, `ReflectionFace.lean`, `ReflectionStrips.lean`, `RimRotation.lean`, `SmallCounts.lean`, `WeightedReduction.lean`).**

No named theorems or lemmas found.

### [`ModuleIndexCheck.lean`](lean/ModuleIndexCheck.lean)

**verified (not standalone, imports `CubeModel.lean`, `GeneralCurvature.lean`, `InteriorCounts.lean`, `MarkedStrips.lean`, `QuasiPolynomial.lean`, `ReflectionFace.lean`, `ReflectionStrips.lean`, `RimRotation.lean`, `SmallCounts.lean`, `WeightedReduction.lean`).**

No named theorems or lemmas found.

### [`MoreChecks.lean`](lean/unverified/MoreChecks.lean)

**unverified (not standalone, imports `Basic.lean`) — fails.**

First error

> Unknown constant `Relation.ReflTransGen.map`

No named theorems or lemmas found.

### [`Morphisms.lean`](lean/Morphisms.lean)

**verified (not standalone, imports `NoZero.lean`).**

- `OMA.S_oeis_a197988.map_perm_pow` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.map_perm_pow.{u_1, u_2} {A : Type u_1} {B : Type u_2} (p : Equiv.Perm A) (q : Equiv.Perm B)
  (f : A → B) (h : ∀ (a : A), f (p a) = q (f a)) (n : ℕ) (a : A) : f ((p ^ n) a) = (q ^ n) (f a)
```

- `OMA.S_oeis_a197988.map_perm_sameCycle` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.map_perm_sameCycle.{u_1, u_2} {A : Type u_1} {B : Type u_2} [Finite A] (p : Equiv.Perm A)
  (q : Equiv.Perm B) (f : A → B) (h : ∀ (a : A), f (p a) = q (f a)) {a b : A} (hab : p.SameCycle a b) :
  q.SameCycle (f a) (f b)
```

- `OMA.S_oeis_a197988.map_connected_surjective` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.map_connected_surjective {M N : OMA.S_oeis_a197988.MapData}
  (hn : ∀ (d e : Fin N.size), Relation.ReflTransGen (OMA.S_oeis_a197988.adjacent N) d e) (f : Fin M.size → Fin N.size)
  (ht : ∀ (d : Fin M.size), f (M.turn d) = N.turn (f d)) (hf : ∀ (d : Fin M.size), f (M.flip d) = N.flip (f d)) :
  Function.Surjective f
```

- `OMA.S_oeis_a197988.degree_sameCycle` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.degree_sameCycle {M : OMA.S_oeis_a197988.MapData} {d e : Fin M.size} (h : M.turn.SameCycle d e) :
  OMA.S_oeis_a197988.degree M d = OMA.S_oeis_a197988.degree M e
```

- `OMA.S_oeis_a197988.degree_three_turn_thrice` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.degree_three_turn_thrice {M : OMA.S_oeis_a197988.MapData} {d : Fin M.size}
  (hd : OMA.S_oeis_a197988.degree M d = 3) : M.turn (M.turn (M.turn d)) = d
```

- `OMA.S_oeis_a197988.degree_three_cycle` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.degree_three_cycle {M : OMA.S_oeis_a197988.MapData} {d e : Fin M.size}
  (hd : OMA.S_oeis_a197988.degree M d = 3) (he : M.turn.SameCycle d e) : e = d ∨ e = M.turn d ∨ e = M.turn (M.turn d)
```

- `OMA.S_oeis_a197988.turn_ne_of_degree_gt_one` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.turn_ne_of_degree_gt_one {M : OMA.S_oeis_a197988.MapData} {d : Fin M.size}
  (h : 1 < OMA.S_oeis_a197988.degree M d) : M.turn d ≠ d
```

- `OMA.S_oeis_a197988.degree_three_inverse_ne` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.degree_three_inverse_ne {M : OMA.S_oeis_a197988.MapData} {d : Fin M.size}
  (hd : OMA.S_oeis_a197988.degree M d = 3) : M.turn d ≠ (Equiv.symm M.turn) d
```

### [`NanoconeOrbits-external.lean`](lean/NanoconeOrbits-external.lean)

**verified.**

- `ConeCount.finite_of_identity` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.finite_of_identity.{u_1, u_2} {C : Type u_1} {G : Type u_2} [Group G] (H : C → Subgroup G)
  (hp : 0 < Nat.card (ConeCount.MarkedFixed H 1)) : Finite C
```

- `ConeCount.burnside` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.burnside.{u_1, u_2} {C : Type u_1} {G : Type u_2} [Finite C] [Group G] [Fintype G] (H : C → Subgroup G) :
  ∑ g, Nat.card (ConeCount.MarkedFixed H g) = Nat.card C * Nat.card G
```

- `ConeCount.group_count` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.group_count.{u_1} {C : Type u_1} (k : ℕ) (H : C → Subgroup (Equiv.Perm (Fin k))) (m r z : ℕ) (hp : 0 < m)
  (hi : Nat.card (ConeCount.MarkedFixed H 1) = m)
  (hr : ∀ s ∈ ConeCount.invols k, Nat.card (ConeCount.MarkedFixed H s) = r)
  (hz : ∀ s ∈ ConeCount.rots k, Nat.card (ConeCount.MarkedFixed H s) = z) :
  Finite C ∧ Nat.card C * k.factorial = m + (ConeCount.invols k).card * r + (ConeCount.rots k).card * z
```

- `ConeCount.group_three` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.group_three.{u_1} {C : Type u_1} (H : C → Subgroup (Equiv.Perm (Fin 3))) (m r z : ℕ) (hp : 0 < m)
  (hi : Nat.card (ConeCount.MarkedFixed H 1) = m)
  (hr : ∀ s ∈ ConeCount.invols 3, Nat.card (ConeCount.MarkedFixed H s) = r)
  (hz : ∀ s ∈ ConeCount.rots 3, Nat.card (ConeCount.MarkedFixed H s) = z) :
  Finite C ∧ Nat.card C * 6 = m + 3 * r + 2 * z
```

- `ConeCount.group_two` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.group_two.{u_1} {C : Type u_1} (H : C → Subgroup (Equiv.Perm (Fin 2))) (m r : ℕ) (hp : 0 < m)
  (hi : Nat.card (ConeCount.MarkedFixed H 1) = m)
  (hr : ∀ s ∈ ConeCount.invols 2, Nat.card (ConeCount.MarkedFixed H s) = r) : Finite C ∧ Nat.card C * 2 = m + r
```

- `ConeCount.Symmetric.anchor_exists` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.Symmetric.anchor_exists (n : ℕ) (c : OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n)) :
  ∃ d ∈ OMA.S_oeis_a197988.outside ↑(Quot.out c),
    OMA.S_oeis_a197988.boundaryWord (↑(Quot.out c)) d = OMA.S_oeis_a197988.boundary n ∨
      OMA.S_oeis_a197988.boundaryWord (↑(Quot.out c)) d = (OMA.S_oeis_a197988.boundary n).reverse
```

- `ConeCount.Symmetric.count` · line 160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.Symmetric.count (n m r z : ℕ) (hm : 0 < m) (hi : Nat.card (ConeCount.Symmetric.fixed n 1) = m)
  (hr : ∀ s ∈ ConeCount.invols 3, Nat.card (ConeCount.Symmetric.fixed n s) = r)
  (hz : ∀ s ∈ ConeCount.rots 3, Nat.card (ConeCount.Symmetric.fixed n s) = z) :
  Finite (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n)) ∧
    Nat.card (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n)) * 6 = m + 3 * r + 2 * z
```

- `ConeCount.NearSymmetric.anchor_exists` · line 175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.NearSymmetric.anchor_exists (n : ℕ) (c : OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary n)) :
  ∃ d ∈ OMA.S_oeis_a198014.outside ↑(Quot.out c),
    OMA.S_oeis_a198014.boundaryWord (↑(Quot.out c)) d = OMA.S_oeis_a198014.boundary n ∨
      OMA.S_oeis_a198014.boundaryWord (↑(Quot.out c)) d = (OMA.S_oeis_a198014.boundary n).reverse
```

- `ConeCount.NearSymmetric.count` · line 200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.NearSymmetric.count (n m r : ℕ) (hm : 0 < m) (hi : Nat.card (ConeCount.NearSymmetric.fixed n 1) = m)
  (hr : ∀ s ∈ ConeCount.invols 2, Nat.card (ConeCount.NearSymmetric.fixed n s) = r) :
  Finite (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary n)) ∧
    Nat.card (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary n)) * 2 = m + r
```

- `ConeCount.Reflection.pairs_interval` · line 225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.Reflection.pairs_interval (s t : ℕ) (ht : 0 < t) :
  ConeCount.Reflection.pairs s t = Finset.Ico ((s + 2) / 2 - t) (min ((s + 1) / 2) (s + 1 - t))
```

- `ConeCount.Reflection.kite` · line 231 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.Reflection.kite (a b : ℕ) : {y ∈ Finset.Icc 1 b | y ≤ a}.card * 2 = 2 * min a b
```

- `ConeCount.Reflection.total_even` · line 241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.Reflection.total_even (w t : ℕ) (ht : 0 < t) :
  ConeCount.Reflection.total (2 * w) t = if t ≤ w then 3 * t - 2 else 2 * w + (2 * w + 1 - t)
```

- `ConeCount.Reflection.total_odd` · line 247 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.Reflection.total_odd (w t : ℕ) (ht : 0 < t) : ConeCount.Reflection.total (2 * w + 1) t = min t (2 * w + 2 - t)
```

- `ConeCount.Reflection.integral_eq` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.Reflection.integral_eq (l : ConeCount.Reflection.Line) (k : ℕ) :
  ∑ j ∈ Finset.range k, l.value (j + 1) = l.integral k
```

- `ConeCount.Reflection.value_strip` · line 297 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.Reflection.value_strip (n e t : ℕ) (he : e ≤ 1) (h1 : 1 ≤ t) (ht : t ≤ n + e) :
  ↑(ConeCount.Reflection.total (2 * n + e - t) t) =
    if t ≤ (2 * n + e) / 3 then (ConeCount.Reflection.lower e).value t
    else (ConeCount.Reflection.upper e (2 * n + e)).value t
```

- `ConeCount.Reflection.split_sum` · line 321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.Reflection.split_sum (f g : ℕ → ℤ) {k a : ℕ} (h : k ≤ a) :
  (∑ j ∈ Finset.range a, if j < k then f j else g j) =
    ∑ j ∈ Finset.range k, f j + ∑ j ∈ Finset.range a, g j - ∑ j ∈ Finset.range k, g j
```

- `ConeCount.Reflection.cumulative_eq` · line 331 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.Reflection.cumulative_eq (n e : ℕ) (he : e ≤ 1) :
  ConeCount.Reflection.cumulative n e = ConeCount.Reflection.closed n e
```

- `ConeCount.Reflection.period6` · line 360 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.Reflection.period6 (k e d : ℕ) (he : e ≤ 1) (hd : d < 6) :
  ConeCount.Reflection.cumulative (6 * k + d) e = ConeCount.Reflection.polynomial e d ↑k
```

- `ConeCount.Reflection.cumulative_qp` · line 500 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.Reflection.cumulative_qp (n e : ℕ) (he : e ≤ 1) :
  ConeCount.Reflection.cumulative n e = ConeCount.Reflection.polynomial e (n % 6) ↑(n / 6)
```

- `ConeCount.Reflection.recur` · line 512 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.Reflection.recur (n e : ℕ) (he : e ≤ 1) :
  ConeCount.Reflection.delta e (n + 7) + ConeCount.Reflection.delta e (n + 6) - ConeCount.Reflection.delta e (n + 5) -
            2 * ConeCount.Reflection.delta e (n + 4) -
          ConeCount.Reflection.delta e (n + 3) +
        ConeCount.Reflection.delta e (n + 2) +
      ConeCount.Reflection.delta e (n + 1) =
    0
```

- `ConeCount.Series.idx` · line 533 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.Series.idx : ConeCount.Series.seq id * (1 - PowerSeries.X) ^ 2 = PowerSeries.X
```

- `ConeCount.Series.symmetric` · line 552 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.Series.symmetric (m r : ℕ → ℕ)
  (hi : ∀ (n : ℕ), 0 < n → 0 < m n ∧ Nat.card (ConeCount.Symmetric.fixed n 1) = m n)
  (hr : ∀ (n : ℕ), 0 < n → ∀ g ∈ ConeCount.invols 3, Nat.card (ConeCount.Symmetric.fixed n g) = r n)
  (hz : ∀ (n : ℕ), 0 < n → ∀ g ∈ ConeCount.rots 3, Nat.card (ConeCount.Symmetric.fixed n g) = n)
  (MI :
    ConeCount.Series.seq m * ConeCount.Series.denI =
      PowerSeries.X * (PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 2 + 2 * PowerSeries.X + 1))
  (RR :
    ConeCount.Series.seq r * ConeCount.Series.denR =
      PowerSeries.X *
        (2 * PowerSeries.X ^ 5 + 3 * PowerSeries.X ^ 4 + 4 * PowerSeries.X ^ 3 + 4 * PowerSeries.X ^ 2 +
            4 * PowerSeries.X +
          1)) :
  (∀ (n : ℕ), 0 < n → Finite (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n))) ∧
    OMA.S_oeis_a197988.series *
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      (PowerSeries.X ^ 7 + PowerSeries.X ^ 5 + PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 3 + 2 * PowerSeries.X + 1) *
        PowerSeries.X
```

- `ConeCount.Series.nearSymmetric` · line 584 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.Series.nearSymmetric (m r : ℕ → ℕ)
  (hi : ∀ (n : ℕ), 0 < n → 0 < m n ∧ Nat.card (ConeCount.NearSymmetric.fixed n 1) = m n)
  (hr : ∀ (n : ℕ), 0 < n → ∀ g ∈ ConeCount.invols 2, Nat.card (ConeCount.NearSymmetric.fixed n g) = r n)
  (MI :
    ConeCount.Series.seq m * ConeCount.Series.denI =
      PowerSeries.X * (PowerSeries.X ^ 3 + 5 * PowerSeries.X ^ 2 + 3 * PowerSeries.X + 3))
  (RR :
    ConeCount.Series.seq r * ConeCount.Series.denR =
      PowerSeries.X * (5 * PowerSeries.X ^ 3 + 7 * PowerSeries.X ^ 2 + 5 * PowerSeries.X + 1)) :
  (∀ (n : ℕ), 0 < n → Finite (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary n))) ∧
    OMA.S_oeis_a198014.series *
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      (3 * PowerSeries.X ^ 5 + 2 * PowerSeries.X ^ 4 + 5 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 2 +
            6 * PowerSeries.X +
          2) *
        PowerSeries.X
```

- `ConeCount.Reflection.output_coeff` · line 620 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.Reflection.output_coeff (e k : ℕ) :
  (PowerSeries.coeff k) (ConeCount.Reflection.target e) =
    (((((if k = 1 then 1 else 0) + if k = 2 then if e = 0 then 4 else 5 else 0) +
            if k = 3 then if e = 0 then 4 else 7 else 0) +
          if k = 4 then if e = 0 then 4 else 5 else 0) +
        if k = 5 ∧ e = 0 then 3 else 0) +
      if k = 6 ∧ e = 0 then 2 else 0
```

- `ConeCount.Reflection.generating` · line 630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.Reflection.generating (e : ℕ) (he : e ≤ 1) :
  ConeCount.Reflection.F e * ConeCount.Series.denR = ConeCount.Reflection.target e
```

- `ConeCount.identifies` · line 659 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.identifies (e : ℕ) {r : ℕ → ℕ} (h : ∀ (n : ℕ), 0 < n → ↑(r n) = ConeCount.Reflection.delta e n) :
  ConeCount.Series.seq r = ConeCount.Reflection.F e
```

- `ConeCount.Symmetric.from_strips` · line 670 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.Symmetric.from_strips (hi : ∀ (n : ℕ), 0 < n → 0 < Nat.card (ConeCount.Symmetric.fixed n 1))
  (marked :
    (ConeCount.Series.seq fun n => Nat.card (ConeCount.Symmetric.fixed n 1)) * ConeCount.Series.denI =
      PowerSeries.X * (PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 2 + 2 * PowerSeries.X + 1))
  (hr :
    ∀ (n : ℕ),
      0 < n → ∀ g ∈ ConeCount.invols 3, ↑(Nat.card (ConeCount.Symmetric.fixed n g)) = ConeCount.Reflection.delta 0 n)
  (hz : ∀ (n : ℕ), 0 < n → ∀ g ∈ ConeCount.rots 3, Nat.card (ConeCount.Symmetric.fixed n g) = n) :
  (∀ (n : ℕ), 0 < n → Finite (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n))) ∧
    OMA.S_oeis_a197988.series *
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      (PowerSeries.X ^ 7 + PowerSeries.X ^ 5 + PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 3 + 2 * PowerSeries.X + 1) *
        PowerSeries.X
```

- `ConeCount.NearSymmetric.from_strips` · line 686 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ConeCount.NearSymmetric.from_strips (hi : ∀ (n : ℕ), 0 < n → 0 < Nat.card (ConeCount.NearSymmetric.fixed n 1))
  (marked :
    (ConeCount.Series.seq fun n => Nat.card (ConeCount.NearSymmetric.fixed n 1)) * ConeCount.Series.denI =
      PowerSeries.X * (PowerSeries.X ^ 3 + 5 * PowerSeries.X ^ 2 + 3 * PowerSeries.X + 3))
  (hr :
    ∀ (n : ℕ),
      0 < n →
        ∀ g ∈ ConeCount.invols 2, ↑(Nat.card (ConeCount.NearSymmetric.fixed n g)) = ConeCount.Reflection.delta 1 n) :
  (∀ (n : ℕ), 0 < n → Finite (OMA.S_oeis_a198014.Classes (OMA.S_oeis_a198014.boundary n))) ∧
    OMA.S_oeis_a198014.series *
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      (3 * PowerSeries.X ^ 5 + 2 * PowerSeries.X ^ 4 + 5 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 2 +
            6 * PowerSeries.X +
          2) *
        PowerSeries.X
```

### [`NoZero.lean`](lean/NoZero.lean)

**verified (not standalone, imports `BoundaryAudit.lean`, `Structural.lean`).**

- `OMA.S_oeis_a197988.degree_two_cycle` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.degree_two_cycle {M : OMA.S_oeis_a197988.MapData} {d e : Fin M.size}
  (hd : OMA.S_oeis_a197988.degree M d = 2) (he : M.turn.SameCycle d e) : e = d ∨ e = M.turn d
```

- `OMA.S_oeis_a197988.degree_two_turn_twice` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.degree_two_turn_twice {M : OMA.S_oeis_a197988.MapData} {d : Fin M.size}
  (hd : OMA.S_oeis_a197988.degree M d = 2) : M.turn (M.turn d) = d
```

- `OMA.S_oeis_a197988.degree_two_inverse` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.degree_two_inverse {M : OMA.S_oeis_a197988.MapData} {d : Fin M.size}
  (hd : OMA.S_oeis_a197988.degree M d = 2) : (Equiv.symm M.turn) d = M.turn d
```

- `OMA.S_oeis_a197988.outside_apply` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.outside_apply {M : OMA.S_oeis_a197988.MapData} {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a197988.outside M) : (OMA.S_oeis_a197988.face M) d ∈ OMA.S_oeis_a197988.outside M
```

- `OMA.S_oeis_a197988.outside_symm_apply` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.outside_symm_apply {M : OMA.S_oeis_a197988.MapData} {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a197988.outside M) : (Equiv.symm (OMA.S_oeis_a197988.face M)) d ∈ OMA.S_oeis_a197988.outside M
```

- `OMA.S_oeis_a197988.size_le_twice_boundary_of_degree_two` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.size_le_twice_boundary_of_degree_two {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hm : OMA.S_oeis_a197988.IsPatch word M)
  (hd : ∀ d ∈ OMA.S_oeis_a197988.outside M, OMA.S_oeis_a197988.degree M d = 2) :
  M.size ≤ 2 * (OMA.S_oeis_a197988.outside M).card
```

- `OMA.S_oeis_a197988.no_zero_patch` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.no_zero_patch (M : OMA.S_oeis_a197988.MapData) :
  ¬OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 0) M
```

- `OMA.S_oeis_a197988.classes_zero_isEmpty` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.classes_zero_isEmpty : IsEmpty (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary 0))
```

### [`OrbitCertificate.lean`](lean/OrbitCertificate.lean)

**verified (not standalone, imports `Structural.lean`).**

- `OMA.S_oeis_a197988.sameCycle_iff_label` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sameCycle_iff_label {k : ℕ} (f : Equiv.Perm (Fin k)) (label : Fin k → ℕ) (representative : ℕ → Fin k)
  (steps : Fin k → ℕ) (hl : ∀ (d : Fin k), label (f d) = label d)
  (hp : ∀ (d : Fin k), (f ^ steps d) d = representative (label d)) (d e : Fin k) : f.SameCycle d e ↔ label d = label e
```

### [`PentagonInvariant.lean`](lean/PentagonInvariant.lean)

**verified (not standalone, imports `Morphisms.lean`).**

- `OMA.S_oeis_a197988.orbit_card_transport` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.orbit_card_transport {a b : ℕ} (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) (f : Fin a ≃ Fin b)
  (hf : ∀ (d : Fin a), f (p d) = q (f d)) (d : Fin a) :
  (OMA.S_oeis_a197988.orbit p d).card = (OMA.S_oeis_a197988.orbit q (f d)).card
```

- `OMA.S_oeis_a197988.orbit_inverse` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.orbit_inverse {k : ℕ} (p : Equiv.Perm (Fin k)) (d : Fin k) :
  OMA.S_oeis_a197988.orbit (Equiv.symm p) d = OMA.S_oeis_a197988.orbit p d
```

- `OMA.S_oeis_a197988.flip_inverse` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.flip_inverse {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) : Equiv.symm M.flip = M.flip
```

- `OMA.S_oeis_a197988.isomorphic_pentagonEdgeCount` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.isomorphic_pentagonEdgeCount {word : List ℕ} {M N : OMA.S_oeis_a197988.MapData}
  (hN : OMA.S_oeis_a197988.IsPatch word N) (h : OMA.S_oeis_a197988.Isomorphic M N) :
  OMA.S_oeis_a197988.pentagonEdgeCount M = OMA.S_oeis_a197988.pentagonEdgeCount N
```

- `OMA.S_oeis_a197988.classPentagonEdgeCount_mk` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.classPentagonEdgeCount_mk (word : List ℕ) (M : OMA.S_oeis_a197988.MapData)
  (hM : OMA.S_oeis_a197988.IsPatch word M) :
  OMA.S_oeis_a197988.classPentagonEdgeCount word (Quot.mk (fun P Q => OMA.S_oeis_a197988.Isomorphic ↑P ↑Q) ⟨M, hM⟩) =
    OMA.S_oeis_a197988.pentagonEdgeCount M
```

### [`ProbeFlip.lean`](lean/ProbeFlip.lean)

**verified (not standalone, imports `Reach.lean`, `WalkInvariant.lean`).**

No named theorems or lemmas found.

### [`ProbeFlipArray.lean`](lean/ProbeFlipArray.lean)

**verified (not standalone, imports `Reach.lean`, `WalkInvariant.lean`).**

No named theorems or lemmas found.

### [`ProbeSimple.lean`](lean/ProbeSimple.lean)

**verified (not standalone, imports `Reach.lean`, `WalkInvariant.lean`).**

No named theorems or lemmas found.

### [`ProbeTwo.lean`](lean/ProbeTwo.lean)

**verified (not standalone, imports `Reach.lean`, `WalkInvariant.lean`).**

No named theorems or lemmas found.

### [`ProductProbe.lean`](lean/unverified/ProductProbe.lean)

**unverified (not standalone, imports `Basic.lean`) — fails.**

First error

> Tactic `rewrite` failed: Did not find an occurrence of the pattern
>   ∑ x ∈ Finset.range n ×ˢ (Finset.range n).product (Finset.range n), if (x.1 + x.2.1 + x.2.2) % 3 = 1 then 1 else 0
> in the target expression
>   (∑ a ∈ (Finset.range n).product ((Finset.range n).product (Finset.range n)),
>       if (a.1 + a.2.1 + a.2.2) % 3 = 1 then 1 else 0) =
>     ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, ∑ c ∈ Finset.range n, if (a + b + c) % 3 = 1 then 1 else 0
> 
> n : ℕ
> ⊢ (∑ a ∈ (Finset.range n).product ((Finset.range n).product (Finset.range n)),
>       if (a.1 + a.2.1 + a.2.2) % 3 = 1 then 1 else 0) =
>     ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, ∑ c ∈ Finset.range n, if (a + b + c) % 3 = 1 then 1 else 0

No named theorems or lemmas found.

### [`QuasiPolynomial.lean`](lean/QuasiPolynomial.lean)

**verified (not standalone, imports `Arithmetic.lean`).**

- `OMA.S_oeis_a197988.residue_count_identity` · line 13 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.residue_count_identity (r k : ℕ) (hr : r < 6) :
  6 * OMA.S_oeis_a197988.residueCount r k =
    OMA.S_oeis_a197988.markedCount (6 * k + r) + 3 * OMA.S_oeis_a197988.reflectionCount (6 * k + r) + 2 * (6 * k + r)
```

- `OMA.S_oeis_a197988.integer_counts_iff_residue_counts` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.integer_counts_iff_residue_counts :
  (∀ (n : ℕ),
      0 < n →
        6 * Nat.card (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n)) =
          OMA.S_oeis_a197988.markedCount n + 3 * OMA.S_oeis_a197988.reflectionCount n + 2 * n) ↔
    ∀ (r k : ℕ),
      r < 6 →
        0 < 6 * k + r →
          Nat.card (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary (6 * k + r))) =
            OMA.S_oeis_a197988.residueCount r k
```

### [`Reach.lean`](lean/Reach.lean)

**verified (not standalone, imports `Basic.lean`).**

- `reach_of_rank` · line 3 · verified · axioms `Quot.sound`, `propext`

```lean
reach_of_rank.{u_1} {α : Type u_1} (r : α → α → Prop) (P : α → Prop) (root : α) (rank : α → ℕ) (parent : α → α)
  (hz : ∀ (x : α), P x → rank x = 0 → x = root)
  (hs : ∀ (x : α), P x → rank x ≠ 0 → P (parent x) ∧ rank (parent x) < rank x ∧ r x (parent x) ∧ r (parent x) x)
  (x : α) : P x → Relation.ReflTransGen r x root ∧ Relation.ReflTransGen r root x
```

### [`ReflectionAxis.lean`](lean/ReflectionAxis.lean)

**verified (not standalone, imports `ReflectionPentagons.lean`).**

- `OMA.S_oeis_a197988.reversing_boundary_fixed_unique` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.reversing_boundary_fixed_unique {n : ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) (f : OMA.S_oeis_a197988.RimReverseIsomorphism M M)
  {a b : Fin M.size} (ha : a ∈ OMA.S_oeis_a197988.outside M) (hb : b ∈ OMA.S_oeis_a197988.outside M)
  (hfa : f.onFaces a = a) (hfb : f.onFaces b = b) : a = b
```

- `OMA.S_oeis_a197988.reflection_unique_axis` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.reflection_unique_axis {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M)
  (f : OMA.S_oeis_a197988.RimReverseIsomorphism M M) : ∃! d, f.onFaces ↑d = ↑d
```

### [`ReflectionFace.lean`](lean/ReflectionFace.lean)

**verified (not standalone, imports `ReflectionAxis.lean`).**

- `OMA.S_oeis_a197988.involutive_odd_fixed` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.involutive_odd_fixed.{u_1} {A : Type u_1} [Fintype A] (p : Equiv.Perm A)
  (hi : Function.Involutive ⇑p) (hc : Odd (Fintype.card A)) : ∃ a, p a = a
```

- `OMA.S_oeis_a197988.reversing_odd_cycle_fixed_unique` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.reversing_odd_cycle_fixed_unique.{u_1} {A : Type u_1} [Fintype A] [DecidableEq A]
  (p q : Equiv.Perm A) (S : Finset A) (hp : p.IsCycleOn ↑S) (hq : Function.Involutive ⇑q)
  (hcomm : ∀ (a : A), q (p a) = (Equiv.symm p) (q a)) (hmap : ∀ a ∈ S, q a ∈ S) (hodd : Odd S.card) : ∃! a, q ↑a = ↑a
```

- `OMA.S_oeis_a197988.reflection_pentagon_unique_axis_dart` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.reflection_pentagon_unique_axis_dart {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) (f : OMA.S_oeis_a197988.RimReverseIsomorphism M M) {F : Finset (Fin M.size)}
  (hF : F ∈ OMA.S_oeis_a197988.inside M) (h5 : F.card = 5) (hfix : Finset.image (⇑f.onFaces) F = F) :
  ∃! d, f.onFaces ↑d = ↑d
```

### [`ReflectionPentagons.lean`](lean/ReflectionPentagons.lean)

**verified (not standalone, imports `ReflectionSquare.lean`).**

- `OMA.S_oeis_a197988.involutive_card_three_fixed` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.involutive_card_three_fixed.{u_1} {A : Type u_1} [Fintype A] (hc : Fintype.card A = 3)
  (p : Equiv.Perm A) (hi : Function.Involutive ⇑p) : ∃ a, p a = a
```

- `OMA.S_oeis_a197988.RimReverseIsomorphism.onFaces_involutive` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimReverseIsomorphism.onFaces_involutive {M : OMA.S_oeis_a197988.MapData} {word : List ℕ}
  (f : OMA.S_oeis_a197988.RimReverseIsomorphism M M) (hM : OMA.S_oeis_a197988.IsPatch word M) :
  Function.Involutive ⇑f.onFaces
```

- `OMA.S_oeis_a197988.RimReverseIsomorphism.onFaces_image_orbit` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimReverseIsomorphism.onFaces_image_orbit {M : OMA.S_oeis_a197988.MapData} {word : List ℕ}
  (f : OMA.S_oeis_a197988.RimReverseIsomorphism M M) (hM : OMA.S_oeis_a197988.IsPatch word M) (d : Fin M.size) :
  Finset.image (⇑f.onFaces) (OMA.S_oeis_a197988.orbit (OMA.S_oeis_a197988.face M) d) =
    OMA.S_oeis_a197988.orbit (OMA.S_oeis_a197988.face M) (f.onFaces d)
```

- `OMA.S_oeis_a197988.RimReverseIsomorphism.onFaces_maps_inside` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimReverseIsomorphism.onFaces_maps_inside {M : OMA.S_oeis_a197988.MapData} {word : List ℕ}
  (f : OMA.S_oeis_a197988.RimReverseIsomorphism M M) (hM : OMA.S_oeis_a197988.IsPatch word M) {F : Finset (Fin M.size)}
  (hF : F ∈ OMA.S_oeis_a197988.inside M) : Finset.image (⇑f.onFaces) F ∈ OMA.S_oeis_a197988.inside M
```

- `OMA.S_oeis_a197988.reflection_fixed_pentagon` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.reflection_fixed_pentagon {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) (f : OMA.S_oeis_a197988.RimReverseIsomorphism M M) :
  ∃ F ∈ OMA.S_oeis_a197988.inside M, F.card = 5 ∧ Finset.image (⇑f.onFaces) F = F
```

### [`ReflectionSquare.lean`](lean/ReflectionSquare.lean)

**verified (not standalone, imports `Reflections.lean`).**

- `OMA.S_oeis_a197988.reversing_square_at` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.reversing_square_at.{u_1} {A : Type u_1} [Finite A] (p : Equiv.Perm A) (f : A → A)
  (h : ∀ (a : A), f (p a) = (Equiv.symm p) (f a)) {a : A} (ha : p.SameCycle a (f a)) : f (f a) = a
```

- `OMA.S_oeis_a197988.rim_reverse_square` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.rim_reverse_square {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) (f : OMA.S_oeis_a197988.RimReverseIsomorphism M M) (d : Fin M.size) :
  f.equiv (f.equiv d) = d
```

- `OMA.S_oeis_a197988.exists_degree_three` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.exists_degree_three {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) : ∃ d, OMA.S_oeis_a197988.degree M d = 3
```

- `OMA.S_oeis_a197988.rim_reverse_not_direct` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.rim_reverse_not_direct {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M)
  (f : OMA.S_oeis_a197988.RimReverseIsomorphism M M) : ¬∀ (d : Fin M.size), f.equiv (M.turn d) = M.turn (f.equiv d)
```

### [`ReflectionStrips.lean`](lean/ReflectionStrips.lean)

**verified (not standalone, imports `Arithmetic.lean`).**

- `OMA.S_oeis_a197988.reflectionPairs_early` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.reflectionPairs_early {n h : ℕ} (hh : h < n) (he : 3 * h < n) :
  (OMA.S_oeis_a197988.reflectionPairs n h).card = 2 * h + 1
```

- `OMA.S_oeis_a197988.reflectionPairs_late` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.reflectionPairs_late {n h : ℕ} (hh : h < n) (he : n ≤ 3 * h) :
  (OMA.S_oeis_a197988.reflectionPairs n h).card = n - h - if (n + h) % 2 = 0 then 1 else 0
```

- `OMA.S_oeis_a197988.firstReflectionCount_early` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.firstReflectionCount_early {n h : ℕ} (hh : h < n) (he : 3 * h < n) :
  OMA.S_oeis_a197988.firstReflectionCount n h = 2 * h + 1 + if (n + h) % 2 = 0 then n + h else 0
```

- `OMA.S_oeis_a197988.firstReflectionCount_late` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.firstReflectionCount_late {n h : ℕ} (hh : h < n) (he : n ≤ 3 * h) :
  OMA.S_oeis_a197988.firstReflectionCount n h = n - h + if (n + h) % 2 = 0 then 2 * (n - h - 1) else 0
```

- `OMA.S_oeis_a197988.sum_odds_range` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sum_odds_range (k : ℕ) : ∑ h ∈ Finset.range k, (2 * h + 1) = k ^ 2
```

- `OMA.S_oeis_a197988.even_prefix_sum` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.even_prefix_sum (m : ℕ) :
  (∑ i ∈ Finset.range m, if i % 2 = 0 then i else 0) = (m - 1) / 2 * ((m - 1) / 2 + 1)
```

- `OMA.S_oeis_a197988.descending_sum` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.descending_sum (m : ℕ) : 2 * ∑ h ∈ Finset.range m, (m - h) = m * (m + 1)
```

- `OMA.S_oeis_a197988.even_descending_sum` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.even_descending_sum (m : ℕ) :
  (∑ h ∈ Finset.range m, if (m - h) % 2 = 0 then 2 * (m - h - 1) else 0) = 2 * (m / 2) ^ 2
```

- `OMA.S_oeis_a197988.allReflectionStrips_sum` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.allReflectionStrips_sum {n : ℕ} (hn : 0 < n) :
  have k := (n + 2) / 3;
  have L := n - k;
  have A := (n + k - 1) / 2;
  have B := (n - 1) / 2;
  2 * OMA.S_oeis_a197988.allReflectionStrips n + 2 * B * (B + 1) =
    2 * k ^ 2 + 2 * A * (A + 1) + L * (L + 1) + 4 * (L / 2) ^ 2
```

- `OMA.S_oeis_a197988.allReflectionStrips_closed` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.allReflectionStrips_closed (n : ℕ) :
  2 * OMA.S_oeis_a197988.allReflectionStrips n + 2 * (n / 3) = n * (n + 1) + 2 * (n / 2) ^ 2
```

- `OMA.S_oeis_a197988.allReflectionStrips_step` · line 209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.allReflectionStrips_step (n : ℕ) :
  OMA.S_oeis_a197988.allReflectionStrips (n + 1) =
    OMA.S_oeis_a197988.allReflectionStrips n + OMA.S_oeis_a197988.reflectionCount (n + 1)
```

- `OMA.S_oeis_a197988.reflectionCount_from_strip_rules` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.reflectionCount_from_strip_rules {n : ℕ} (hn : 0 < n) :
  OMA.S_oeis_a197988.allReflectionStrips n - OMA.S_oeis_a197988.allReflectionStrips (n - 1) =
    OMA.S_oeis_a197988.reflectionCount n
```

### [`Reflections.lean`](lean/Reflections.lean)

**verified (not standalone, imports `PentagonInvariant.lean`, `RimSymmetry.lean`).**

- `OMA.S_oeis_a197988.RimReverseIsomorphism.flip_eq` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimReverseIsomorphism.flip_eq {M N : OMA.S_oeis_a197988.MapData}
  (self : OMA.S_oeis_a197988.RimReverseIsomorphism M N) (d : Fin M.size) : self.equiv (M.flip d) = N.flip (self.equiv d)
```

- `OMA.S_oeis_a197988.RimReverseIsomorphism.turn_eq` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimReverseIsomorphism.turn_eq {M N : OMA.S_oeis_a197988.MapData}
  (self : OMA.S_oeis_a197988.RimReverseIsomorphism M N) (d : Fin M.size) :
  self.equiv (M.turn d) = (Equiv.symm N.turn) (self.equiv d)
```

- `OMA.S_oeis_a197988.RimReverseIsomorphism.root_cycle` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimReverseIsomorphism.root_cycle {M N : OMA.S_oeis_a197988.MapData}
  (self : OMA.S_oeis_a197988.RimReverseIsomorphism M N) :
  (OMA.S_oeis_a197988.face N).SameCycle (N.flip (self.equiv M.root)) N.root
```

- `OMA.S_oeis_a197988.RimReverseIsomorphism.preserves_degree` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimReverseIsomorphism.preserves_degree {M N : OMA.S_oeis_a197988.MapData}
  (f : OMA.S_oeis_a197988.RimReverseIsomorphism M N) (d : Fin M.size) :
  OMA.S_oeis_a197988.degree M d = OMA.S_oeis_a197988.degree N (f.equiv d)
```

- `OMA.S_oeis_a197988.RimReverseIsomorphism.conjugates_face` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimReverseIsomorphism.conjugates_face {M N : OMA.S_oeis_a197988.MapData}
  (f : OMA.S_oeis_a197988.RimReverseIsomorphism M N) {word : List ℕ} (hN : OMA.S_oeis_a197988.IsPatch word N)
  (d : Fin M.size) :
  N.flip (f.equiv ((OMA.S_oeis_a197988.face M) d)) = (Equiv.symm (OMA.S_oeis_a197988.face N)) (N.flip (f.equiv d))
```

- `OMA.S_oeis_a197988.RimReverseIsomorphism.maps_outside` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimReverseIsomorphism.maps_outside {M N : OMA.S_oeis_a197988.MapData}
  (f : OMA.S_oeis_a197988.RimReverseIsomorphism M N) {word : List ℕ} (hN : OMA.S_oeis_a197988.IsPatch word N)
  {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a197988.outside M) : N.flip (f.equiv d) ∈ OMA.S_oeis_a197988.outside N
```

- `OMA.S_oeis_a197988.RimReverseIsomorphism.maps_breaks` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimReverseIsomorphism.maps_breaks {M N : OMA.S_oeis_a197988.MapData}
  (f : OMA.S_oeis_a197988.RimReverseIsomorphism M N) {word : List ℕ} (hN : OMA.S_oeis_a197988.IsPatch word N)
  {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a197988.breaks M) : N.flip (f.equiv d) ∈ OMA.S_oeis_a197988.breaks N
```

- `OMA.S_oeis_a197988.RimReverseIsomorphism.ext` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimReverseIsomorphism.ext {M N : OMA.S_oeis_a197988.MapData}
  (f : OMA.S_oeis_a197988.RimReverseIsomorphism M N) {word : List ℕ} (hM : OMA.S_oeis_a197988.IsPatch word M)
  (g : OMA.S_oeis_a197988.RimReverseIsomorphism M N) (d : Fin M.size) (hd : f.equiv d = g.equiv d) : f = g
```

- `OMA.S_oeis_a197988.rim_reverse_count_le_three` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.rim_reverse_count_le_three {n : ℕ} {M N : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M)
  (hN : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) N) :
  Nat.card (OMA.S_oeis_a197988.RimReverseIsomorphism M N) ≤ 3
```

- `OMA.S_oeis_a197988.finite_rim_direct` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.finite_rim_direct {word : List ℕ} {M N : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) : Finite (OMA.S_oeis_a197988.RimDirectIsomorphism M N)
```

- `OMA.S_oeis_a197988.finite_rim_reverse` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.finite_rim_reverse {word : List ℕ} {M N : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) : Finite (OMA.S_oeis_a197988.RimReverseIsomorphism M N)
```

- `OMA.S_oeis_a197988.signed_isomorphism_count_le_six` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.signed_isomorphism_count_le_six {n : ℕ} {M N : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M)
  (hN : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) N) :
  Nat.card (OMA.S_oeis_a197988.RimDirectIsomorphism M N ⊕ OMA.S_oeis_a197988.RimReverseIsomorphism M N) ≤ 6
```

- `OMA.S_oeis_a197988.isomorphic_iff_signed` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.isomorphic_iff_signed {M N : OMA.S_oeis_a197988.MapData} :
  OMA.S_oeis_a197988.Isomorphic M N ↔
    Nonempty (OMA.S_oeis_a197988.RimDirectIsomorphism M N ⊕ OMA.S_oeis_a197988.RimReverseIsomorphism M N)
```

### [`RimRotation.lean`](lean/RimRotation.lean)

**verified (not standalone, imports `RimSymmetry.lean`).**

- `OMA.S_oeis_a197988.fixedPointFree_perm_card_three_orbit` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.fixedPointFree_perm_card_three_orbit.{u_1} {A : Type u_1} [Fintype A] (hc : Fintype.card A = 3)
  (p : Equiv.Perm A) (h : ∀ (a : A), p a ≠ a) (a b : A) : ∃ j < 3, (p ^ j) a = b
```

- `OMA.S_oeis_a197988.maps_meetsRim` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.maps_meetsRim {M N : OMA.S_oeis_a197988.MapData} (f : OMA.S_oeis_a197988.RimDirectIsomorphism M N)
  {F : Finset (Fin M.size)} (hF : OMA.S_oeis_a197988.meetsRim M F) :
  OMA.S_oeis_a197988.meetsRim N (Finset.image (⇑f.equiv) F)
```

- `OMA.S_oeis_a197988.rotation_pentagons_on_rim` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.rotation_pentagons_on_rim {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) (f : OMA.S_oeis_a197988.RimDirectIsomorphism M M)
  (hf : f.equiv ≠ 1) (F : Finset (Fin M.size)) :
  F ∈ OMA.S_oeis_a197988.inside M → F.card = 5 → OMA.S_oeis_a197988.meetsRim M F
```

- `OMA.S_oeis_a197988.commuting_power_at` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.commuting_power_at.{u_1} {A : Type u_1} (p q : Equiv.Perm A) (hcomm : ∀ (a : A), q (p a) = p (q a))
  (d : A) (k : ℕ) (hk : q d = (p ^ k) d) (j : ℕ) : (q ^ j) d = (p ^ (j * k)) d
```

- `OMA.S_oeis_a197988.rim_direct_boundary_shift` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.rim_direct_boundary_shift {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) (f : OMA.S_oeis_a197988.RimDirectIsomorphism M M)
  {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a197988.outside M) :
  f.equiv d = d ∨
    f.equiv d = (OMA.S_oeis_a197988.face M ^ (2 * n + 1)) d ∨
      f.equiv d = (OMA.S_oeis_a197988.face M ^ (2 * (2 * n + 1))) d
```

- `OMA.S_oeis_a197988.nontrivial_rim_direct_boundary_shift` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.nontrivial_rim_direct_boundary_shift {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) (f : OMA.S_oeis_a197988.RimDirectIsomorphism M M)
  (hf : f.equiv ≠ 1) {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a197988.outside M) :
  f.equiv d = (OMA.S_oeis_a197988.face M ^ (2 * n + 1)) d ∨
    f.equiv d = (OMA.S_oeis_a197988.face M ^ (2 * (2 * n + 1))) d
```

### [`RimSymmetry.lean`](lean/RimSymmetry.lean)

**verified (not standalone, imports `BreakEdges.lean`).**

- `OMA.S_oeis_a197988.RimDirectIsomorphism.root_cycle` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimDirectIsomorphism.root_cycle {M N : OMA.S_oeis_a197988.MapData}
  (self : OMA.S_oeis_a197988.RimDirectIsomorphism M N) :
  (OMA.S_oeis_a197988.face N).SameCycle (self.equiv M.root) N.root
```

- `OMA.S_oeis_a197988.RimDirectIsomorphism.maps_outside` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimDirectIsomorphism.maps_outside {M N : OMA.S_oeis_a197988.MapData}
  (f : OMA.S_oeis_a197988.RimDirectIsomorphism M N) {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a197988.outside M) :
  f.equiv d ∈ OMA.S_oeis_a197988.outside N
```

- `OMA.S_oeis_a197988.RimDirectIsomorphism.maps_breaks` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimDirectIsomorphism.maps_breaks {M N : OMA.S_oeis_a197988.MapData}
  (f : OMA.S_oeis_a197988.RimDirectIsomorphism M N) {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a197988.breaks M) :
  f.equiv d ∈ OMA.S_oeis_a197988.breaks N
```

- `OMA.S_oeis_a197988.RimDirectIsomorphism.ext` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimDirectIsomorphism.ext {M N : OMA.S_oeis_a197988.MapData}
  (f : OMA.S_oeis_a197988.RimDirectIsomorphism M N) {word : List ℕ} (hM : OMA.S_oeis_a197988.IsPatch word M)
  (g : OMA.S_oeis_a197988.RimDirectIsomorphism M N) (d : Fin M.size) (hd : f.equiv d = g.equiv d) : f = g
```

- `OMA.S_oeis_a197988.RimDirectIsomorphism.mem_outside_iff` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimDirectIsomorphism.mem_outside_iff {M N : OMA.S_oeis_a197988.MapData}
  (f : OMA.S_oeis_a197988.RimDirectIsomorphism M N) (d : Fin M.size) :
  f.equiv d ∈ OMA.S_oeis_a197988.outside N ↔ d ∈ OMA.S_oeis_a197988.outside M
```

- `OMA.S_oeis_a197988.RimDirectIsomorphism.image_orbit` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimDirectIsomorphism.image_orbit {M N : OMA.S_oeis_a197988.MapData}
  (f : OMA.S_oeis_a197988.RimDirectIsomorphism M N) (d : Fin M.size) :
  Finset.image (⇑f.equiv) (OMA.S_oeis_a197988.orbit (OMA.S_oeis_a197988.face M) d) =
    OMA.S_oeis_a197988.orbit (OMA.S_oeis_a197988.face N) (f.equiv d)
```

- `OMA.S_oeis_a197988.RimDirectIsomorphism.maps_inside` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimDirectIsomorphism.maps_inside {M N : OMA.S_oeis_a197988.MapData}
  (f : OMA.S_oeis_a197988.RimDirectIsomorphism M N) {F : Finset (Fin M.size)} (hF : F ∈ OMA.S_oeis_a197988.inside M) :
  Finset.image (⇑f.equiv) F ∈ OMA.S_oeis_a197988.inside N
```

- `OMA.S_oeis_a197988.rim_direct_count_le_three` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.rim_direct_count_le_three {n : ℕ} {M N : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M)
  (hN : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) N) :
  Nat.card (OMA.S_oeis_a197988.RimDirectIsomorphism M N) ≤ 3
```

- `OMA.S_oeis_a197988.fixedPointFree_perm_three` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.fixedPointFree_perm_three (p : Equiv.Perm (Fin 3)) (h : ∀ (a : Fin 3), p a ≠ a) : p ^ 3 = 1
```

- `OMA.S_oeis_a197988.fixedPointFree_perm_card_three` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.fixedPointFree_perm_card_three.{u_1} {A : Type u_1} [Fintype A] (hc : Fintype.card A = 3)
  (p : Equiv.Perm A) (h : ∀ (a : A), p a ≠ a) : p ^ 3 = 1
```

- `OMA.S_oeis_a197988.rim_direct_cube` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.rim_direct_cube {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M)
  (f : OMA.S_oeis_a197988.RimDirectIsomorphism M M) : f.equiv ^ 3 = 1
```

- `OMA.S_oeis_a197988.rim_direct_no_fixed_dart` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.rim_direct_no_fixed_dart {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) (f : OMA.S_oeis_a197988.RimDirectIsomorphism M M) (hf : f.equiv ≠ 1)
  (d : Fin M.size) : f.equiv d ≠ d
```

- `OMA.S_oeis_a197988.rim_direct_moves_pentagon` · line 159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.rim_direct_moves_pentagon {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) (f : OMA.S_oeis_a197988.RimDirectIsomorphism M M)
  (hf : f.equiv ≠ 1) (F : Finset (Fin M.size)) (hF : F.card = 5) : Finset.image (⇑f.equiv) F ≠ F
```

### [`RootRigidity.lean`](lean/RootRigidity.lean)

**verified (not standalone, imports `Morphisms.lean`).**

- `OMA.S_oeis_a197988.connected_maps_equal` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.connected_maps_equal {M N : OMA.S_oeis_a197988.MapData}
  (hc : ∀ (d e : Fin M.size), Relation.ReflTransGen (OMA.S_oeis_a197988.adjacent M) d e) (f g : Fin M.size → Fin N.size)
  (hft : ∀ (d : Fin M.size), f (M.turn d) = N.turn (f d)) (hgt : ∀ (d : Fin M.size), g (M.turn d) = N.turn (g d))
  (hff : ∀ (d : Fin M.size), f (M.flip d) = N.flip (f d)) (hgf : ∀ (d : Fin M.size), g (M.flip d) = N.flip (g d))
  (d : Fin M.size) (hd : f d = g d) : f = g
```

- `OMA.S_oeis_a197988.DirectIsomorphism.flip_eq` · line 25 · verified · axioms `Quot.sound`

```lean
OMA.S_oeis_a197988.DirectIsomorphism.flip_eq {M N : OMA.S_oeis_a197988.MapData}
  (self : OMA.S_oeis_a197988.DirectIsomorphism M N) (d : Fin M.size) : self.equiv (M.flip d) = N.flip (self.equiv d)
```

- `OMA.S_oeis_a197988.DirectIsomorphism.turn_eq` · line 26 · verified · axioms `Quot.sound`

```lean
OMA.S_oeis_a197988.DirectIsomorphism.turn_eq {M N : OMA.S_oeis_a197988.MapData}
  (self : OMA.S_oeis_a197988.DirectIsomorphism M N) (d : Fin M.size) : self.equiv (M.turn d) = N.turn (self.equiv d)
```

- `OMA.S_oeis_a197988.directIsomorphism_ext` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.directIsomorphism_ext {word : List ℕ} {M N : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) (f g : OMA.S_oeis_a197988.DirectIsomorphism M N) (d : Fin M.size)
  (hd : f.equiv d = g.equiv d) : f = g
```

- `OMA.S_oeis_a197988.finite_directIsomorphisms` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.finite_directIsomorphisms {word : List ℕ} {M N : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) : Finite (OMA.S_oeis_a197988.DirectIsomorphism M N)
```

- `OMA.S_oeis_a197988.directIsomorphism_count_le` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.directIsomorphism_count_le {word : List ℕ} {M N : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) : Nat.card (OMA.S_oeis_a197988.DirectIsomorphism M N) ≤ N.size
```

- `OMA.S_oeis_a197988.directIsomorphism_preserves_face` · line 49 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.directIsomorphism_preserves_face {M N : OMA.S_oeis_a197988.MapData}
  (f : OMA.S_oeis_a197988.DirectIsomorphism M N) (d : Fin M.size) :
  f.equiv ((OMA.S_oeis_a197988.face M) d) = (OMA.S_oeis_a197988.face N) (f.equiv d)
```

- `OMA.S_oeis_a197988.directIsomorphism_preserves_degree` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.directIsomorphism_preserves_degree {M N : OMA.S_oeis_a197988.MapData}
  (f : OMA.S_oeis_a197988.DirectIsomorphism M N) (d : Fin M.size) :
  OMA.S_oeis_a197988.degree M d = OMA.S_oeis_a197988.degree N (f.equiv d)
```

### [`Sample.lean`](lean/Sample.lean)

**verified (not standalone, imports `Reach.lean`).**

- `OMA.S_oeis_a197988.sample_flip` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_flip (d : Fin OMA.S_oeis_a197988.sample.size) :
  OMA.S_oeis_a197988.sample.flip (OMA.S_oeis_a197988.sample.flip d) = d ∧ OMA.S_oeis_a197988.sample.flip d ≠ d
```

- `OMA.S_oeis_a197988.sample_no_loop` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_no_loop (d : Fin OMA.S_oeis_a197988.sample.size) :
  ¬OMA.S_oeis_a197988.sample.turn.SameCycle d (OMA.S_oeis_a197988.sample.flip d)
```

- `OMA.S_oeis_a197988.sample_no_multiple` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_no_multiple (d e : Fin OMA.S_oeis_a197988.sample.size) :
  OMA.S_oeis_a197988.sample.turn.SameCycle d e →
    OMA.S_oeis_a197988.sample.turn.SameCycle (OMA.S_oeis_a197988.sample.flip d) (OMA.S_oeis_a197988.sample.flip e) →
      d = e
```

- `OMA.S_oeis_a197988.sample_vertices` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_vertices : (OMA.S_oeis_a197988.orbits OMA.S_oeis_a197988.sample.turn).card = 10
```

- `OMA.S_oeis_a197988.sample_euler` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_euler :
  (OMA.S_oeis_a197988.orbits OMA.S_oeis_a197988.sample.turn).card +
      (OMA.S_oeis_a197988.orbits (OMA.S_oeis_a197988.face OMA.S_oeis_a197988.sample)).card =
    OMA.S_oeis_a197988.sample.size / 2 + 2
```

- `OMA.S_oeis_a197988.sample_faces_simple` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_faces_simple (d e : Fin OMA.S_oeis_a197988.sample.size) :
  (OMA.S_oeis_a197988.face OMA.S_oeis_a197988.sample).SameCycle d e →
    OMA.S_oeis_a197988.sample.turn.SameCycle d e → d = e
```

- `OMA.S_oeis_a197988.sample_degrees` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_degrees (d : Fin OMA.S_oeis_a197988.sample.size) :
  OMA.S_oeis_a197988.degree OMA.S_oeis_a197988.sample d = 3 ∨
    OMA.S_oeis_a197988.degree OMA.S_oeis_a197988.sample d = 2 ∧
      ∃ e ∈ OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.sample, OMA.S_oeis_a197988.sample.turn.SameCycle d e
```

- `OMA.S_oeis_a197988.sample_inside` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_inside :
  OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.sample = {{1, 19, 21, 6, 3}, {5, 22, 13, 10, 8}, {12, 23, 20, 17, 15}}
```

- `OMA.S_oeis_a197988.sample_face_sizes` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_face_sizes (F : Finset (Fin OMA.S_oeis_a197988.sample.size)) :
  F ∈ OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.sample → F.card = 5 ∨ F.card = 6
```

- `OMA.S_oeis_a197988.sample_pentagons` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_pentagons : {F ∈ OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.sample | F.card = 5}.card = 3
```

- `OMA.S_oeis_a197988.sample_rim` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_rim :
  ∃ d ∈ OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.sample,
    ∃ F ∈ OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.sample, F.card = 5 ∧ OMA.S_oeis_a197988.sample.flip d ∈ F
```

- `OMA.S_oeis_a197988.sample_word` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_word :
  ∃ d ∈ OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.sample,
    OMA.S_oeis_a197988.boundaryWord OMA.S_oeis_a197988.sample d = OMA.S_oeis_a197988.boundary 1 ∨
      OMA.S_oeis_a197988.boundaryWord OMA.S_oeis_a197988.sample d = (OMA.S_oeis_a197988.boundary 1).reverse
```

- `OMA.S_oeis_a197988.sample_rank_zero` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_rank_zero (v d : Fin OMA.S_oeis_a197988.sample.size) :
  ¬OMA.S_oeis_a197988.sample.turn.SameCycle v d →
    OMA.S_oeis_a197988.sampleRanks v d = 0 → d = OMA.S_oeis_a197988.sampleRoots v
```

- `OMA.S_oeis_a197988.sample_rank_step` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_rank_step (v d : Fin OMA.S_oeis_a197988.sample.size) :
  ¬OMA.S_oeis_a197988.sample.turn.SameCycle v d →
    OMA.S_oeis_a197988.sampleRanks v d ≠ 0 →
      ¬OMA.S_oeis_a197988.sample.turn.SameCycle v (OMA.S_oeis_a197988.sampleParents v d) ∧
        OMA.S_oeis_a197988.sampleRanks v (OMA.S_oeis_a197988.sampleParents v d) < OMA.S_oeis_a197988.sampleRanks v d ∧
          OMA.S_oeis_a197988.avoiding OMA.S_oeis_a197988.sample v d (OMA.S_oeis_a197988.sampleParents v d) ∧
            OMA.S_oeis_a197988.avoiding OMA.S_oeis_a197988.sample v (OMA.S_oeis_a197988.sampleParents v d) d
```

- `OMA.S_oeis_a197988.sample_two_connected` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_two_connected (v d e : Fin OMA.S_oeis_a197988.sample.size) :
  ¬OMA.S_oeis_a197988.sample.turn.SameCycle v d →
    ¬OMA.S_oeis_a197988.sample.turn.SameCycle v e →
      Relation.ReflTransGen (OMA.S_oeis_a197988.avoiding OMA.S_oeis_a197988.sample v) d e
```

- `OMA.S_oeis_a197988.sample_spare_vertex` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_spare_vertex (d e : Fin OMA.S_oeis_a197988.sample.size) :
  ∃ v, ¬OMA.S_oeis_a197988.sample.turn.SameCycle v d ∧ ¬OMA.S_oeis_a197988.sample.turn.SameCycle v e
```

- `OMA.S_oeis_a197988.sample_connected` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_connected (d e : Fin OMA.S_oeis_a197988.sample.size) :
  Relation.ReflTransGen (OMA.S_oeis_a197988.adjacent OMA.S_oeis_a197988.sample) d e
```

- `OMA.S_oeis_a197988.sample_isPatch` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_isPatch : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 1) OMA.S_oeis_a197988.sample
```

- `OMA.S_oeis_a197988.classes_one_nonempty` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.classes_one_nonempty : Nonempty (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary 1))
```

### [`SmallCounts.lean`](lean/SmallCounts.lean)

**verified (not standalone, imports `CanonicalOne.lean`, `PentagonInvariant.lean`, `Two0.lean`, `Two1.lean`, `Two2.lean`).**

- `OMA.S_oeis_a197988.two0_pentagonEdges` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.two0_pentagonEdges : OMA.S_oeis_a197988.pentagonEdgeCount OMA.S_oeis_a197988.Two0.sample = 2
```

- `OMA.S_oeis_a197988.two2_pentagonEdges` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.two2_pentagonEdges : OMA.S_oeis_a197988.pentagonEdgeCount OMA.S_oeis_a197988.Two2.sample = 0
```

- `OMA.S_oeis_a197988.threeTwoClasses_injective` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.threeTwoClasses_injective : Function.Injective OMA.S_oeis_a197988.threeTwoClasses
```

- `OMA.S_oeis_a197988.three_le_card_classes_two` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.three_le_card_classes_two [Finite (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary 2))] :
  3 ≤ Nat.card (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary 2))
```

### [`Structural.lean`](lean/Structural.lean)

**verified (not standalone, imports `Basic.lean`).**

- `OMA.S_oeis_a197988.length_side` · line 5 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.length_side (n : ℕ) : (OMA.S_oeis_a197988.side n).length = 2 * n + 1
```

- `OMA.S_oeis_a197988.length_boundary` · line 9 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.length_boundary (n : ℕ) : (OMA.S_oeis_a197988.boundary n).length = 6 * n + 3
```

- `OMA.S_oeis_a197988.length_boundaryWord` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.length_boundaryWord (M : OMA.S_oeis_a197988.MapData) (d : Fin M.size) :
  (OMA.S_oeis_a197988.boundaryWord M d).length = (OMA.S_oeis_a197988.outside M).card
```

- `OMA.S_oeis_a197988.outside_card` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.outside_card {n : ℕ} {M : OMA.S_oeis_a197988.MapData}
  (h : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) : (OMA.S_oeis_a197988.outside M).card = 6 * n + 3
```

- `OMA.S_oeis_a197988.mem_orbit` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.mem_orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (d e : Fin k) :
  e ∈ OMA.S_oeis_a197988.orbit r d ↔ r.SameCycle d e
```

- `OMA.S_oeis_a197988.mem_own_orbit` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.mem_own_orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) : d ∈ OMA.S_oeis_a197988.orbit r d
```

- `OMA.S_oeis_a197988.orbit_mem_orbits` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.orbit_mem_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
  OMA.S_oeis_a197988.orbit r d ∈ OMA.S_oeis_a197988.orbits r
```

- `OMA.S_oeis_a197988.orbit_eq_of_mem` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.orbit_eq_of_mem {k : ℕ} (r : Equiv.Perm (Fin k)) (d e : Fin k)
  (h : e ∈ OMA.S_oeis_a197988.orbit r d) : OMA.S_oeis_a197988.orbit r e = OMA.S_oeis_a197988.orbit r d
```

- `OMA.S_oeis_a197988.orbits_disjoint` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.orbits_disjoint {k : ℕ} (r : Equiv.Perm (Fin k)) {A B : Finset (Fin k)}
  (ha : A ∈ OMA.S_oeis_a197988.orbits r) (hb : B ∈ OMA.S_oeis_a197988.orbits r) (hne : A ≠ B) : Disjoint A B
```

- `OMA.S_oeis_a197988.union_orbits` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.union_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) :
  (OMA.S_oeis_a197988.orbits r).biUnion id = Finset.univ
```

- `OMA.S_oeis_a197988.sum_card_orbits` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sum_card_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) : ∑ F ∈ OMA.S_oeis_a197988.orbits r, F.card = k
```

- `OMA.S_oeis_a197988.face_counting` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.face_counting (M : OMA.S_oeis_a197988.MapData) :
  (OMA.S_oeis_a197988.outside M).card + ∑ F ∈ OMA.S_oeis_a197988.inside M, F.card = M.size
```

- `OMA.S_oeis_a197988.interior_counting` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.interior_counting {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (h : OMA.S_oeis_a197988.IsPatch word M) :
  ∑ F ∈ OMA.S_oeis_a197988.inside M, F.card = 15 + 6 * {F ∈ OMA.S_oeis_a197988.inside M | F.card = 6}.card
```

- `OMA.S_oeis_a197988.size_eq` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.size_eq {n : ℕ} {M : OMA.S_oeis_a197988.MapData}
  (h : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) :
  M.size = 6 * {F ∈ OMA.S_oeis_a197988.inside M | F.card = 6}.card + 6 * n + 18
```

- `OMA.S_oeis_a197988.size_lower_bound` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.size_lower_bound {n : ℕ} {M : OMA.S_oeis_a197988.MapData}
  (h : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) : 6 * n + 18 ≤ M.size
```

- `OMA.S_oeis_a197988.finite_patches_of_bound` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.finite_patches_of_bound (word : List ℕ) (B : ℕ)
  (hB : ∀ (M : OMA.S_oeis_a197988.MapData), OMA.S_oeis_a197988.IsPatch word M → M.size ≤ B) :
  Finite { M // OMA.S_oeis_a197988.IsPatch word M }
```

- `OMA.S_oeis_a197988.finite_classes_of_bound` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.finite_classes_of_bound (word : List ℕ) (B : ℕ)
  (hB : ∀ (M : OMA.S_oeis_a197988.MapData), OMA.S_oeis_a197988.IsPatch word M → M.size ≤ B) :
  Finite (OMA.S_oeis_a197988.Classes word)
```

- `OMA.S_oeis_a197988.number_faces` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.number_faces {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (h : OMA.S_oeis_a197988.IsPatch word M) :
  (OMA.S_oeis_a197988.orbits (OMA.S_oeis_a197988.face M)).card = {F ∈ OMA.S_oeis_a197988.inside M | F.card = 6}.card + 4
```

- `OMA.S_oeis_a197988.number_vertices` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.number_vertices {n : ℕ} {M : OMA.S_oeis_a197988.MapData}
  (h : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) :
  (OMA.S_oeis_a197988.orbits M.turn).card = 2 * {F ∈ OMA.S_oeis_a197988.inside M | F.card = 6}.card + 3 * n + 7
```

- `OMA.S_oeis_a197988.finite_classes_of_hexagon_bound` · line 143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.finite_classes_of_hexagon_bound (n H : ℕ)
  (hh :
    ∀ (M : OMA.S_oeis_a197988.MapData),
      OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M →
        {F ∈ OMA.S_oeis_a197988.inside M | F.card = 6}.card ≤ H) :
  Finite (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n))
```

- `OMA.S_oeis_a197988.isomorphic_size` · line 153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.isomorphic_size {M N : OMA.S_oeis_a197988.MapData} (h : OMA.S_oeis_a197988.Isomorphic M N) :
  M.size = N.size
```

- `OMA.S_oeis_a197988.classSize_mk` · line 160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.classSize_mk (word : List ℕ) (M : OMA.S_oeis_a197988.MapData)
  (h : OMA.S_oeis_a197988.IsPatch word M) :
  OMA.S_oeis_a197988.classSize word (Quot.mk (fun P Q => OMA.S_oeis_a197988.Isomorphic ↑P ↑Q) ⟨M, h⟩) = M.size
```

- `OMA.S_oeis_a197988.bounded_of_finite_classes` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.bounded_of_finite_classes (word : List ℕ) [Finite (OMA.S_oeis_a197988.Classes word)] :
  ∃ B, ∀ (M : OMA.S_oeis_a197988.MapData), OMA.S_oeis_a197988.IsPatch word M → M.size ≤ B
```

- `OMA.S_oeis_a197988.finite_classes_iff_bounded` · line 171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.finite_classes_iff_bounded (word : List ℕ) :
  Finite (OMA.S_oeis_a197988.Classes word) ↔
    ∃ B, ∀ (M : OMA.S_oeis_a197988.MapData), OMA.S_oeis_a197988.IsPatch word M → M.size ≤ B
```

- `OMA.S_oeis_a197988.finite_classes_iff_hexagon_bound` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.finite_classes_iff_hexagon_bound (n : ℕ) :
  Finite (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n)) ↔
    ∃ H,
      ∀ (M : OMA.S_oeis_a197988.MapData),
        OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M →
          {F ∈ OMA.S_oeis_a197988.inside M | F.card = 6}.card ≤ H
```

### [`SymmetryProbe.lean`](lean/unverified/SymmetryProbe.lean)

**unverified (not standalone, imports `RimSymmetry.lean`) — fails.**

First error

> Unknown constant `Equiv.Perm.subtypePermHom`

No named theorems or lemmas found.

### [`Two0.lean`](lean/Two0.lean)

**verified (not standalone, imports `Two0Data.lean`).**

- `OMA.S_oeis_a197988.Two0.sample_isPatch` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_isPatch :
  OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 2) OMA.S_oeis_a197988.Two0.sample
```

### [`Two0Data.lean`](lean/Two0Data.lean)

**verified (not standalone, imports `OrbitCertificate.lean`, `Reach.lean`, `WalkInvariant.lean`).**

- `OMA.S_oeis_a197988.Two0.turn_label_invariant` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.turn_label_invariant (d : Fin 54) :
  OMA.S_oeis_a197988.Two0.turnLabel (OMA.S_oeis_a197988.Two0.sampleTurn d) = OMA.S_oeis_a197988.Two0.turnLabel d
```

- `OMA.S_oeis_a197988.Two0.turn_paths` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.turn_paths (d : Fin 54) :
  (OMA.S_oeis_a197988.Two0.sampleTurn ^ OMA.S_oeis_a197988.Two0.turnSteps d) d =
    OMA.S_oeis_a197988.Two0.turnRepresentative (OMA.S_oeis_a197988.Two0.turnLabel d)
```

- `OMA.S_oeis_a197988.Two0.turn_label_membership` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.turn_label_membership (d e : Fin 54) :
  OMA.S_oeis_a197988.Two0.turnLabel d = OMA.S_oeis_a197988.Two0.turnLabel e ↔
    e ∈ OMA.S_oeis_a197988.Two0.turnOrbitTable d
```

- `OMA.S_oeis_a197988.Two0.turn_orbit_table` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.turn_orbit_table (d : Fin 54) :
  OMA.S_oeis_a197988.orbit OMA.S_oeis_a197988.Two0.sampleTurn d = OMA.S_oeis_a197988.Two0.turnOrbitTable d
```

- `OMA.S_oeis_a197988.Two0.turn_sameCycle` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.turn_sameCycle (d e : Fin 54) :
  OMA.S_oeis_a197988.Two0.sampleTurn.SameCycle d e ↔ e ∈ OMA.S_oeis_a197988.Two0.turnOrbitTable d
```

- `OMA.S_oeis_a197988.Two0.turn_orbits` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.turn_orbits :
  OMA.S_oeis_a197988.orbits OMA.S_oeis_a197988.Two0.sampleTurn =
    {{0, 1}, {2, 3}, {4, 5, 6}, {7, 8}, {9, 10, 11}, {12, 13}, {14, 15}, {16, 17, 18}, {19, 20}, {21, 22, 23}, {24, 25},
      {26, 27}, {28, 29, 30}, {31, 32}, {33, 34, 35}, {36, 37, 38}, {39, 40, 41}, {42, 43, 44}, {45, 46, 47},
      {48, 49, 50}, {51, 52, 53}}
```

- `OMA.S_oeis_a197988.Two0.face_label_invariant` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.face_label_invariant (d : Fin 54) :
  OMA.S_oeis_a197988.Two0.faceLabel ((OMA.S_oeis_a197988.Two0.sampleTurn * OMA.S_oeis_a197988.Two0.sampleFlip) d) =
    OMA.S_oeis_a197988.Two0.faceLabel d
```

- `OMA.S_oeis_a197988.Two0.face_paths` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.face_paths (d : Fin 54) :
  ((OMA.S_oeis_a197988.Two0.sampleTurn * OMA.S_oeis_a197988.Two0.sampleFlip) ^ OMA.S_oeis_a197988.Two0.faceSteps d) d =
    OMA.S_oeis_a197988.Two0.faceRepresentative (OMA.S_oeis_a197988.Two0.faceLabel d)
```

- `OMA.S_oeis_a197988.Two0.face_label_membership` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.face_label_membership (d e : Fin 54) :
  OMA.S_oeis_a197988.Two0.faceLabel d = OMA.S_oeis_a197988.Two0.faceLabel e ↔
    e ∈ OMA.S_oeis_a197988.Two0.faceOrbitTable d
```

- `OMA.S_oeis_a197988.Two0.face_orbit_table` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.face_orbit_table (d : Fin 54) :
  OMA.S_oeis_a197988.orbit (OMA.S_oeis_a197988.Two0.sampleTurn * OMA.S_oeis_a197988.Two0.sampleFlip) d =
    OMA.S_oeis_a197988.Two0.faceOrbitTable d
```

- `OMA.S_oeis_a197988.Two0.face_sameCycle` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.face_sameCycle (d e : Fin 54) :
  (OMA.S_oeis_a197988.Two0.sampleTurn * OMA.S_oeis_a197988.Two0.sampleFlip).SameCycle d e ↔
    e ∈ OMA.S_oeis_a197988.Two0.faceOrbitTable d
```

- `OMA.S_oeis_a197988.Two0.face_orbits` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.face_orbits :
  OMA.S_oeis_a197988.orbits (OMA.S_oeis_a197988.Two0.sampleTurn * OMA.S_oeis_a197988.Two0.sampleFlip) =
    {{0, 2, 4, 7, 9, 12, 14, 16, 19, 21, 24, 26, 28, 31, 33}, {1, 3, 6, 34, 36}, {5, 8, 11, 37, 41, 43},
      {10, 13, 15, 18, 39, 47}, {17, 20, 23, 45, 50}, {22, 25, 27, 30, 48, 53}, {29, 32, 35, 38, 42, 51},
      {40, 44, 46, 49, 52}}
```

- `OMA.S_oeis_a197988.Two0.sample_outside` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_outside :
  OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.Two0.sample = OMA.S_oeis_a197988.Two0.faceOrbitTable 0
```

- `OMA.S_oeis_a197988.Two0.sample_flip` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_flip (d : Fin OMA.S_oeis_a197988.Two0.sample.size) :
  OMA.S_oeis_a197988.Two0.sample.flip (OMA.S_oeis_a197988.Two0.sample.flip d) = d ∧
    OMA.S_oeis_a197988.Two0.sample.flip d ≠ d
```

- `OMA.S_oeis_a197988.Two0.sample_no_loop` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_no_loop (d : Fin 54) :
  ¬OMA.S_oeis_a197988.Two0.sampleTurn.SameCycle d (OMA.S_oeis_a197988.Two0.sample.flip d)
```

- `OMA.S_oeis_a197988.Two0.sample_no_multiple` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_no_multiple (d e : Fin 54) :
  OMA.S_oeis_a197988.Two0.sampleTurn.SameCycle d e →
    OMA.S_oeis_a197988.Two0.sampleTurn.SameCycle (OMA.S_oeis_a197988.Two0.sample.flip d)
        (OMA.S_oeis_a197988.Two0.sample.flip e) →
      d = e
```

- `OMA.S_oeis_a197988.Two0.sample_vertices` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_vertices : 3 ≤ (OMA.S_oeis_a197988.orbits OMA.S_oeis_a197988.Two0.sampleTurn).card
```

- `OMA.S_oeis_a197988.Two0.sample_euler` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_euler :
  (OMA.S_oeis_a197988.orbits OMA.S_oeis_a197988.Two0.sampleTurn).card +
      (OMA.S_oeis_a197988.orbits (OMA.S_oeis_a197988.Two0.sampleTurn * OMA.S_oeis_a197988.Two0.sampleFlip)).card =
    OMA.S_oeis_a197988.Two0.sample.size / 2 + 2
```

- `OMA.S_oeis_a197988.Two0.sample_faces_simple` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_faces_simple (d e : Fin 54) :
  (OMA.S_oeis_a197988.Two0.sampleTurn * OMA.S_oeis_a197988.Two0.sampleFlip).SameCycle d e →
    OMA.S_oeis_a197988.Two0.sampleTurn.SameCycle d e → d = e
```

- `OMA.S_oeis_a197988.Two0.sample_degrees` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_degrees (d : Fin OMA.S_oeis_a197988.Two0.sample.size) :
  OMA.S_oeis_a197988.degree OMA.S_oeis_a197988.Two0.sample d = 3 ∨
    OMA.S_oeis_a197988.degree OMA.S_oeis_a197988.Two0.sample d = 2 ∧
      ∃ e ∈ OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.Two0.sample, OMA.S_oeis_a197988.Two0.sampleTurn.SameCycle d e
```

- `OMA.S_oeis_a197988.Two0.sample_inside` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_inside :
  OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.Two0.sample =
    {{1, 34, 36, 6, 3}, {5, 37, 43, 41, 11, 8}, {10, 39, 47, 18, 15, 13}, {17, 45, 50, 23, 20},
      {22, 48, 53, 30, 27, 25}, {29, 51, 42, 38, 35, 32}, {40, 44, 52, 49, 46}}
```

- `OMA.S_oeis_a197988.Two0.sample_face_sizes` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_face_sizes (F : Finset (Fin OMA.S_oeis_a197988.Two0.sample.size)) :
  F ∈ OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.Two0.sample → F.card = 5 ∨ F.card = 6
```

- `OMA.S_oeis_a197988.Two0.sample_pentagons` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_pentagons :
  {F ∈ OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.Two0.sample | F.card = 5}.card = 3
```

- `OMA.S_oeis_a197988.Two0.sample_rim` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_rim :
  ∃ d ∈ OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.Two0.sample,
    ∃ F ∈ OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.Two0.sample,
      F.card = 5 ∧ OMA.S_oeis_a197988.Two0.sample.flip d ∈ F
```

- `OMA.S_oeis_a197988.Two0.sample_word` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_word :
  ∃ d ∈ OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.Two0.sample,
    OMA.S_oeis_a197988.boundaryWord OMA.S_oeis_a197988.Two0.sample d = OMA.S_oeis_a197988.boundary 2 ∨
      OMA.S_oeis_a197988.boundaryWord OMA.S_oeis_a197988.Two0.sample d = (OMA.S_oeis_a197988.boundary 2).reverse
```

- `OMA.S_oeis_a197988.Two0.sample_rank_zero` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_rank_zero (v d : Fin 54) :
  ¬OMA.S_oeis_a197988.Two0.sampleTurn.SameCycle v d →
    OMA.S_oeis_a197988.Two0.sampleRanks v d = 0 → d = OMA.S_oeis_a197988.Two0.sampleRoots v
```

- `OMA.S_oeis_a197988.Two0.sample_rank_step` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_rank_step (v d : Fin 54) :
  ¬OMA.S_oeis_a197988.Two0.sampleTurn.SameCycle v d →
    OMA.S_oeis_a197988.Two0.sampleRanks v d ≠ 0 →
      ¬OMA.S_oeis_a197988.Two0.sampleTurn.SameCycle v (OMA.S_oeis_a197988.Two0.sampleParents v d) ∧
        OMA.S_oeis_a197988.Two0.sampleRanks v (OMA.S_oeis_a197988.Two0.sampleParents v d) <
            OMA.S_oeis_a197988.Two0.sampleRanks v d ∧
          OMA.S_oeis_a197988.avoiding OMA.S_oeis_a197988.Two0.sample v d (OMA.S_oeis_a197988.Two0.sampleParents v d) ∧
            OMA.S_oeis_a197988.avoiding OMA.S_oeis_a197988.Two0.sample v (OMA.S_oeis_a197988.Two0.sampleParents v d) d
```

- `OMA.S_oeis_a197988.Two0.sample_two_connected` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_two_connected (v d e : Fin 54) :
  ¬OMA.S_oeis_a197988.Two0.sampleTurn.SameCycle v d →
    ¬OMA.S_oeis_a197988.Two0.sampleTurn.SameCycle v e →
      Relation.ReflTransGen (OMA.S_oeis_a197988.avoiding OMA.S_oeis_a197988.Two0.sample v) d e
```

- `OMA.S_oeis_a197988.Two0.sample_spare_vertex` · line 143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_spare_vertex (d e : Fin 54) :
  ∃ v, ¬OMA.S_oeis_a197988.Two0.sampleTurn.SameCycle v d ∧ ¬OMA.S_oeis_a197988.Two0.sampleTurn.SameCycle v e
```

- `OMA.S_oeis_a197988.Two0.sample_connected` · line 147 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_connected (d e : Fin OMA.S_oeis_a197988.Two0.sample.size) :
  Relation.ReflTransGen (OMA.S_oeis_a197988.adjacent OMA.S_oeis_a197988.Two0.sample) d e
```

### [`Two0Wrap.lean`](lean/unverified/Two0Wrap.lean)

**unverified (not standalone, imports `Two0Data.lean`) — fails.**

First error

> Details omitted by the publication scan.

- `wrap1` · line 5 · unverified · axioms unavailable

```lean
lemma wrap1 : ∀ d, sample.flip (sample.flip d)=d ∧ sample.flip d≠d
```

- `wrap2` · line 7 · unverified · axioms unavailable

```lean
lemma wrap2 : ∀ d, ¬sample.turn.SameCycle d (sample.flip d)
```

- `wrap3` · line 9 · unverified · axioms unavailable

```lean
lemma wrap3 : ∀ d e, sample.turn.SameCycle d e → sample.turn.SameCycle (sample.flip d) (sample.flip e) → d=e
```

- `wrap4` · line 11 · unverified · axioms unavailable

```lean
lemma wrap4 : ∀ d e, Relation.ReflTransGen (adjacent sample) d e
```

- `wrap5` · line 13 · unverified · axioms unavailable

```lean
lemma wrap5 : 3≤(orbits sample.turn).card
```

- `wrap6` · line 15 · unverified · axioms unavailable

```lean
lemma wrap6 : ∀ v d e, ¬sample.turn.SameCycle v d → ¬sample.turn.SameCycle v e → Relation.ReflTransGen (avoiding sample v) d e
```

- `wrap7` · line 17 · unverified · axioms unavailable

```lean
lemma wrap7 : (orbits sample.turn).card+(orbits(face sample)).card=sample.size/2+2
```

- `wrap8` · line 19 · unverified · axioms unavailable

```lean
lemma wrap8 : ∀ d e, (face sample).SameCycle d e → sample.turn.SameCycle d e → d=e
```

- `wrap9` · line 21 · unverified · axioms unavailable

```lean
lemma wrap9 : ∀ d, degree sample d=3 ∨ (degree sample d=2 ∧ ∃e∈outside sample,sample.turn.SameCycle d e)
```

- `wrap10` · line 23 · unverified · axioms unavailable

```lean
lemma wrap10 : ∀ F∈inside sample,F.card=5∨F.card=6
```

- `wrap11` · line 25 · unverified · axioms unavailable

```lean
lemma wrap11 : ((inside sample).filter(fun F=>F.card=5)).card=3
```

- `wrap12` · line 27 · unverified · axioms unavailable

```lean
lemma wrap12 : ∃d∈outside sample,∃F∈inside sample,F.card=5∧sample.flip d∈F
```

- `wrap13` · line 29 · unverified · axioms unavailable

```lean
lemma wrap13 : ∃d∈outside sample,boundaryWord sample d=boundary 2∨boundaryWord sample d=(boundary 2).reverse
```

- `wrap_final` · line 31 · unverified · axioms unavailable

```lean
lemma wrap_final : IsPatch (boundary 2) sample
```

### [`Two1.lean`](lean/Two1.lean)

**verified (not standalone, imports `Two1Data.lean`).**

- `OMA.S_oeis_a197988.Two1.sample_isPatch` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_isPatch :
  OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 2) OMA.S_oeis_a197988.Two1.sample
```

### [`Two1Data.lean`](lean/Two1Data.lean)

**verified (not standalone, imports `OrbitCertificate.lean`, `Reach.lean`, `WalkInvariant.lean`).**

- `OMA.S_oeis_a197988.Two1.turn_label_invariant` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.turn_label_invariant (d : Fin 48) :
  OMA.S_oeis_a197988.Two1.turnLabel (OMA.S_oeis_a197988.Two1.sampleTurn d) = OMA.S_oeis_a197988.Two1.turnLabel d
```

- `OMA.S_oeis_a197988.Two1.turn_paths` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.turn_paths (d : Fin 48) :
  (OMA.S_oeis_a197988.Two1.sampleTurn ^ OMA.S_oeis_a197988.Two1.turnSteps d) d =
    OMA.S_oeis_a197988.Two1.turnRepresentative (OMA.S_oeis_a197988.Two1.turnLabel d)
```

- `OMA.S_oeis_a197988.Two1.turn_label_membership` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.turn_label_membership (d e : Fin 48) :
  OMA.S_oeis_a197988.Two1.turnLabel d = OMA.S_oeis_a197988.Two1.turnLabel e ↔
    e ∈ OMA.S_oeis_a197988.Two1.turnOrbitTable d
```

- `OMA.S_oeis_a197988.Two1.turn_orbit_table` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.turn_orbit_table (d : Fin 48) :
  OMA.S_oeis_a197988.orbit OMA.S_oeis_a197988.Two1.sampleTurn d = OMA.S_oeis_a197988.Two1.turnOrbitTable d
```

- `OMA.S_oeis_a197988.Two1.turn_sameCycle` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.turn_sameCycle (d e : Fin 48) :
  OMA.S_oeis_a197988.Two1.sampleTurn.SameCycle d e ↔ e ∈ OMA.S_oeis_a197988.Two1.turnOrbitTable d
```

- `OMA.S_oeis_a197988.Two1.turn_orbits` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.turn_orbits :
  OMA.S_oeis_a197988.orbits OMA.S_oeis_a197988.Two1.sampleTurn =
    {{0, 1}, {2, 3}, {4, 5, 6}, {7, 8}, {9, 10, 11}, {12, 13}, {14, 15}, {16, 17, 18}, {19, 20}, {21, 22, 23}, {24, 25},
      {26, 27}, {28, 29, 30}, {31, 32}, {33, 34, 35}, {36, 37, 38}, {39, 40, 41}, {42, 43, 44}, {45, 46, 47}}
```

- `OMA.S_oeis_a197988.Two1.face_label_invariant` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.face_label_invariant (d : Fin 48) :
  OMA.S_oeis_a197988.Two1.faceLabel ((OMA.S_oeis_a197988.Two1.sampleTurn * OMA.S_oeis_a197988.Two1.sampleFlip) d) =
    OMA.S_oeis_a197988.Two1.faceLabel d
```

- `OMA.S_oeis_a197988.Two1.face_paths` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.face_paths (d : Fin 48) :
  ((OMA.S_oeis_a197988.Two1.sampleTurn * OMA.S_oeis_a197988.Two1.sampleFlip) ^ OMA.S_oeis_a197988.Two1.faceSteps d) d =
    OMA.S_oeis_a197988.Two1.faceRepresentative (OMA.S_oeis_a197988.Two1.faceLabel d)
```

- `OMA.S_oeis_a197988.Two1.face_label_membership` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.face_label_membership (d e : Fin 48) :
  OMA.S_oeis_a197988.Two1.faceLabel d = OMA.S_oeis_a197988.Two1.faceLabel e ↔
    e ∈ OMA.S_oeis_a197988.Two1.faceOrbitTable d
```

- `OMA.S_oeis_a197988.Two1.face_orbit_table` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.face_orbit_table (d : Fin 48) :
  OMA.S_oeis_a197988.orbit (OMA.S_oeis_a197988.Two1.sampleTurn * OMA.S_oeis_a197988.Two1.sampleFlip) d =
    OMA.S_oeis_a197988.Two1.faceOrbitTable d
```

- `OMA.S_oeis_a197988.Two1.face_sameCycle` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.face_sameCycle (d e : Fin 48) :
  (OMA.S_oeis_a197988.Two1.sampleTurn * OMA.S_oeis_a197988.Two1.sampleFlip).SameCycle d e ↔
    e ∈ OMA.S_oeis_a197988.Two1.faceOrbitTable d
```

- `OMA.S_oeis_a197988.Two1.face_orbits` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.face_orbits :
  OMA.S_oeis_a197988.orbits (OMA.S_oeis_a197988.Two1.sampleTurn * OMA.S_oeis_a197988.Two1.sampleFlip) =
    {{0, 2, 4, 7, 9, 12, 14, 16, 19, 21, 24, 26, 28, 31, 33}, {1, 3, 6, 34, 36}, {5, 8, 11, 37, 40, 43},
      {10, 13, 15, 18, 41}, {17, 20, 23, 39, 44, 46}, {22, 25, 27, 30, 47}, {29, 32, 35, 38, 42, 45}}
```

- `OMA.S_oeis_a197988.Two1.sample_outside` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_outside :
  OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.Two1.sample = OMA.S_oeis_a197988.Two1.faceOrbitTable 0
```

- `OMA.S_oeis_a197988.Two1.sample_flip` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_flip (d : Fin OMA.S_oeis_a197988.Two1.sample.size) :
  OMA.S_oeis_a197988.Two1.sample.flip (OMA.S_oeis_a197988.Two1.sample.flip d) = d ∧
    OMA.S_oeis_a197988.Two1.sample.flip d ≠ d
```

- `OMA.S_oeis_a197988.Two1.sample_no_loop` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_no_loop (d : Fin 48) :
  ¬OMA.S_oeis_a197988.Two1.sampleTurn.SameCycle d (OMA.S_oeis_a197988.Two1.sample.flip d)
```

- `OMA.S_oeis_a197988.Two1.sample_no_multiple` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_no_multiple (d e : Fin 48) :
  OMA.S_oeis_a197988.Two1.sampleTurn.SameCycle d e →
    OMA.S_oeis_a197988.Two1.sampleTurn.SameCycle (OMA.S_oeis_a197988.Two1.sample.flip d)
        (OMA.S_oeis_a197988.Two1.sample.flip e) →
      d = e
```

- `OMA.S_oeis_a197988.Two1.sample_vertices` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_vertices : 3 ≤ (OMA.S_oeis_a197988.orbits OMA.S_oeis_a197988.Two1.sampleTurn).card
```

- `OMA.S_oeis_a197988.Two1.sample_euler` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_euler :
  (OMA.S_oeis_a197988.orbits OMA.S_oeis_a197988.Two1.sampleTurn).card +
      (OMA.S_oeis_a197988.orbits (OMA.S_oeis_a197988.Two1.sampleTurn * OMA.S_oeis_a197988.Two1.sampleFlip)).card =
    OMA.S_oeis_a197988.Two1.sample.size / 2 + 2
```

- `OMA.S_oeis_a197988.Two1.sample_faces_simple` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_faces_simple (d e : Fin 48) :
  (OMA.S_oeis_a197988.Two1.sampleTurn * OMA.S_oeis_a197988.Two1.sampleFlip).SameCycle d e →
    OMA.S_oeis_a197988.Two1.sampleTurn.SameCycle d e → d = e
```

- `OMA.S_oeis_a197988.Two1.sample_degrees` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_degrees (d : Fin OMA.S_oeis_a197988.Two1.sample.size) :
  OMA.S_oeis_a197988.degree OMA.S_oeis_a197988.Two1.sample d = 3 ∨
    OMA.S_oeis_a197988.degree OMA.S_oeis_a197988.Two1.sample d = 2 ∧
      ∃ e ∈ OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.Two1.sample, OMA.S_oeis_a197988.Two1.sampleTurn.SameCycle d e
```

- `OMA.S_oeis_a197988.Two1.sample_inside` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_inside :
  OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.Two1.sample =
    {{1, 34, 36, 6, 3}, {5, 37, 43, 40, 11, 8}, {10, 41, 18, 15, 13}, {17, 39, 44, 46, 23, 20}, {22, 47, 30, 27, 25},
      {29, 45, 42, 38, 35, 32}}
```

- `OMA.S_oeis_a197988.Two1.sample_face_sizes` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_face_sizes (F : Finset (Fin OMA.S_oeis_a197988.Two1.sample.size)) :
  F ∈ OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.Two1.sample → F.card = 5 ∨ F.card = 6
```

- `OMA.S_oeis_a197988.Two1.sample_pentagons` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_pentagons :
  {F ∈ OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.Two1.sample | F.card = 5}.card = 3
```

- `OMA.S_oeis_a197988.Two1.sample_rim` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_rim :
  ∃ d ∈ OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.Two1.sample,
    ∃ F ∈ OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.Two1.sample,
      F.card = 5 ∧ OMA.S_oeis_a197988.Two1.sample.flip d ∈ F
```

- `OMA.S_oeis_a197988.Two1.sample_word` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_word :
  ∃ d ∈ OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.Two1.sample,
    OMA.S_oeis_a197988.boundaryWord OMA.S_oeis_a197988.Two1.sample d = OMA.S_oeis_a197988.boundary 2 ∨
      OMA.S_oeis_a197988.boundaryWord OMA.S_oeis_a197988.Two1.sample d = (OMA.S_oeis_a197988.boundary 2).reverse
```

- `OMA.S_oeis_a197988.Two1.sample_rank_zero` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_rank_zero (v d : Fin 48) :
  ¬OMA.S_oeis_a197988.Two1.sampleTurn.SameCycle v d →
    OMA.S_oeis_a197988.Two1.sampleRanks v d = 0 → d = OMA.S_oeis_a197988.Two1.sampleRoots v
```

- `OMA.S_oeis_a197988.Two1.sample_rank_step` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_rank_step (v d : Fin 48) :
  ¬OMA.S_oeis_a197988.Two1.sampleTurn.SameCycle v d →
    OMA.S_oeis_a197988.Two1.sampleRanks v d ≠ 0 →
      ¬OMA.S_oeis_a197988.Two1.sampleTurn.SameCycle v (OMA.S_oeis_a197988.Two1.sampleParents v d) ∧
        OMA.S_oeis_a197988.Two1.sampleRanks v (OMA.S_oeis_a197988.Two1.sampleParents v d) <
            OMA.S_oeis_a197988.Two1.sampleRanks v d ∧
          OMA.S_oeis_a197988.avoiding OMA.S_oeis_a197988.Two1.sample v d (OMA.S_oeis_a197988.Two1.sampleParents v d) ∧
            OMA.S_oeis_a197988.avoiding OMA.S_oeis_a197988.Two1.sample v (OMA.S_oeis_a197988.Two1.sampleParents v d) d
```

- `OMA.S_oeis_a197988.Two1.sample_two_connected` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_two_connected (v d e : Fin 48) :
  ¬OMA.S_oeis_a197988.Two1.sampleTurn.SameCycle v d →
    ¬OMA.S_oeis_a197988.Two1.sampleTurn.SameCycle v e →
      Relation.ReflTransGen (OMA.S_oeis_a197988.avoiding OMA.S_oeis_a197988.Two1.sample v) d e
```

- `OMA.S_oeis_a197988.Two1.sample_spare_vertex` · line 143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_spare_vertex (d e : Fin 48) :
  ∃ v, ¬OMA.S_oeis_a197988.Two1.sampleTurn.SameCycle v d ∧ ¬OMA.S_oeis_a197988.Two1.sampleTurn.SameCycle v e
```

- `OMA.S_oeis_a197988.Two1.sample_connected` · line 147 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_connected (d e : Fin OMA.S_oeis_a197988.Two1.sample.size) :
  Relation.ReflTransGen (OMA.S_oeis_a197988.adjacent OMA.S_oeis_a197988.Two1.sample) d e
```

### [`Two2.lean`](lean/Two2.lean)

**verified (not standalone, imports `Two2Data.lean`).**

- `OMA.S_oeis_a197988.Two2.sample_isPatch` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_isPatch :
  OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 2) OMA.S_oeis_a197988.Two2.sample
```

### [`Two2Data.lean`](lean/Two2Data.lean)

**verified (not standalone, imports `OrbitCertificate.lean`, `Reach.lean`, `WalkInvariant.lean`).**

- `OMA.S_oeis_a197988.Two2.turn_label_invariant` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.turn_label_invariant (d : Fin 54) :
  OMA.S_oeis_a197988.Two2.turnLabel (OMA.S_oeis_a197988.Two2.sampleTurn d) = OMA.S_oeis_a197988.Two2.turnLabel d
```

- `OMA.S_oeis_a197988.Two2.turn_paths` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.turn_paths (d : Fin 54) :
  (OMA.S_oeis_a197988.Two2.sampleTurn ^ OMA.S_oeis_a197988.Two2.turnSteps d) d =
    OMA.S_oeis_a197988.Two2.turnRepresentative (OMA.S_oeis_a197988.Two2.turnLabel d)
```

- `OMA.S_oeis_a197988.Two2.turn_label_membership` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.turn_label_membership (d e : Fin 54) :
  OMA.S_oeis_a197988.Two2.turnLabel d = OMA.S_oeis_a197988.Two2.turnLabel e ↔
    e ∈ OMA.S_oeis_a197988.Two2.turnOrbitTable d
```

- `OMA.S_oeis_a197988.Two2.turn_orbit_table` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.turn_orbit_table (d : Fin 54) :
  OMA.S_oeis_a197988.orbit OMA.S_oeis_a197988.Two2.sampleTurn d = OMA.S_oeis_a197988.Two2.turnOrbitTable d
```

- `OMA.S_oeis_a197988.Two2.turn_sameCycle` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.turn_sameCycle (d e : Fin 54) :
  OMA.S_oeis_a197988.Two2.sampleTurn.SameCycle d e ↔ e ∈ OMA.S_oeis_a197988.Two2.turnOrbitTable d
```

- `OMA.S_oeis_a197988.Two2.turn_orbits` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.turn_orbits :
  OMA.S_oeis_a197988.orbits OMA.S_oeis_a197988.Two2.sampleTurn =
    {{0, 1}, {2, 3}, {4, 5, 6}, {7, 8}, {9, 10, 11}, {12, 13}, {14, 15}, {16, 17, 18}, {19, 20}, {21, 22, 23}, {24, 25},
      {26, 27}, {28, 29, 30}, {31, 32}, {33, 34, 35}, {36, 37, 38}, {39, 40, 41}, {42, 43, 44}, {45, 46, 47},
      {48, 49, 50}, {51, 52, 53}}
```

- `OMA.S_oeis_a197988.Two2.face_label_invariant` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.face_label_invariant (d : Fin 54) :
  OMA.S_oeis_a197988.Two2.faceLabel ((OMA.S_oeis_a197988.Two2.sampleTurn * OMA.S_oeis_a197988.Two2.sampleFlip) d) =
    OMA.S_oeis_a197988.Two2.faceLabel d
```

- `OMA.S_oeis_a197988.Two2.face_paths` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.face_paths (d : Fin 54) :
  ((OMA.S_oeis_a197988.Two2.sampleTurn * OMA.S_oeis_a197988.Two2.sampleFlip) ^ OMA.S_oeis_a197988.Two2.faceSteps d) d =
    OMA.S_oeis_a197988.Two2.faceRepresentative (OMA.S_oeis_a197988.Two2.faceLabel d)
```

- `OMA.S_oeis_a197988.Two2.face_label_membership` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.face_label_membership (d e : Fin 54) :
  OMA.S_oeis_a197988.Two2.faceLabel d = OMA.S_oeis_a197988.Two2.faceLabel e ↔
    e ∈ OMA.S_oeis_a197988.Two2.faceOrbitTable d
```

- `OMA.S_oeis_a197988.Two2.face_orbit_table` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.face_orbit_table (d : Fin 54) :
  OMA.S_oeis_a197988.orbit (OMA.S_oeis_a197988.Two2.sampleTurn * OMA.S_oeis_a197988.Two2.sampleFlip) d =
    OMA.S_oeis_a197988.Two2.faceOrbitTable d
```

- `OMA.S_oeis_a197988.Two2.face_sameCycle` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.face_sameCycle (d e : Fin 54) :
  (OMA.S_oeis_a197988.Two2.sampleTurn * OMA.S_oeis_a197988.Two2.sampleFlip).SameCycle d e ↔
    e ∈ OMA.S_oeis_a197988.Two2.faceOrbitTable d
```

- `OMA.S_oeis_a197988.Two2.face_orbits` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.face_orbits :
  OMA.S_oeis_a197988.orbits (OMA.S_oeis_a197988.Two2.sampleTurn * OMA.S_oeis_a197988.Two2.sampleFlip) =
    {{0, 2, 4, 7, 9, 12, 14, 16, 19, 21, 24, 26, 28, 31, 33}, {1, 3, 6, 34, 36, 39}, {5, 8, 11, 37, 44},
      {10, 13, 15, 18, 42, 47}, {17, 20, 23, 45, 50}, {22, 25, 27, 30, 48, 53}, {29, 32, 35, 41, 51},
      {38, 40, 43, 46, 49, 52}}
```

- `OMA.S_oeis_a197988.Two2.sample_outside` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_outside :
  OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.Two2.sample = OMA.S_oeis_a197988.Two2.faceOrbitTable 0
```

- `OMA.S_oeis_a197988.Two2.sample_flip` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_flip (d : Fin OMA.S_oeis_a197988.Two2.sample.size) :
  OMA.S_oeis_a197988.Two2.sample.flip (OMA.S_oeis_a197988.Two2.sample.flip d) = d ∧
    OMA.S_oeis_a197988.Two2.sample.flip d ≠ d
```

- `OMA.S_oeis_a197988.Two2.sample_no_loop` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_no_loop (d : Fin 54) :
  ¬OMA.S_oeis_a197988.Two2.sampleTurn.SameCycle d (OMA.S_oeis_a197988.Two2.sample.flip d)
```

- `OMA.S_oeis_a197988.Two2.sample_no_multiple` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_no_multiple (d e : Fin 54) :
  OMA.S_oeis_a197988.Two2.sampleTurn.SameCycle d e →
    OMA.S_oeis_a197988.Two2.sampleTurn.SameCycle (OMA.S_oeis_a197988.Two2.sample.flip d)
        (OMA.S_oeis_a197988.Two2.sample.flip e) →
      d = e
```

- `OMA.S_oeis_a197988.Two2.sample_vertices` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_vertices : 3 ≤ (OMA.S_oeis_a197988.orbits OMA.S_oeis_a197988.Two2.sampleTurn).card
```

- `OMA.S_oeis_a197988.Two2.sample_euler` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_euler :
  (OMA.S_oeis_a197988.orbits OMA.S_oeis_a197988.Two2.sampleTurn).card +
      (OMA.S_oeis_a197988.orbits (OMA.S_oeis_a197988.Two2.sampleTurn * OMA.S_oeis_a197988.Two2.sampleFlip)).card =
    OMA.S_oeis_a197988.Two2.sample.size / 2 + 2
```

- `OMA.S_oeis_a197988.Two2.sample_faces_simple` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_faces_simple (d e : Fin 54) :
  (OMA.S_oeis_a197988.Two2.sampleTurn * OMA.S_oeis_a197988.Two2.sampleFlip).SameCycle d e →
    OMA.S_oeis_a197988.Two2.sampleTurn.SameCycle d e → d = e
```

- `OMA.S_oeis_a197988.Two2.sample_degrees` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_degrees (d : Fin OMA.S_oeis_a197988.Two2.sample.size) :
  OMA.S_oeis_a197988.degree OMA.S_oeis_a197988.Two2.sample d = 3 ∨
    OMA.S_oeis_a197988.degree OMA.S_oeis_a197988.Two2.sample d = 2 ∧
      ∃ e ∈ OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.Two2.sample, OMA.S_oeis_a197988.Two2.sampleTurn.SameCycle d e
```

- `OMA.S_oeis_a197988.Two2.sample_inside` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_inside :
  OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.Two2.sample =
    {{1, 34, 39, 36, 6, 3}, {5, 37, 44, 11, 8}, {10, 42, 47, 18, 15, 13}, {17, 45, 50, 23, 20},
      {22, 48, 53, 30, 27, 25}, {29, 51, 41, 35, 32}, {38, 40, 52, 49, 46, 43}}
```

- `OMA.S_oeis_a197988.Two2.sample_face_sizes` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_face_sizes (F : Finset (Fin OMA.S_oeis_a197988.Two2.sample.size)) :
  F ∈ OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.Two2.sample → F.card = 5 ∨ F.card = 6
```

- `OMA.S_oeis_a197988.Two2.sample_pentagons` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_pentagons :
  {F ∈ OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.Two2.sample | F.card = 5}.card = 3
```

- `OMA.S_oeis_a197988.Two2.sample_rim` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_rim :
  ∃ d ∈ OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.Two2.sample,
    ∃ F ∈ OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.Two2.sample,
      F.card = 5 ∧ OMA.S_oeis_a197988.Two2.sample.flip d ∈ F
```

- `OMA.S_oeis_a197988.Two2.sample_word` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_word :
  ∃ d ∈ OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.Two2.sample,
    OMA.S_oeis_a197988.boundaryWord OMA.S_oeis_a197988.Two2.sample d = OMA.S_oeis_a197988.boundary 2 ∨
      OMA.S_oeis_a197988.boundaryWord OMA.S_oeis_a197988.Two2.sample d = (OMA.S_oeis_a197988.boundary 2).reverse
```

- `OMA.S_oeis_a197988.Two2.sample_rank_zero` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_rank_zero (v d : Fin 54) :
  ¬OMA.S_oeis_a197988.Two2.sampleTurn.SameCycle v d →
    OMA.S_oeis_a197988.Two2.sampleRanks v d = 0 → d = OMA.S_oeis_a197988.Two2.sampleRoots v
```

- `OMA.S_oeis_a197988.Two2.sample_rank_step` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_rank_step (v d : Fin 54) :
  ¬OMA.S_oeis_a197988.Two2.sampleTurn.SameCycle v d →
    OMA.S_oeis_a197988.Two2.sampleRanks v d ≠ 0 →
      ¬OMA.S_oeis_a197988.Two2.sampleTurn.SameCycle v (OMA.S_oeis_a197988.Two2.sampleParents v d) ∧
        OMA.S_oeis_a197988.Two2.sampleRanks v (OMA.S_oeis_a197988.Two2.sampleParents v d) <
            OMA.S_oeis_a197988.Two2.sampleRanks v d ∧
          OMA.S_oeis_a197988.avoiding OMA.S_oeis_a197988.Two2.sample v d (OMA.S_oeis_a197988.Two2.sampleParents v d) ∧
            OMA.S_oeis_a197988.avoiding OMA.S_oeis_a197988.Two2.sample v (OMA.S_oeis_a197988.Two2.sampleParents v d) d
```

- `OMA.S_oeis_a197988.Two2.sample_two_connected` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_two_connected (v d e : Fin 54) :
  ¬OMA.S_oeis_a197988.Two2.sampleTurn.SameCycle v d →
    ¬OMA.S_oeis_a197988.Two2.sampleTurn.SameCycle v e →
      Relation.ReflTransGen (OMA.S_oeis_a197988.avoiding OMA.S_oeis_a197988.Two2.sample v) d e
```

- `OMA.S_oeis_a197988.Two2.sample_spare_vertex` · line 143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_spare_vertex (d e : Fin 54) :
  ∃ v, ¬OMA.S_oeis_a197988.Two2.sampleTurn.SameCycle v d ∧ ¬OMA.S_oeis_a197988.Two2.sampleTurn.SameCycle v e
```

- `OMA.S_oeis_a197988.Two2.sample_connected` · line 147 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_connected (d e : Fin OMA.S_oeis_a197988.Two2.sample.size) :
  Relation.ReflTransGen (OMA.S_oeis_a197988.adjacent OMA.S_oeis_a197988.Two2.sample) d e
```

### [`TwoProbe.lean`](lean/unverified/TwoProbe.lean)

**unverified (not standalone, imports `OrbitCertificate.lean`, `Reach.lean`, `WalkInvariant.lean`) — fails.**

First error

> unsolved goals
> d : Fin sample.size
> ⊢ sample.flip d ∉ turnOrbitTable d

- `turn_label_invariant` · line 31 · unverified · axioms unavailable

```lean
lemma turn_label_invariant : ∀ d, turnLabel (sample.turn d)=turnLabel d
```

- `turn_paths` · line 33 · unverified · axioms unavailable

```lean
lemma turn_paths : ∀ d, (sample.turn^turnSteps d) d=turnRepresentative (turnLabel d)
```

- `turn_label_membership` · line 37 · unverified · axioms unavailable

```lean
lemma turn_label_membership : ∀ d e, turnLabel d=turnLabel e ↔ e∈turnOrbitTable d
```

- `turn_orbit_table` · line 39 · unverified · axioms unavailable

```lean
lemma turn_orbit_table (d : Fin 54) : orbit sample.turn d=turnOrbitTable d
```

- `turn_sameCycle` · line 43 · unverified · axioms unavailable

```lean
lemma turn_sameCycle (d e : Fin 54) : sample.turn.SameCycle d e ↔ e∈turnOrbitTable d
```

### [`WalkInvariant.lean`](lean/WalkInvariant.lean)

**verified (not standalone, imports `Basic.lean`).**

- `OMA.S_oeis_a197988.equiv_commutes_inverse` · line 12 · verified · axioms `Quot.sound`

```lean
OMA.S_oeis_a197988.equiv_commutes_inverse.{u_1, u_2} {α : Type u_1} {β : Type u_2} (h : α ≃ β) (r : Equiv.Perm α)
  (s : Equiv.Perm β) (hc : ∀ (d : α), h (r d) = s (h d)) (d : α) : h ((Equiv.symm r) d) = (Equiv.symm s) (h d)
```

- `OMA.S_oeis_a197988.walks_transport` · line 19 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.walks_transport (M N : OMA.S_oeis_a197988.MapData) (h : Fin M.size ≃ Fin N.size)
  (hf : ∀ (d : Fin M.size), h (M.flip d) = N.flip (h d))
  (ht :
    (∀ (d : Fin M.size), h (M.turn d) = N.turn (h d)) ∨ ∀ (d : Fin M.size), h (M.turn d) = (Equiv.symm N.turn) (h d))
  (n : ℕ) (d e : Fin M.size) : OMA.S_oeis_a197988.walks M n d e = OMA.S_oeis_a197988.walks N n (h d) (h e)
```

- `OMA.S_oeis_a197988.isomorphic_walkTrace` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.isomorphic_walkTrace (n : ℕ) {M N : OMA.S_oeis_a197988.MapData}
  (hMN : OMA.S_oeis_a197988.Isomorphic M N) : OMA.S_oeis_a197988.walkTrace n M = OMA.S_oeis_a197988.walkTrace n N
```

- `OMA.S_oeis_a197988.classTrace_mk` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.classTrace_mk (word : List ℕ) (n : ℕ) (M : OMA.S_oeis_a197988.MapData)
  (h : OMA.S_oeis_a197988.IsPatch word M) :
  OMA.S_oeis_a197988.classTrace word n (Quot.mk (fun P Q => OMA.S_oeis_a197988.Isomorphic ↑P ↑Q) ⟨M, h⟩) =
    OMA.S_oeis_a197988.walkTrace n M
```

### [`WeightedReduction.lean`](lean/WeightedReduction.lean)

**verified (not standalone, imports `Arithmetic.lean`, `AutomorphismCounts.lean`).**

- `OMA.S_oeis_a197988.class_weight_balance` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.class_weight_balance {n : ℕ} (hn : 0 < n)
  (c : OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n)) :
  OMA.S_oeis_a197988.markedWeight n c + 3 * OMA.S_oeis_a197988.reflectionWeight n c +
      2 * OMA.S_oeis_a197988.rotationWeight n c =
    6
```

- `OMA.S_oeis_a197988.weighted_class_count` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.weighted_class_count {n : ℕ} (hn : 0 < n)
  [Finite (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n))] :
  6 * Nat.card (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n)) =
    OMA.S_oeis_a197988.weightedMarkedTotal n + 3 * OMA.S_oeis_a197988.weightedReflectionTotal n +
      2 * OMA.S_oeis_a197988.weightedRotationTotal n
```

- `OMA.S_oeis_a197988.main_of_symmetry_sums` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.main_of_symmetry_sums
  (hfinite : ∀ (n : ℕ), 0 < n → Finite (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n)))
  (hm : ∀ (n : ℕ) (hn : 0 < n), OMA.S_oeis_a197988.weightedMarkedTotal n = OMA.S_oeis_a197988.markedCount n)
  (hr : ∀ (n : ℕ) (hn : 0 < n), OMA.S_oeis_a197988.weightedReflectionTotal n = OMA.S_oeis_a197988.reflectionCount n)
  (hz : ∀ (n : ℕ) (hn : 0 < n), OMA.S_oeis_a197988.weightedRotationTotal n = n) :
  (∀ (n : ℕ), 0 < n → Finite (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n))) ∧
    OMA.S_oeis_a197988.series *
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      (PowerSeries.X ^ 7 + PowerSeries.X ^ 5 + PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 3 + 2 * PowerSeries.X + 1) *
        PowerSeries.X
```

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.S_oeis_a197988.length_side` · line 95 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.length_side (n : ℕ) : (OMA.S_oeis_a197988.side n).length = 2 * n + 1
```

- `OMA.S_oeis_a197988.length_boundary` · line 99 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.length_boundary (n : ℕ) : (OMA.S_oeis_a197988.boundary n).length = 6 * n + 3
```

- `OMA.S_oeis_a197988.length_boundaryWord` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.length_boundaryWord (M : OMA.S_oeis_a197988.MapData) (d : Fin M.size) :
  (OMA.S_oeis_a197988.boundaryWord M d).length = (OMA.S_oeis_a197988.outside M).card
```

- `OMA.S_oeis_a197988.outside_card` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.outside_card {n : ℕ} {M : OMA.S_oeis_a197988.MapData}
  (h : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) : (OMA.S_oeis_a197988.outside M).card = 6 * n + 3
```

- `OMA.S_oeis_a197988.mem_orbit` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.mem_orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (d e : Fin k) :
  e ∈ OMA.S_oeis_a197988.orbit r d ↔ r.SameCycle d e
```

- `OMA.S_oeis_a197988.mem_own_orbit` · line 117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.mem_own_orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) : d ∈ OMA.S_oeis_a197988.orbit r d
```

- `OMA.S_oeis_a197988.orbit_mem_orbits` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.orbit_mem_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
  OMA.S_oeis_a197988.orbit r d ∈ OMA.S_oeis_a197988.orbits r
```

- `OMA.S_oeis_a197988.orbit_eq_of_mem` · line 125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.orbit_eq_of_mem {k : ℕ} (r : Equiv.Perm (Fin k)) (d e : Fin k)
  (h : e ∈ OMA.S_oeis_a197988.orbit r d) : OMA.S_oeis_a197988.orbit r e = OMA.S_oeis_a197988.orbit r d
```

- `OMA.S_oeis_a197988.orbits_disjoint` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.orbits_disjoint {k : ℕ} (r : Equiv.Perm (Fin k)) {A B : Finset (Fin k)}
  (ha : A ∈ OMA.S_oeis_a197988.orbits r) (hb : B ∈ OMA.S_oeis_a197988.orbits r) (hne : A ≠ B) : Disjoint A B
```

- `OMA.S_oeis_a197988.union_orbits` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.union_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) :
  (OMA.S_oeis_a197988.orbits r).biUnion id = Finset.univ
```

- `OMA.S_oeis_a197988.sum_card_orbits` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sum_card_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) : ∑ F ∈ OMA.S_oeis_a197988.orbits r, F.card = k
```

- `OMA.S_oeis_a197988.face_counting` · line 153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.face_counting (M : OMA.S_oeis_a197988.MapData) :
  (OMA.S_oeis_a197988.outside M).card + ∑ F ∈ OMA.S_oeis_a197988.inside M, F.card = M.size
```

- `OMA.S_oeis_a197988.interior_counting` · line 159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.interior_counting {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (h : OMA.S_oeis_a197988.IsPatch word M) :
  ∑ F ∈ OMA.S_oeis_a197988.inside M, F.card = 15 + 6 * {F ∈ OMA.S_oeis_a197988.inside M | F.card = 6}.card
```

- `OMA.S_oeis_a197988.size_eq` · line 172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.size_eq {n : ℕ} {M : OMA.S_oeis_a197988.MapData}
  (h : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) :
  M.size = 6 * {F ∈ OMA.S_oeis_a197988.inside M | F.card = 6}.card + 6 * n + 18
```

- `OMA.S_oeis_a197988.size_lower_bound` · line 178 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.size_lower_bound {n : ℕ} {M : OMA.S_oeis_a197988.MapData}
  (h : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) : 6 * n + 18 ≤ M.size
```

- `OMA.S_oeis_a197988.finite_patches_of_bound` · line 183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.finite_patches_of_bound (word : List ℕ) (B : ℕ)
  (hB : ∀ (M : OMA.S_oeis_a197988.MapData), OMA.S_oeis_a197988.IsPatch word M → M.size ≤ B) :
  Finite { M // OMA.S_oeis_a197988.IsPatch word M }
```

- `OMA.S_oeis_a197988.finite_classes_of_bound` · line 200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.finite_classes_of_bound (word : List ℕ) (B : ℕ)
  (hB : ∀ (M : OMA.S_oeis_a197988.MapData), OMA.S_oeis_a197988.IsPatch word M → M.size ≤ B) :
  Finite (OMA.S_oeis_a197988.Classes word)
```

- `OMA.S_oeis_a197988.number_faces` · line 206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.number_faces {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (h : OMA.S_oeis_a197988.IsPatch word M) :
  (OMA.S_oeis_a197988.orbits (OMA.S_oeis_a197988.face M)).card = {F ∈ OMA.S_oeis_a197988.inside M | F.card = 6}.card + 4
```

- `OMA.S_oeis_a197988.number_vertices` · line 225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.number_vertices {n : ℕ} {M : OMA.S_oeis_a197988.MapData}
  (h : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) :
  (OMA.S_oeis_a197988.orbits M.turn).card = 2 * {F ∈ OMA.S_oeis_a197988.inside M | F.card = 6}.card + 3 * n + 7
```

- `OMA.S_oeis_a197988.finite_classes_of_hexagon_bound` · line 233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.finite_classes_of_hexagon_bound (n H : ℕ)
  (hh :
    ∀ (M : OMA.S_oeis_a197988.MapData),
      OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M →
        {F ∈ OMA.S_oeis_a197988.inside M | F.card = 6}.card ≤ H) :
  Finite (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n))
```

- `OMA.S_oeis_a197988.isomorphic_size` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.isomorphic_size {M N : OMA.S_oeis_a197988.MapData} (h : OMA.S_oeis_a197988.Isomorphic M N) :
  M.size = N.size
```

- `OMA.S_oeis_a197988.classSize_mk` · line 250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.classSize_mk (word : List ℕ) (M : OMA.S_oeis_a197988.MapData)
  (h : OMA.S_oeis_a197988.IsPatch word M) :
  OMA.S_oeis_a197988.classSize word (Quot.mk (fun P Q => OMA.S_oeis_a197988.Isomorphic ↑P ↑Q) ⟨M, h⟩) = M.size
```

- `OMA.S_oeis_a197988.bounded_of_finite_classes` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.bounded_of_finite_classes (word : List ℕ) [Finite (OMA.S_oeis_a197988.Classes word)] :
  ∃ B, ∀ (M : OMA.S_oeis_a197988.MapData), OMA.S_oeis_a197988.IsPatch word M → M.size ≤ B
```

- `OMA.S_oeis_a197988.finite_classes_iff_bounded` · line 261 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.finite_classes_iff_bounded (word : List ℕ) :
  Finite (OMA.S_oeis_a197988.Classes word) ↔
    ∃ B, ∀ (M : OMA.S_oeis_a197988.MapData), OMA.S_oeis_a197988.IsPatch word M → M.size ≤ B
```

- `OMA.S_oeis_a197988.finite_classes_iff_hexagon_bound` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.finite_classes_iff_hexagon_bound (n : ℕ) :
  Finite (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n)) ↔
    ∃ H,
      ∀ (M : OMA.S_oeis_a197988.MapData),
        OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M →
          {F ∈ OMA.S_oeis_a197988.inside M | F.card = 6}.card ≤ H
```

- `reach_of_rank` · line 290 · verified · axioms `Quot.sound`, `propext`

```lean
reach_of_rank.{u_1} {α : Type u_1} (r : α → α → Prop) (P : α → Prop) (root : α) (rank : α → ℕ) (parent : α → α)
  (hz : ∀ (x : α), P x → rank x = 0 → x = root)
  (hs : ∀ (x : α), P x → rank x ≠ 0 → P (parent x) ∧ rank (parent x) < rank x ∧ r x (parent x) ∧ r (parent x) x)
  (x : α) : P x → Relation.ReflTransGen r x root ∧ Relation.ReflTransGen r root x
```

- `OMA.S_oeis_a197988.sample_flip` · line 333 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_flip (d : Fin OMA.S_oeis_a197988.sample.size) :
  OMA.S_oeis_a197988.sample.flip (OMA.S_oeis_a197988.sample.flip d) = d ∧ OMA.S_oeis_a197988.sample.flip d ≠ d
```

- `OMA.S_oeis_a197988.sample_no_loop` · line 334 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_no_loop (d : Fin OMA.S_oeis_a197988.sample.size) :
  ¬OMA.S_oeis_a197988.sample.turn.SameCycle d (OMA.S_oeis_a197988.sample.flip d)
```

- `OMA.S_oeis_a197988.sample_no_multiple` · line 335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_no_multiple (d e : Fin OMA.S_oeis_a197988.sample.size) :
  OMA.S_oeis_a197988.sample.turn.SameCycle d e →
    OMA.S_oeis_a197988.sample.turn.SameCycle (OMA.S_oeis_a197988.sample.flip d) (OMA.S_oeis_a197988.sample.flip e) →
      d = e
```

- `OMA.S_oeis_a197988.sample_vertices` · line 337 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_vertices : (OMA.S_oeis_a197988.orbits OMA.S_oeis_a197988.sample.turn).card = 10
```

- `OMA.S_oeis_a197988.sample_euler` · line 338 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_euler :
  (OMA.S_oeis_a197988.orbits OMA.S_oeis_a197988.sample.turn).card +
      (OMA.S_oeis_a197988.orbits (OMA.S_oeis_a197988.face OMA.S_oeis_a197988.sample)).card =
    OMA.S_oeis_a197988.sample.size / 2 + 2
```

- `OMA.S_oeis_a197988.sample_faces_simple` · line 339 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_faces_simple (d e : Fin OMA.S_oeis_a197988.sample.size) :
  (OMA.S_oeis_a197988.face OMA.S_oeis_a197988.sample).SameCycle d e →
    OMA.S_oeis_a197988.sample.turn.SameCycle d e → d = e
```

- `OMA.S_oeis_a197988.sample_degrees` · line 340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_degrees (d : Fin OMA.S_oeis_a197988.sample.size) :
  OMA.S_oeis_a197988.degree OMA.S_oeis_a197988.sample d = 3 ∨
    OMA.S_oeis_a197988.degree OMA.S_oeis_a197988.sample d = 2 ∧
      ∃ e ∈ OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.sample, OMA.S_oeis_a197988.sample.turn.SameCycle d e
```

- `OMA.S_oeis_a197988.sample_inside` · line 342 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_inside :
  OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.sample = {{1, 19, 21, 6, 3}, {5, 22, 13, 10, 8}, {12, 23, 20, 17, 15}}
```

- `OMA.S_oeis_a197988.sample_face_sizes` · line 344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_face_sizes (F : Finset (Fin OMA.S_oeis_a197988.sample.size)) :
  F ∈ OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.sample → F.card = 5 ∨ F.card = 6
```

- `OMA.S_oeis_a197988.sample_pentagons` · line 349 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_pentagons : {F ∈ OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.sample | F.card = 5}.card = 3
```

- `OMA.S_oeis_a197988.sample_rim` · line 350 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_rim :
  ∃ d ∈ OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.sample,
    ∃ F ∈ OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.sample, F.card = 5 ∧ OMA.S_oeis_a197988.sample.flip d ∈ F
```

- `OMA.S_oeis_a197988.sample_word` · line 352 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_word :
  ∃ d ∈ OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.sample,
    OMA.S_oeis_a197988.boundaryWord OMA.S_oeis_a197988.sample d = OMA.S_oeis_a197988.boundary 1 ∨
      OMA.S_oeis_a197988.boundaryWord OMA.S_oeis_a197988.sample d = (OMA.S_oeis_a197988.boundary 1).reverse
```

- `OMA.S_oeis_a197988.sample_rank_zero` · line 361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_rank_zero (v d : Fin OMA.S_oeis_a197988.sample.size) :
  ¬OMA.S_oeis_a197988.sample.turn.SameCycle v d →
    OMA.S_oeis_a197988.sampleRanks v d = 0 → d = OMA.S_oeis_a197988.sampleRoots v
```

- `OMA.S_oeis_a197988.sample_rank_step` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_rank_step (v d : Fin OMA.S_oeis_a197988.sample.size) :
  ¬OMA.S_oeis_a197988.sample.turn.SameCycle v d →
    OMA.S_oeis_a197988.sampleRanks v d ≠ 0 →
      ¬OMA.S_oeis_a197988.sample.turn.SameCycle v (OMA.S_oeis_a197988.sampleParents v d) ∧
        OMA.S_oeis_a197988.sampleRanks v (OMA.S_oeis_a197988.sampleParents v d) < OMA.S_oeis_a197988.sampleRanks v d ∧
          OMA.S_oeis_a197988.avoiding OMA.S_oeis_a197988.sample v d (OMA.S_oeis_a197988.sampleParents v d) ∧
            OMA.S_oeis_a197988.avoiding OMA.S_oeis_a197988.sample v (OMA.S_oeis_a197988.sampleParents v d) d
```

- `OMA.S_oeis_a197988.sample_two_connected` · line 373 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_two_connected (v d e : Fin OMA.S_oeis_a197988.sample.size) :
  ¬OMA.S_oeis_a197988.sample.turn.SameCycle v d →
    ¬OMA.S_oeis_a197988.sample.turn.SameCycle v e →
      Relation.ReflTransGen (OMA.S_oeis_a197988.avoiding OMA.S_oeis_a197988.sample v) d e
```

- `OMA.S_oeis_a197988.sample_spare_vertex` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_spare_vertex (d e : Fin OMA.S_oeis_a197988.sample.size) :
  ∃ v, ¬OMA.S_oeis_a197988.sample.turn.SameCycle v d ∧ ¬OMA.S_oeis_a197988.sample.turn.SameCycle v e
```

- `OMA.S_oeis_a197988.sample_connected` · line 384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_connected (d e : Fin OMA.S_oeis_a197988.sample.size) :
  Relation.ReflTransGen (OMA.S_oeis_a197988.adjacent OMA.S_oeis_a197988.sample) d e
```

- `OMA.S_oeis_a197988.sample_isPatch` · line 392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sample_isPatch : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 1) OMA.S_oeis_a197988.sample
```

- `OMA.S_oeis_a197988.classes_one_nonempty` · line 398 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.classes_one_nonempty : Nonempty (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary 1))
```

- `OMA.S_oeis_a197988.BoundaryAudit.mem_orbit` · line 410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.BoundaryAudit.mem_orbit {k : ℕ} {r : Equiv.Perm (Fin k)} {d e : Fin k} :
  e ∈ OMA.S_oeis_a197988.orbit r d ↔ r.SameCycle d e
```

- `OMA.S_oeis_a197988.BoundaryAudit.orbit_eq_iff` · line 415 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.BoundaryAudit.orbit_eq_iff {k : ℕ} {r : Equiv.Perm (Fin k)} {d e : Fin k} :
  OMA.S_oeis_a197988.orbit r d = OMA.S_oeis_a197988.orbit r e ↔ r.SameCycle d e
```

- `OMA.S_oeis_a197988.BoundaryAudit.orbit_mem_orbits` · line 427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.BoundaryAudit.orbit_mem_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
  OMA.S_oeis_a197988.orbit r d ∈ OMA.S_oeis_a197988.orbits r
```

- `OMA.S_oeis_a197988.BoundaryAudit.sum_card_orbits` · line 431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.BoundaryAudit.sum_card_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) :
  ∑ S ∈ OMA.S_oeis_a197988.orbits r, S.card = k
```

- `OMA.S_oeis_a197988.BoundaryAudit.isCycleOn_orbit` · line 451 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.BoundaryAudit.isCycleOn_orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
  r.IsCycleOn ↑(OMA.S_oeis_a197988.orbit r d)
```

- `OMA.S_oeis_a197988.BoundaryAudit.count_boundaryWord` · line 458 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.BoundaryAudit.count_boundaryWord (M : OMA.S_oeis_a197988.MapData) (d : Fin M.size)
  (hd : d ∈ OMA.S_oeis_a197988.outside M) :
  List.count 2 (OMA.S_oeis_a197988.boundaryWord M d) =
    {e ∈ OMA.S_oeis_a197988.outside M | OMA.S_oeis_a197988.degree M e = 2}.card
```

- `OMA.S_oeis_a197988.BoundaryAudit.count_degreeTwo` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.BoundaryAudit.count_degreeTwo (M : OMA.S_oeis_a197988.MapData)
  (hsimple : ∀ (d e : Fin M.size), (OMA.S_oeis_a197988.face M).SameCycle d e → M.turn.SameCycle d e → d = e)
  (hboundary :
    ∀ (d : Fin M.size), OMA.S_oeis_a197988.degree M d = 2 → ∃ e ∈ OMA.S_oeis_a197988.outside M, M.turn.SameCycle d e) :
  {d ∈ OMA.S_oeis_a197988.outside M | OMA.S_oeis_a197988.degree M d = 2}.card =
    {V ∈ OMA.S_oeis_a197988.orbits M.turn | V.card = 2}.card
```

- `OMA.S_oeis_a197988.BoundaryAudit.sum_card_add_filter` · line 508 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.BoundaryAudit.sum_card_add_filter {k : ℕ} (S : Finset (Finset (Fin k))) (a : ℕ)
  (h : ∀ F ∈ S, F.card = a ∨ F.card = a + 1) : ∑ F ∈ S, F.card + {F ∈ S | F.card = a}.card = (a + 1) * S.card
```

- `OMA.S_oeis_a197988.BoundaryAudit.patch_boundary_count` · line 522 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.BoundaryAudit.patch_boundary_count (word : List ℕ) (M : OMA.S_oeis_a197988.MapData)
  (h : OMA.S_oeis_a197988.IsPatch word M) : 2 * List.count 2 word = word.length + 3
```

- `OMA.S_oeis_a197988.degree_two_cycle` · line 574 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.degree_two_cycle {M : OMA.S_oeis_a197988.MapData} {d e : Fin M.size}
  (hd : OMA.S_oeis_a197988.degree M d = 2) (he : M.turn.SameCycle d e) : e = d ∨ e = M.turn d
```

- `OMA.S_oeis_a197988.degree_two_turn_twice` · line 585 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.degree_two_turn_twice {M : OMA.S_oeis_a197988.MapData} {d : Fin M.size}
  (hd : OMA.S_oeis_a197988.degree M d = 2) : M.turn (M.turn d) = d
```

- `OMA.S_oeis_a197988.degree_two_inverse` · line 591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.degree_two_inverse {M : OMA.S_oeis_a197988.MapData} {d : Fin M.size}
  (hd : OMA.S_oeis_a197988.degree M d = 2) : (Equiv.symm M.turn) d = M.turn d
```

- `OMA.S_oeis_a197988.outside_apply` · line 596 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.outside_apply {M : OMA.S_oeis_a197988.MapData} {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a197988.outside M) : (OMA.S_oeis_a197988.face M) d ∈ OMA.S_oeis_a197988.outside M
```

- `OMA.S_oeis_a197988.outside_symm_apply` · line 600 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.outside_symm_apply {M : OMA.S_oeis_a197988.MapData} {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a197988.outside M) : (Equiv.symm (OMA.S_oeis_a197988.face M)) d ∈ OMA.S_oeis_a197988.outside M
```

- `OMA.S_oeis_a197988.size_le_twice_boundary_of_degree_two` · line 604 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.size_le_twice_boundary_of_degree_two {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hm : OMA.S_oeis_a197988.IsPatch word M)
  (hd : ∀ d ∈ OMA.S_oeis_a197988.outside M, OMA.S_oeis_a197988.degree M d = 2) :
  M.size ≤ 2 * (OMA.S_oeis_a197988.outside M).card
```

- `OMA.S_oeis_a197988.no_zero_patch` · line 649 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.no_zero_patch (M : OMA.S_oeis_a197988.MapData) :
  ¬OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 0) M
```

- `OMA.S_oeis_a197988.classes_zero_isEmpty` · line 669 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.classes_zero_isEmpty : IsEmpty (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary 0))
```

- `OMA.S_oeis_a197988.map_perm_pow` · line 682 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.map_perm_pow.{u_1, u_2} {A : Type u_1} {B : Type u_2} (p : Equiv.Perm A) (q : Equiv.Perm B)
  (f : A → B) (h : ∀ (a : A), f (p a) = q (f a)) (n : ℕ) (a : A) : f ((p ^ n) a) = (q ^ n) (f a)
```

- `OMA.S_oeis_a197988.map_perm_sameCycle` · line 689 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.map_perm_sameCycle.{u_1, u_2} {A : Type u_1} {B : Type u_2} [Finite A] (p : Equiv.Perm A)
  (q : Equiv.Perm B) (f : A → B) (h : ∀ (a : A), f (p a) = q (f a)) {a b : A} (hab : p.SameCycle a b) :
  q.SameCycle (f a) (f b)
```

- `OMA.S_oeis_a197988.map_connected_surjective` · line 697 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.map_connected_surjective {M N : OMA.S_oeis_a197988.MapData}
  (hn : ∀ (d e : Fin N.size), Relation.ReflTransGen (OMA.S_oeis_a197988.adjacent N) d e) (f : Fin M.size → Fin N.size)
  (ht : ∀ (d : Fin M.size), f (M.turn d) = N.turn (f d)) (hf : ∀ (d : Fin M.size), f (M.flip d) = N.flip (f d)) :
  Function.Surjective f
```

- `OMA.S_oeis_a197988.degree_sameCycle` · line 713 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.degree_sameCycle {M : OMA.S_oeis_a197988.MapData} {d e : Fin M.size} (h : M.turn.SameCycle d e) :
  OMA.S_oeis_a197988.degree M d = OMA.S_oeis_a197988.degree M e
```

- `OMA.S_oeis_a197988.degree_three_turn_thrice` · line 717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.degree_three_turn_thrice {M : OMA.S_oeis_a197988.MapData} {d : Fin M.size}
  (hd : OMA.S_oeis_a197988.degree M d = 3) : M.turn (M.turn (M.turn d)) = d
```

- `OMA.S_oeis_a197988.degree_three_cycle` · line 723 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.degree_three_cycle {M : OMA.S_oeis_a197988.MapData} {d e : Fin M.size}
  (hd : OMA.S_oeis_a197988.degree M d = 3) (he : M.turn.SameCycle d e) : e = d ∨ e = M.turn d ∨ e = M.turn (M.turn d)
```

- `OMA.S_oeis_a197988.turn_ne_of_degree_gt_one` · line 735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.turn_ne_of_degree_gt_one {M : OMA.S_oeis_a197988.MapData} {d : Fin M.size}
  (h : 1 < OMA.S_oeis_a197988.degree M d) : M.turn d ≠ d
```

- `OMA.S_oeis_a197988.degree_three_inverse_ne` · line 753 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.degree_three_inverse_ne {M : OMA.S_oeis_a197988.MapData} {d : Fin M.size}
  (hd : OMA.S_oeis_a197988.degree M d = 3) : M.turn d ≠ (Equiv.symm M.turn) d
```

- `OMA.S_oeis_a197988.pentagon_triangle_forces_three` · line 769 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.pentagon_triangle_forces_three {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) (a b c : Fin M.size) (ha : OMA.S_oeis_a197988.degree M a = 3)
  (hc : OMA.S_oeis_a197988.degree M c = 3) (hab : M.turn a = b) (hbc : M.turn b = c ∨ M.turn (M.flip (M.turn b)) = c)
  (hca : M.turn c = a ∨ M.turn (M.flip (M.turn c)) = a) : M.turn b = c ∧ M.turn c = a
```

- `OMA.S_oeis_a197988.face_reverse` · line 793 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.face_reverse {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) (d : Fin M.size) :
  (OMA.S_oeis_a197988.face M) ((Equiv.symm M.turn) d) = M.turn ((Equiv.symm (OMA.S_oeis_a197988.face M)) d)
```

- `OMA.S_oeis_a197988.face_inner` · line 800 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.face_inner {word : List ℕ} {M : OMA.S_oeis_a197988.MapData} (hM : OMA.S_oeis_a197988.IsPatch word M)
  {d : Fin M.size} (hd : OMA.S_oeis_a197988.degree M d = 3) :
  (OMA.S_oeis_a197988.face M) (M.flip (M.turn d)) = (Equiv.symm M.turn) d
```

- `OMA.S_oeis_a197988.face_cycle_inside` · line 806 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.face_cycle_inside {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) {d : Fin M.size} (hd : d ∉ OMA.S_oeis_a197988.outside M) :
  (OMA.S_oeis_a197988.orbit (OMA.S_oeis_a197988.face M) d).card = 5 ∨
    (OMA.S_oeis_a197988.orbit (OMA.S_oeis_a197988.face M) d).card = 6
```

- `OMA.S_oeis_a197988.interior_no_four_cycle` · line 815 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.interior_no_four_cycle {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) {d : Fin M.size} (hd : d ∉ OMA.S_oeis_a197988.outside M) :
  (OMA.S_oeis_a197988.face M ^ 4) d ≠ d
```

- `OMA.S_oeis_a197988.turn_not_outside` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.turn_not_outside {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a197988.outside M) :
  M.turn d ∉ OMA.S_oeis_a197988.outside M
```

- `OMA.S_oeis_a197988.inverse_turn_not_outside` · line 840 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.inverse_turn_not_outside {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a197988.outside M) :
  (Equiv.symm M.turn) d ∉ OMA.S_oeis_a197988.outside M
```

- `OMA.S_oeis_a197988.inward_degree_three` · line 846 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.inward_degree_three {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a197988.outside M)
  (hdeg : OMA.S_oeis_a197988.degree M d = 3) : OMA.S_oeis_a197988.degree M (M.flip (M.turn d)) = 3
```

- `OMA.S_oeis_a197988.FirstFrame.onBoundary` · line 868 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.onBoundary {M : OMA.S_oeis_a197988.MapData} (self : OMA.S_oeis_a197988.FirstFrame M)
  (i : Fin 9) : self.x i ∈ OMA.S_oeis_a197988.outside M
```

- `OMA.S_oeis_a197988.FirstFrame.next` · line 869 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.next {M : OMA.S_oeis_a197988.MapData} (self : OMA.S_oeis_a197988.FirstFrame M)
  (i : Fin 9) : (OMA.S_oeis_a197988.face M) (self.x i) = self.x (i + 1)
```

- `OMA.S_oeis_a197988.FirstFrame.valence` · line 870 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.valence {M : OMA.S_oeis_a197988.MapData} (self : OMA.S_oeis_a197988.FirstFrame M)
  (i : Fin 9) : OMA.S_oeis_a197988.degree M (self.x i) = if ↑i % 3 = 2 then 3 else 2
```

- `OMA.S_oeis_a197988.exists_firstFrame` · line 872 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.exists_firstFrame {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 1) M) : Nonempty (OMA.S_oeis_a197988.FirstFrame M)
```

- `OMA.S_oeis_a197988.FirstFrame.corner_mem` · line 960 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.corner_mem {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  (i : Fin 3) : B.corner i ∈ OMA.S_oeis_a197988.outside M
```

- `OMA.S_oeis_a197988.FirstFrame.corner_degree` · line 961 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.corner_degree {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  (i : Fin 3) : OMA.S_oeis_a197988.degree M (B.corner i) = 3
```

- `OMA.S_oeis_a197988.FirstFrame.inward_degree` · line 966 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.inward_degree {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  {word : List ℕ} (hM : OMA.S_oeis_a197988.IsPatch word M) (i : Fin 3) : OMA.S_oeis_a197988.degree M (B.inward i) = 3
```

- `OMA.S_oeis_a197988.FirstFrame.previous` · line 969 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.previous {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  (i : Fin 9) : (Equiv.symm (OMA.S_oeis_a197988.face M)) (B.x (i + 1)) = B.x i
```

- `OMA.S_oeis_a197988.FirstFrame.reverse_step` · line 973 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.reverse_step {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  {word : List ℕ} (hM : OMA.S_oeis_a197988.IsPatch word M) (i : Fin 9) :
  (OMA.S_oeis_a197988.face M) ((Equiv.symm M.turn) (B.x (i + 1))) = M.turn (B.x i)
```

- `OMA.S_oeis_a197988.FirstFrame.arc` · line 977 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.arc {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M) {word : List ℕ}
  (hM : OMA.S_oeis_a197988.IsPatch word M) (i : Fin 3) :
  (OMA.S_oeis_a197988.face M ^ 4) (B.inward (i + 1)) = M.turn (B.corner i)
```

- `OMA.S_oeis_a197988.FirstFrame.power_eq` · line 1020 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.power_eq {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M) (k : ℕ)
  (hk : k < 9) : (OMA.S_oeis_a197988.face M ^ k) (B.x 0) = B.x ⟨k, hk⟩
```

- `OMA.S_oeis_a197988.FirstFrame.covers` · line 1030 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.covers {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  (hcard : (OMA.S_oeis_a197988.outside M).card = 9) {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a197988.outside M) :
  ∃ i, B.x i = d
```

- `OMA.S_oeis_a197988.FirstFrame.flip_boundary` · line 1038 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.flip_boundary {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  (i : Fin 9) : M.flip (B.x i) = (Equiv.symm M.turn) (B.x (i + 1))
```

- `OMA.S_oeis_a197988.FirstFrame.reverse_samecycle` · line 1042 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.reverse_samecycle {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  {word : List ℕ} (hM : OMA.S_oeis_a197988.IsPatch word M) (j : Fin 9) :
  ∃ i, (OMA.S_oeis_a197988.face M).SameCycle ((Equiv.symm M.turn) (B.x j)) (M.turn (B.corner i))
```

- `OMA.S_oeis_a197988.FirstFrame.rim_supplies_pentagon` · line 1090 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.rim_supplies_pentagon {M : OMA.S_oeis_a197988.MapData}
  (B : OMA.S_oeis_a197988.FirstFrame M) (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 1) M) :
  ∃ i, (OMA.S_oeis_a197988.orbit (OMA.S_oeis_a197988.face M) (M.turn (B.corner i))).card = 5
```

- `OMA.S_oeis_a197988.FirstFrame.arc_alternatives` · line 1104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.arc_alternatives {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  {word : List ℕ} (hM : OMA.S_oeis_a197988.IsPatch word M) (i : Fin 3) :
  M.turn (B.inward i) = B.inward (i + 1) ∨ M.turn (M.flip (M.turn (B.inward i))) = B.inward (i + 1)
```

- `OMA.S_oeis_a197988.FirstFrame.arc_pentagon` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.arc_pentagon {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  {word : List ℕ} (hM : OMA.S_oeis_a197988.IsPatch word M) (i : Fin 3)
  (hp : (OMA.S_oeis_a197988.orbit (OMA.S_oeis_a197988.face M) (M.turn (B.corner i))).card = 5) :
  M.turn (B.inward i) = B.inward (i + 1)
```

- `OMA.S_oeis_a197988.FirstFrame.all_arcs_pentagonal` · line 1136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.all_arcs_pentagonal {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  {word : List ℕ} (hM : OMA.S_oeis_a197988.IsPatch word M) (hp : ∃ i, M.turn (B.inward i) = B.inward (i + 1))
  (i : Fin 3) : M.turn (B.inward i) = B.inward (i + 1)
```

- `OMA.S_oeis_a197988.FirstFrame.inward_turn` · line 1187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.inward_turn {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 1) M) (i : Fin 3) :
  M.turn (B.inward i) = B.inward (i + 1)
```

- `OMA.S_oeis_a197988.FirstFrame.canonicalMap_turn` · line 1193 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.canonicalMap_turn {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 1) M)
  (d : Fin OMA.S_oeis_a197988.CanonicalOne.map.size) :
  B.canonicalMap (OMA.S_oeis_a197988.CanonicalOne.map.turn d) = M.turn (B.canonicalMap d)
```

- `OMA.S_oeis_a197988.FirstFrame.canonicalMap_flip` · line 1246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.canonicalMap_flip {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 1) M)
  (d : Fin OMA.S_oeis_a197988.CanonicalOne.map.size) :
  B.canonicalMap (OMA.S_oeis_a197988.CanonicalOne.map.flip d) = M.flip (B.canonicalMap d)
```

- `OMA.S_oeis_a197988.FirstFrame.canonicalMap_surjective` · line 1320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.canonicalMap_surjective {M : OMA.S_oeis_a197988.MapData}
  (B : OMA.S_oeis_a197988.FirstFrame M) (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 1) M) :
  Function.Surjective B.canonicalMap
```

- `OMA.S_oeis_a197988.FirstFrame.size_eq_twenty_four` · line 1324 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.size_eq_twenty_four {M : OMA.S_oeis_a197988.MapData} (B : OMA.S_oeis_a197988.FirstFrame M)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 1) M) : M.size = 24
```

- `OMA.S_oeis_a197988.FirstFrame.canonicalMap_bijective` · line 1330 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.FirstFrame.canonicalMap_bijective {M : OMA.S_oeis_a197988.MapData}
  (B : OMA.S_oeis_a197988.FirstFrame M) (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 1) M) :
  Function.Bijective B.canonicalMap
```

- `OMA.S_oeis_a197988.size_first_patch` · line 1340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.size_first_patch {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 1) M) : M.size = 24
```

- `OMA.S_oeis_a197988.finite_classes_one` · line 1344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.finite_classes_one : Finite (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary 1))
```

- `OMA.S_oeis_a197988.first_patches_isomorphic` · line 1347 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.first_patches_isomorphic {M N : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 1) M)
  (hN : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 1) N) : OMA.S_oeis_a197988.Isomorphic M N
```

- `OMA.S_oeis_a197988.classes_one_subsingleton` · line 1380 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.classes_one_subsingleton : Subsingleton (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary 1))
```

- `OMA.S_oeis_a197988.card_classes_one` · line 1388 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.card_classes_one : Nat.card (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary 1)) = 1
```

- `OMA.S_oeis_a197988.linearSeries_gf` · line 1407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.linearSeries_gf : OMA.S_oeis_a197988.linearSeries * (1 - PowerSeries.X) ^ 2 = PowerSeries.X
```

- `OMA.S_oeis_a197988.cubicSeries_gf` · line 1421 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.cubicSeries_gf :
  OMA.S_oeis_a197988.cubicSeries * (1 - PowerSeries.X) ^ 4 = PowerSeries.X + 4 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3
```

- `OMA.S_oeis_a197988.epsilonSeries_gf` · line 1439 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.epsilonSeries_gf :
  OMA.S_oeis_a197988.epsilonSeries * (1 - PowerSeries.X ^ 3) = PowerSeries.X - PowerSeries.X ^ 2
```

- `OMA.S_oeis_a197988.evenSeries_gf` · line 1454 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.evenSeries_gf :
  OMA.S_oeis_a197988.evenSeries * (1 - PowerSeries.X ^ 2) ^ 2 = PowerSeries.X ^ 2 + PowerSeries.X ^ 4
```

- `OMA.S_oeis_a197988.multiplesSeries_gf` · line 1464 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.multiplesSeries_gf : OMA.S_oeis_a197988.multiplesSeries * (1 - PowerSeries.X ^ 3) = PowerSeries.X ^ 3
```

- `OMA.S_oeis_a197988.markedSeries_gf` · line 1478 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.markedSeries_gf :
  OMA.S_oeis_a197988.markedSeries * ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
    PowerSeries.X * (PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 2 + 2 * PowerSeries.X + 1)
```

- `OMA.S_oeis_a197988.reflectionSeries_gf` · line 1498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.reflectionSeries_gf :
  OMA.S_oeis_a197988.reflectionSeries *
      ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
    PowerSeries.X *
      (2 * PowerSeries.X ^ 5 + 3 * PowerSeries.X ^ 4 + 4 * PowerSeries.X ^ 3 + 4 * PowerSeries.X ^ 2 +
          4 * PowerSeries.X +
        1)
```

- `OMA.S_oeis_a197988.target_gf_of_explicit_fixed_counts` · line 1507 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.target_gf_of_explicit_fixed_counts (S : PowerSeries ℚ)
  (h :
    6 * S =
      OMA.S_oeis_a197988.markedSeries + 3 * OMA.S_oeis_a197988.reflectionSeries + 2 * OMA.S_oeis_a197988.linearSeries) :
  S * ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
    (PowerSeries.X ^ 7 + PowerSeries.X ^ 5 + PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 3 + 2 * PowerSeries.X + 1) *
      PowerSeries.X
```

- `OMA.S_oeis_a197988.coeff_markedSeries` · line 1527 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.coeff_markedSeries (n : ℕ) :
  (PowerSeries.coeff n) OMA.S_oeis_a197988.markedSeries = ↑(OMA.S_oeis_a197988.markedCount n)
```

- `OMA.S_oeis_a197988.coeff_reflectionSeries` · line 1541 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.coeff_reflectionSeries (n : ℕ) :
  (PowerSeries.coeff n) OMA.S_oeis_a197988.reflectionSeries = ↑(OMA.S_oeis_a197988.reflectionCount n)
```

- `OMA.S_oeis_a197988.coeff_nat_mul` · line 1549 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.coeff_nat_mul (c n : ℕ) (S : PowerSeries ℚ) :
  (PowerSeries.coeff n) (↑c * S) = ↑c * (PowerSeries.coeff n) S
```

- `OMA.S_oeis_a197988.main_of_integer_counts` · line 1553 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.main_of_integer_counts
  (hc :
    ∀ (n : ℕ),
      0 < n →
        6 * Nat.card (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n)) =
          OMA.S_oeis_a197988.markedCount n + 3 * OMA.S_oeis_a197988.reflectionCount n + 2 * n) :
  (∀ (n : ℕ), 0 < n → Finite (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n))) ∧
    OMA.S_oeis_a197988.series *
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      (PowerSeries.X ^ 7 + PowerSeries.X ^ 5 + PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 3 + 2 * PowerSeries.X + 1) *
        PowerSeries.X
```

- `OMA.S_oeis_a197988.explicit_fixed_counts_of_target_gf` · line 1575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.explicit_fixed_counts_of_target_gf (S : PowerSeries ℚ)
  (h :
    S * ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      (PowerSeries.X ^ 7 + PowerSeries.X ^ 5 + PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 3 + 2 * PowerSeries.X + 1) *
        PowerSeries.X) :
  6 * S =
    OMA.S_oeis_a197988.markedSeries + 3 * OMA.S_oeis_a197988.reflectionSeries + 2 * OMA.S_oeis_a197988.linearSeries
```

- `OMA.S_oeis_a197988.integer_counts_of_target_gf` · line 1590 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.integer_counts_of_target_gf
  (h :
    OMA.S_oeis_a197988.series *
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      (PowerSeries.X ^ 7 + PowerSeries.X ^ 5 + PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 3 + 2 * PowerSeries.X + 1) *
        PowerSeries.X)
  (n : ℕ) :
  0 < n →
    6 * Nat.card (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n)) =
      OMA.S_oeis_a197988.markedCount n + 3 * OMA.S_oeis_a197988.reflectionCount n + 2 * n
```

- `OMA.S_oeis_a197988.main_iff_integer_counts` · line 1602 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.main_iff_integer_counts :
  (∀ (n : ℕ), 0 < n → Finite (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n))) ∧
      OMA.S_oeis_a197988.series *
          ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
        (PowerSeries.X ^ 7 + PowerSeries.X ^ 5 + PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 3 + 2 * PowerSeries.X + 1) *
          PowerSeries.X ↔
    ∀ (n : ℕ),
      0 < n →
        6 * Nat.card (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n)) =
          OMA.S_oeis_a197988.markedCount n + 3 * OMA.S_oeis_a197988.reflectionCount n + 2 * n
```

- `OMA.S_oeis_a197988.residue_count_identity` · line 1626 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.residue_count_identity (r k : ℕ) (hr : r < 6) :
  6 * OMA.S_oeis_a197988.residueCount r k =
    OMA.S_oeis_a197988.markedCount (6 * k + r) + 3 * OMA.S_oeis_a197988.reflectionCount (6 * k + r) + 2 * (6 * k + r)
```

- `OMA.S_oeis_a197988.integer_counts_iff_residue_counts` · line 1638 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.integer_counts_iff_residue_counts :
  (∀ (n : ℕ),
      0 < n →
        6 * Nat.card (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n)) =
          OMA.S_oeis_a197988.markedCount n + 3 * OMA.S_oeis_a197988.reflectionCount n + 2 * n) ↔
    ∀ (r k : ℕ),
      r < 6 →
        0 < 6 * k + r →
          Nat.card (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary (6 * k + r))) =
            OMA.S_oeis_a197988.residueCount r k
```

- `OMA.S_oeis_a197988.equiv_commutes_inverse` · line 1670 · verified · axioms `Quot.sound`

```lean
OMA.S_oeis_a197988.equiv_commutes_inverse.{u_1, u_2} {α : Type u_1} {β : Type u_2} (h : α ≃ β) (r : Equiv.Perm α)
  (s : Equiv.Perm β) (hc : ∀ (d : α), h (r d) = s (h d)) (d : α) : h ((Equiv.symm r) d) = (Equiv.symm s) (h d)
```

- `OMA.S_oeis_a197988.walks_transport` · line 1677 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.walks_transport (M N : OMA.S_oeis_a197988.MapData) (h : Fin M.size ≃ Fin N.size)
  (hf : ∀ (d : Fin M.size), h (M.flip d) = N.flip (h d))
  (ht :
    (∀ (d : Fin M.size), h (M.turn d) = N.turn (h d)) ∨ ∀ (d : Fin M.size), h (M.turn d) = (Equiv.symm N.turn) (h d))
  (n : ℕ) (d e : Fin M.size) : OMA.S_oeis_a197988.walks M n d e = OMA.S_oeis_a197988.walks N n (h d) (h e)
```

- `OMA.S_oeis_a197988.isomorphic_walkTrace` · line 1695 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.isomorphic_walkTrace (n : ℕ) {M N : OMA.S_oeis_a197988.MapData}
  (hMN : OMA.S_oeis_a197988.Isomorphic M N) : OMA.S_oeis_a197988.walkTrace n M = OMA.S_oeis_a197988.walkTrace n N
```

- `OMA.S_oeis_a197988.classTrace_mk` · line 1708 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.classTrace_mk (word : List ℕ) (n : ℕ) (M : OMA.S_oeis_a197988.MapData)
  (h : OMA.S_oeis_a197988.IsPatch word M) :
  OMA.S_oeis_a197988.classTrace word n (Quot.mk (fun P Q => OMA.S_oeis_a197988.Isomorphic ↑P ↑Q) ⟨M, h⟩) =
    OMA.S_oeis_a197988.walkTrace n M
```

- `OMA.S_oeis_a197988.sameCycle_iff_label` · line 1719 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sameCycle_iff_label {k : ℕ} (f : Equiv.Perm (Fin k)) (label : Fin k → ℕ) (representative : ℕ → Fin k)
  (steps : Fin k → ℕ) (hl : ∀ (d : Fin k), label (f d) = label d)
  (hp : ∀ (d : Fin k), (f ^ steps d) d = representative (label d)) (d e : Fin k) : f.SameCycle d e ↔ label d = label e
```

- `OMA.S_oeis_a197988.connected_maps_equal` · line 1747 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.connected_maps_equal {M N : OMA.S_oeis_a197988.MapData}
  (hc : ∀ (d e : Fin M.size), Relation.ReflTransGen (OMA.S_oeis_a197988.adjacent M) d e) (f g : Fin M.size → Fin N.size)
  (hft : ∀ (d : Fin M.size), f (M.turn d) = N.turn (f d)) (hgt : ∀ (d : Fin M.size), g (M.turn d) = N.turn (g d))
  (hff : ∀ (d : Fin M.size), f (M.flip d) = N.flip (f d)) (hgf : ∀ (d : Fin M.size), g (M.flip d) = N.flip (g d))
  (d : Fin M.size) (hd : f d = g d) : f = g
```

- `OMA.S_oeis_a197988.DirectIsomorphism.flip_eq` · line 1767 · verified · axioms `Quot.sound`

```lean
OMA.S_oeis_a197988.DirectIsomorphism.flip_eq {M N : OMA.S_oeis_a197988.MapData}
  (self : OMA.S_oeis_a197988.DirectIsomorphism M N) (d : Fin M.size) : self.equiv (M.flip d) = N.flip (self.equiv d)
```

- `OMA.S_oeis_a197988.DirectIsomorphism.turn_eq` · line 1768 · verified · axioms `Quot.sound`

```lean
OMA.S_oeis_a197988.DirectIsomorphism.turn_eq {M N : OMA.S_oeis_a197988.MapData}
  (self : OMA.S_oeis_a197988.DirectIsomorphism M N) (d : Fin M.size) : self.equiv (M.turn d) = N.turn (self.equiv d)
```

- `OMA.S_oeis_a197988.directIsomorphism_ext` · line 1770 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.directIsomorphism_ext {word : List ℕ} {M N : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) (f g : OMA.S_oeis_a197988.DirectIsomorphism M N) (d : Fin M.size)
  (hd : f.equiv d = g.equiv d) : f = g
```

- `OMA.S_oeis_a197988.finite_directIsomorphisms` · line 1780 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.finite_directIsomorphisms {word : List ℕ} {M N : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) : Finite (OMA.S_oeis_a197988.DirectIsomorphism M N)
```

- `OMA.S_oeis_a197988.directIsomorphism_count_le` · line 1786 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.directIsomorphism_count_le {word : List ℕ} {M N : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) : Nat.card (OMA.S_oeis_a197988.DirectIsomorphism M N) ≤ N.size
```

- `OMA.S_oeis_a197988.directIsomorphism_preserves_face` · line 1791 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.directIsomorphism_preserves_face {M N : OMA.S_oeis_a197988.MapData}
  (f : OMA.S_oeis_a197988.DirectIsomorphism M N) (d : Fin M.size) :
  f.equiv ((OMA.S_oeis_a197988.face M) d) = (OMA.S_oeis_a197988.face N) (f.equiv d)
```

- `OMA.S_oeis_a197988.directIsomorphism_preserves_degree` · line 1795 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.directIsomorphism_preserves_degree {M N : OMA.S_oeis_a197988.MapData}
  (f : OMA.S_oeis_a197988.DirectIsomorphism M N) (d : Fin M.size) :
  OMA.S_oeis_a197988.degree M d = OMA.S_oeis_a197988.degree N (f.equiv d)
```

- `OMA.S_oeis_a197988.boundaryWord_next` · line 1830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.boundaryWord_next {M : OMA.S_oeis_a197988.MapData} {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a197988.outside M) :
  OMA.S_oeis_a197988.boundaryWord M ((OMA.S_oeis_a197988.face M) d) = (OMA.S_oeis_a197988.boundaryWord M d).rotate 1
```

- `OMA.S_oeis_a197988.pairTwos_boundaryWord` · line 1843 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.pairTwos_boundaryWord {M : OMA.S_oeis_a197988.MapData} {d : Fin M.size}
  (hd : d ∈ OMA.S_oeis_a197988.outside M) :
  OMA.S_oeis_a197988.pairTwos (OMA.S_oeis_a197988.boundaryWord M d) = (OMA.S_oeis_a197988.breaks M).card
```

- `OMA.S_oeis_a197988.zip_count_path` · line 1882 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.zip_count_path (a b : ℕ) (w : List ℕ) :
  List.count (2, 2) ((a :: w).zip (w ++ [b])) = OMA.S_oeis_a197988.pathTwos a (w ++ [b])
```

- `OMA.S_oeis_a197988.pairTwos_cons` · line 1891 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.pairTwos_cons (a : ℕ) (w : List ℕ) :
  OMA.S_oeis_a197988.pairTwos (a :: w) = OMA.S_oeis_a197988.pathTwos a (w ++ [a])
```

- `OMA.S_oeis_a197988.pathTwos_23` · line 1895 · verified · axioms `propext`

```lean
OMA.S_oeis_a197988.pathTwos_23 (a n : ℕ) (w : List ℕ) :
  OMA.S_oeis_a197988.pathTwos a ((List.replicate n [2, 3]).flatten ++ w) =
    if n = 0 then OMA.S_oeis_a197988.pathTwos a w else (if a = 2 then 1 else 0) + OMA.S_oeis_a197988.pathTwos 3 w
```

- `OMA.S_oeis_a197988.pathTwos_32` · line 1906 · verified · axioms `propext`

```lean
OMA.S_oeis_a197988.pathTwos_32 (a n : ℕ) (w : List ℕ) :
  OMA.S_oeis_a197988.pathTwos a ((List.replicate n [3, 2]).flatten ++ w) =
    if n = 0 then OMA.S_oeis_a197988.pathTwos a w else OMA.S_oeis_a197988.pathTwos 2 w
```

- `OMA.S_oeis_a197988.pairTwos_boundary` · line 1917 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.pairTwos_boundary (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a197988.pairTwos (OMA.S_oeis_a197988.boundary n) = 3
```

- `OMA.S_oeis_a197988.pairTwos_boundary_reverse` · line 1927 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.pairTwos_boundary_reverse (n : ℕ) (hn : 0 < n) :
  OMA.S_oeis_a197988.pairTwos (OMA.S_oeis_a197988.boundary n).reverse = 3
```

- `OMA.S_oeis_a197988.card_breaks` · line 1935 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.card_breaks {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) : (OMA.S_oeis_a197988.breaks M).card = 3
```

- `OMA.S_oeis_a197988.RimDirectIsomorphism.root_cycle` · line 1954 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimDirectIsomorphism.root_cycle {M N : OMA.S_oeis_a197988.MapData}
  (self : OMA.S_oeis_a197988.RimDirectIsomorphism M N) :
  (OMA.S_oeis_a197988.face N).SameCycle (self.equiv M.root) N.root
```

- `OMA.S_oeis_a197988.RimDirectIsomorphism.maps_outside` · line 1960 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimDirectIsomorphism.maps_outside {M N : OMA.S_oeis_a197988.MapData}
  (f : OMA.S_oeis_a197988.RimDirectIsomorphism M N) {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a197988.outside M) :
  f.equiv d ∈ OMA.S_oeis_a197988.outside N
```

- `OMA.S_oeis_a197988.RimDirectIsomorphism.maps_breaks` · line 1965 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimDirectIsomorphism.maps_breaks {M N : OMA.S_oeis_a197988.MapData}
  (f : OMA.S_oeis_a197988.RimDirectIsomorphism M N) {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a197988.breaks M) :
  f.equiv d ∈ OMA.S_oeis_a197988.breaks N
```

- `OMA.S_oeis_a197988.RimDirectIsomorphism.ext` · line 1973 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimDirectIsomorphism.ext {M N : OMA.S_oeis_a197988.MapData}
  (f : OMA.S_oeis_a197988.RimDirectIsomorphism M N) {word : List ℕ} (hM : OMA.S_oeis_a197988.IsPatch word M)
  (g : OMA.S_oeis_a197988.RimDirectIsomorphism M N) (d : Fin M.size) (hd : f.equiv d = g.equiv d) : f = g
```

- `OMA.S_oeis_a197988.RimDirectIsomorphism.mem_outside_iff` · line 1997 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimDirectIsomorphism.mem_outside_iff {M N : OMA.S_oeis_a197988.MapData}
  (f : OMA.S_oeis_a197988.RimDirectIsomorphism M N) (d : Fin M.size) :
  f.equiv d ∈ OMA.S_oeis_a197988.outside N ↔ d ∈ OMA.S_oeis_a197988.outside M
```

- `OMA.S_oeis_a197988.RimDirectIsomorphism.image_orbit` · line 2003 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimDirectIsomorphism.image_orbit {M N : OMA.S_oeis_a197988.MapData}
  (f : OMA.S_oeis_a197988.RimDirectIsomorphism M N) (d : Fin M.size) :
  Finset.image (⇑f.equiv) (OMA.S_oeis_a197988.orbit (OMA.S_oeis_a197988.face M) d) =
    OMA.S_oeis_a197988.orbit (OMA.S_oeis_a197988.face N) (f.equiv d)
```

- `OMA.S_oeis_a197988.RimDirectIsomorphism.maps_inside` · line 2015 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimDirectIsomorphism.maps_inside {M N : OMA.S_oeis_a197988.MapData}
  (f : OMA.S_oeis_a197988.RimDirectIsomorphism M N) {F : Finset (Fin M.size)} (hF : F ∈ OMA.S_oeis_a197988.inside M) :
  Finset.image (⇑f.equiv) F ∈ OMA.S_oeis_a197988.inside N
```

- `OMA.S_oeis_a197988.rim_direct_count_le_three` · line 2028 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.rim_direct_count_le_three {n : ℕ} {M N : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M)
  (hN : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) N) :
  Nat.card (OMA.S_oeis_a197988.RimDirectIsomorphism M N) ≤ 3
```

- `OMA.S_oeis_a197988.fixedPointFree_perm_three` · line 2042 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.fixedPointFree_perm_three (p : Equiv.Perm (Fin 3)) (h : ∀ (a : Fin 3), p a ≠ a) : p ^ 3 = 1
```

- `OMA.S_oeis_a197988.fixedPointFree_perm_card_three` · line 2047 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.fixedPointFree_perm_card_three.{u_1} {A : Type u_1} [Fintype A] (hc : Fintype.card A = 3)
  (p : Equiv.Perm A) (h : ∀ (a : A), p a ≠ a) : p ^ 3 = 1
```

- `OMA.S_oeis_a197988.rim_direct_cube` · line 2063 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.rim_direct_cube {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M)
  (f : OMA.S_oeis_a197988.RimDirectIsomorphism M M) : f.equiv ^ 3 = 1
```

- `OMA.S_oeis_a197988.rim_direct_no_fixed_dart` · line 2099 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.rim_direct_no_fixed_dart {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) (f : OMA.S_oeis_a197988.RimDirectIsomorphism M M) (hf : f.equiv ≠ 1)
  (d : Fin M.size) : f.equiv d ≠ d
```

- `OMA.S_oeis_a197988.rim_direct_moves_pentagon` · line 2107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.rim_direct_moves_pentagon {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) (f : OMA.S_oeis_a197988.RimDirectIsomorphism M M)
  (hf : f.equiv ≠ 1) (F : Finset (Fin M.size)) (hF : F.card = 5) : Finset.image (⇑f.equiv) F ≠ F
```

- `OMA.S_oeis_a197988.fixedPointFree_perm_card_three_orbit` · line 2140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.fixedPointFree_perm_card_three_orbit.{u_1} {A : Type u_1} [Fintype A] (hc : Fintype.card A = 3)
  (p : Equiv.Perm A) (h : ∀ (a : A), p a ≠ a) (a b : A) : ∃ j < 3, (p ^ j) a = b
```

- `OMA.S_oeis_a197988.maps_meetsRim` · line 2161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.maps_meetsRim {M N : OMA.S_oeis_a197988.MapData} (f : OMA.S_oeis_a197988.RimDirectIsomorphism M N)
  {F : Finset (Fin M.size)} (hF : OMA.S_oeis_a197988.meetsRim M F) :
  OMA.S_oeis_a197988.meetsRim N (Finset.image (⇑f.equiv) F)
```

- `OMA.S_oeis_a197988.rotation_pentagons_on_rim` · line 2168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.rotation_pentagons_on_rim {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) (f : OMA.S_oeis_a197988.RimDirectIsomorphism M M)
  (hf : f.equiv ≠ 1) (F : Finset (Fin M.size)) :
  F ∈ OMA.S_oeis_a197988.inside M → F.card = 5 → OMA.S_oeis_a197988.meetsRim M F
```

- `OMA.S_oeis_a197988.commuting_power_at` · line 2204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.commuting_power_at.{u_1} {A : Type u_1} (p q : Equiv.Perm A) (hcomm : ∀ (a : A), q (p a) = p (q a))
  (d : A) (k : ℕ) (hk : q d = (p ^ k) d) (j : ℕ) : (q ^ j) d = (p ^ (j * k)) d
```

- `OMA.S_oeis_a197988.rim_direct_boundary_shift` · line 2215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.rim_direct_boundary_shift {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) (f : OMA.S_oeis_a197988.RimDirectIsomorphism M M)
  {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a197988.outside M) :
  f.equiv d = d ∨
    f.equiv d = (OMA.S_oeis_a197988.face M ^ (2 * n + 1)) d ∨
      f.equiv d = (OMA.S_oeis_a197988.face M ^ (2 * (2 * n + 1))) d
```

- `OMA.S_oeis_a197988.nontrivial_rim_direct_boundary_shift` · line 2245 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.nontrivial_rim_direct_boundary_shift {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) (f : OMA.S_oeis_a197988.RimDirectIsomorphism M M)
  (hf : f.equiv ≠ 1) {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a197988.outside M) :
  f.equiv d = (OMA.S_oeis_a197988.face M ^ (2 * n + 1)) d ∨
    f.equiv d = (OMA.S_oeis_a197988.face M ^ (2 * (2 * n + 1))) d
```

- `OMA.S_oeis_a197988.orbit_card_transport` · line 2259 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.orbit_card_transport {a b : ℕ} (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) (f : Fin a ≃ Fin b)
  (hf : ∀ (d : Fin a), f (p d) = q (f d)) (d : Fin a) :
  (OMA.S_oeis_a197988.orbit p d).card = (OMA.S_oeis_a197988.orbit q (f d)).card
```

- `OMA.S_oeis_a197988.orbit_inverse` · line 2281 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.orbit_inverse {k : ℕ} (p : Equiv.Perm (Fin k)) (d : Fin k) :
  OMA.S_oeis_a197988.orbit (Equiv.symm p) d = OMA.S_oeis_a197988.orbit p d
```

- `OMA.S_oeis_a197988.flip_inverse` · line 2287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.flip_inverse {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) : Equiv.symm M.flip = M.flip
```

- `OMA.S_oeis_a197988.isomorphic_pentagonEdgeCount` · line 2297 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.isomorphic_pentagonEdgeCount {word : List ℕ} {M N : OMA.S_oeis_a197988.MapData}
  (hN : OMA.S_oeis_a197988.IsPatch word N) (h : OMA.S_oeis_a197988.Isomorphic M N) :
  OMA.S_oeis_a197988.pentagonEdgeCount M = OMA.S_oeis_a197988.pentagonEdgeCount N
```

- `OMA.S_oeis_a197988.classPentagonEdgeCount_mk` · line 2335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.classPentagonEdgeCount_mk (word : List ℕ) (M : OMA.S_oeis_a197988.MapData)
  (hM : OMA.S_oeis_a197988.IsPatch word M) :
  OMA.S_oeis_a197988.classPentagonEdgeCount word (Quot.mk (fun P Q => OMA.S_oeis_a197988.Isomorphic ↑P ↑Q) ⟨M, hM⟩) =
    OMA.S_oeis_a197988.pentagonEdgeCount M
```

- `OMA.S_oeis_a197988.Two0.turn_label_invariant` · line 2370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.turn_label_invariant (d : Fin 54) :
  OMA.S_oeis_a197988.Two0.turnLabel (OMA.S_oeis_a197988.Two0.sampleTurn d) = OMA.S_oeis_a197988.Two0.turnLabel d
```

- `OMA.S_oeis_a197988.Two0.turn_paths` · line 2372 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.turn_paths (d : Fin 54) :
  (OMA.S_oeis_a197988.Two0.sampleTurn ^ OMA.S_oeis_a197988.Two0.turnSteps d) d =
    OMA.S_oeis_a197988.Two0.turnRepresentative (OMA.S_oeis_a197988.Two0.turnLabel d)
```

- `OMA.S_oeis_a197988.Two0.turn_label_membership` · line 2376 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.turn_label_membership (d e : Fin 54) :
  OMA.S_oeis_a197988.Two0.turnLabel d = OMA.S_oeis_a197988.Two0.turnLabel e ↔
    e ∈ OMA.S_oeis_a197988.Two0.turnOrbitTable d
```

- `OMA.S_oeis_a197988.Two0.turn_orbit_table` · line 2378 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.turn_orbit_table (d : Fin 54) :
  OMA.S_oeis_a197988.orbit OMA.S_oeis_a197988.Two0.sampleTurn d = OMA.S_oeis_a197988.Two0.turnOrbitTable d
```

- `OMA.S_oeis_a197988.Two0.turn_sameCycle` · line 2382 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.turn_sameCycle (d e : Fin 54) :
  OMA.S_oeis_a197988.Two0.sampleTurn.SameCycle d e ↔ e ∈ OMA.S_oeis_a197988.Two0.turnOrbitTable d
```

- `OMA.S_oeis_a197988.Two0.turn_orbits` · line 2384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.turn_orbits :
  OMA.S_oeis_a197988.orbits OMA.S_oeis_a197988.Two0.sampleTurn =
    {{0, 1}, {2, 3}, {4, 5, 6}, {7, 8}, {9, 10, 11}, {12, 13}, {14, 15}, {16, 17, 18}, {19, 20}, {21, 22, 23}, {24, 25},
      {26, 27}, {28, 29, 30}, {31, 32}, {33, 34, 35}, {36, 37, 38}, {39, 40, 41}, {42, 43, 44}, {45, 46, 47},
      {48, 49, 50}, {51, 52, 53}}
```

- `OMA.S_oeis_a197988.Two0.face_label_invariant` · line 2396 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.face_label_invariant (d : Fin 54) :
  OMA.S_oeis_a197988.Two0.faceLabel ((OMA.S_oeis_a197988.Two0.sampleTurn * OMA.S_oeis_a197988.Two0.sampleFlip) d) =
    OMA.S_oeis_a197988.Two0.faceLabel d
```

- `OMA.S_oeis_a197988.Two0.face_paths` · line 2398 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.face_paths (d : Fin 54) :
  ((OMA.S_oeis_a197988.Two0.sampleTurn * OMA.S_oeis_a197988.Two0.sampleFlip) ^ OMA.S_oeis_a197988.Two0.faceSteps d) d =
    OMA.S_oeis_a197988.Two0.faceRepresentative (OMA.S_oeis_a197988.Two0.faceLabel d)
```

- `OMA.S_oeis_a197988.Two0.face_label_membership` · line 2402 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.face_label_membership (d e : Fin 54) :
  OMA.S_oeis_a197988.Two0.faceLabel d = OMA.S_oeis_a197988.Two0.faceLabel e ↔
    e ∈ OMA.S_oeis_a197988.Two0.faceOrbitTable d
```

- `OMA.S_oeis_a197988.Two0.face_orbit_table` · line 2404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.face_orbit_table (d : Fin 54) :
  OMA.S_oeis_a197988.orbit (OMA.S_oeis_a197988.Two0.sampleTurn * OMA.S_oeis_a197988.Two0.sampleFlip) d =
    OMA.S_oeis_a197988.Two0.faceOrbitTable d
```

- `OMA.S_oeis_a197988.Two0.face_sameCycle` · line 2408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.face_sameCycle (d e : Fin 54) :
  (OMA.S_oeis_a197988.Two0.sampleTurn * OMA.S_oeis_a197988.Two0.sampleFlip).SameCycle d e ↔
    e ∈ OMA.S_oeis_a197988.Two0.faceOrbitTable d
```

- `OMA.S_oeis_a197988.Two0.face_orbits` · line 2410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.face_orbits :
  OMA.S_oeis_a197988.orbits (OMA.S_oeis_a197988.Two0.sampleTurn * OMA.S_oeis_a197988.Two0.sampleFlip) =
    {{0, 2, 4, 7, 9, 12, 14, 16, 19, 21, 24, 26, 28, 31, 33}, {1, 3, 6, 34, 36}, {5, 8, 11, 37, 41, 43},
      {10, 13, 15, 18, 39, 47}, {17, 20, 23, 45, 50}, {22, 25, 27, 30, 48, 53}, {29, 32, 35, 38, 42, 51},
      {40, 44, 46, 49, 52}}
```

- `OMA.S_oeis_a197988.Two0.sample_outside` · line 2414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_outside :
  OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.Two0.sample = OMA.S_oeis_a197988.Two0.faceOrbitTable 0
```

- `OMA.S_oeis_a197988.Two0.sample_flip` · line 2417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_flip (d : Fin OMA.S_oeis_a197988.Two0.sample.size) :
  OMA.S_oeis_a197988.Two0.sample.flip (OMA.S_oeis_a197988.Two0.sample.flip d) = d ∧
    OMA.S_oeis_a197988.Two0.sample.flip d ≠ d
```

- `OMA.S_oeis_a197988.Two0.sample_no_loop` · line 2418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_no_loop (d : Fin 54) :
  ¬OMA.S_oeis_a197988.Two0.sampleTurn.SameCycle d (OMA.S_oeis_a197988.Two0.sample.flip d)
```

- `OMA.S_oeis_a197988.Two0.sample_no_multiple` · line 2421 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_no_multiple (d e : Fin 54) :
  OMA.S_oeis_a197988.Two0.sampleTurn.SameCycle d e →
    OMA.S_oeis_a197988.Two0.sampleTurn.SameCycle (OMA.S_oeis_a197988.Two0.sample.flip d)
        (OMA.S_oeis_a197988.Two0.sample.flip e) →
      d = e
```

- `OMA.S_oeis_a197988.Two0.sample_vertices` · line 2425 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_vertices : 3 ≤ (OMA.S_oeis_a197988.orbits OMA.S_oeis_a197988.Two0.sampleTurn).card
```

- `OMA.S_oeis_a197988.Two0.sample_euler` · line 2428 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_euler :
  (OMA.S_oeis_a197988.orbits OMA.S_oeis_a197988.Two0.sampleTurn).card +
      (OMA.S_oeis_a197988.orbits (OMA.S_oeis_a197988.Two0.sampleTurn * OMA.S_oeis_a197988.Two0.sampleFlip)).card =
    OMA.S_oeis_a197988.Two0.sample.size / 2 + 2
```

- `OMA.S_oeis_a197988.Two0.sample_faces_simple` · line 2431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_faces_simple (d e : Fin 54) :
  (OMA.S_oeis_a197988.Two0.sampleTurn * OMA.S_oeis_a197988.Two0.sampleFlip).SameCycle d e →
    OMA.S_oeis_a197988.Two0.sampleTurn.SameCycle d e → d = e
```

- `OMA.S_oeis_a197988.Two0.sample_degrees` · line 2434 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_degrees (d : Fin OMA.S_oeis_a197988.Two0.sample.size) :
  OMA.S_oeis_a197988.degree OMA.S_oeis_a197988.Two0.sample d = 3 ∨
    OMA.S_oeis_a197988.degree OMA.S_oeis_a197988.Two0.sample d = 2 ∧
      ∃ e ∈ OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.Two0.sample, OMA.S_oeis_a197988.Two0.sampleTurn.SameCycle d e
```

- `OMA.S_oeis_a197988.Two0.sample_inside` · line 2438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_inside :
  OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.Two0.sample =
    {{1, 34, 36, 6, 3}, {5, 37, 43, 41, 11, 8}, {10, 39, 47, 18, 15, 13}, {17, 45, 50, 23, 20},
      {22, 48, 53, 30, 27, 25}, {29, 51, 42, 38, 35, 32}, {40, 44, 52, 49, 46}}
```

- `OMA.S_oeis_a197988.Two0.sample_face_sizes` · line 2441 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_face_sizes (F : Finset (Fin OMA.S_oeis_a197988.Two0.sample.size)) :
  F ∈ OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.Two0.sample → F.card = 5 ∨ F.card = 6
```

- `OMA.S_oeis_a197988.Two0.sample_pentagons` · line 2446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_pentagons :
  {F ∈ OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.Two0.sample | F.card = 5}.card = 3
```

- `OMA.S_oeis_a197988.Two0.sample_rim` · line 2449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_rim :
  ∃ d ∈ OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.Two0.sample,
    ∃ F ∈ OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.Two0.sample,
      F.card = 5 ∧ OMA.S_oeis_a197988.Two0.sample.flip d ∈ F
```

- `OMA.S_oeis_a197988.Two0.sample_word` · line 2451 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_word :
  ∃ d ∈ OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.Two0.sample,
    OMA.S_oeis_a197988.boundaryWord OMA.S_oeis_a197988.Two0.sample d = OMA.S_oeis_a197988.boundary 2 ∨
      OMA.S_oeis_a197988.boundaryWord OMA.S_oeis_a197988.Two0.sample d = (OMA.S_oeis_a197988.boundary 2).reverse
```

- `OMA.S_oeis_a197988.Two0.sample_rank_zero` · line 2463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_rank_zero (v d : Fin 54) :
  ¬OMA.S_oeis_a197988.Two0.sampleTurn.SameCycle v d →
    OMA.S_oeis_a197988.Two0.sampleRanks v d = 0 → d = OMA.S_oeis_a197988.Two0.sampleRoots v
```

- `OMA.S_oeis_a197988.Two0.sample_rank_step` · line 2467 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_rank_step (v d : Fin 54) :
  ¬OMA.S_oeis_a197988.Two0.sampleTurn.SameCycle v d →
    OMA.S_oeis_a197988.Two0.sampleRanks v d ≠ 0 →
      ¬OMA.S_oeis_a197988.Two0.sampleTurn.SameCycle v (OMA.S_oeis_a197988.Two0.sampleParents v d) ∧
        OMA.S_oeis_a197988.Two0.sampleRanks v (OMA.S_oeis_a197988.Two0.sampleParents v d) <
            OMA.S_oeis_a197988.Two0.sampleRanks v d ∧
          OMA.S_oeis_a197988.avoiding OMA.S_oeis_a197988.Two0.sample v d (OMA.S_oeis_a197988.Two0.sampleParents v d) ∧
            OMA.S_oeis_a197988.avoiding OMA.S_oeis_a197988.Two0.sample v (OMA.S_oeis_a197988.Two0.sampleParents v d) d
```

- `OMA.S_oeis_a197988.Two0.sample_two_connected` · line 2475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_two_connected (v d e : Fin 54) :
  ¬OMA.S_oeis_a197988.Two0.sampleTurn.SameCycle v d →
    ¬OMA.S_oeis_a197988.Two0.sampleTurn.SameCycle v e →
      Relation.ReflTransGen (OMA.S_oeis_a197988.avoiding OMA.S_oeis_a197988.Two0.sample v) d e
```

- `OMA.S_oeis_a197988.Two0.sample_spare_vertex` · line 2482 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_spare_vertex (d e : Fin 54) :
  ∃ v, ¬OMA.S_oeis_a197988.Two0.sampleTurn.SameCycle v d ∧ ¬OMA.S_oeis_a197988.Two0.sampleTurn.SameCycle v e
```

- `OMA.S_oeis_a197988.Two0.sample_connected` · line 2486 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_connected (d e : Fin OMA.S_oeis_a197988.Two0.sample.size) :
  Relation.ReflTransGen (OMA.S_oeis_a197988.adjacent OMA.S_oeis_a197988.Two0.sample) d e
```

- `OMA.S_oeis_a197988.Two0.sample_isPatch` · line 2502 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two0.sample_isPatch :
  OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 2) OMA.S_oeis_a197988.Two0.sample
```

- `OMA.S_oeis_a197988.Two1.turn_label_invariant` · line 2541 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.turn_label_invariant (d : Fin 48) :
  OMA.S_oeis_a197988.Two1.turnLabel (OMA.S_oeis_a197988.Two1.sampleTurn d) = OMA.S_oeis_a197988.Two1.turnLabel d
```

- `OMA.S_oeis_a197988.Two1.turn_paths` · line 2543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.turn_paths (d : Fin 48) :
  (OMA.S_oeis_a197988.Two1.sampleTurn ^ OMA.S_oeis_a197988.Two1.turnSteps d) d =
    OMA.S_oeis_a197988.Two1.turnRepresentative (OMA.S_oeis_a197988.Two1.turnLabel d)
```

- `OMA.S_oeis_a197988.Two1.turn_label_membership` · line 2547 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.turn_label_membership (d e : Fin 48) :
  OMA.S_oeis_a197988.Two1.turnLabel d = OMA.S_oeis_a197988.Two1.turnLabel e ↔
    e ∈ OMA.S_oeis_a197988.Two1.turnOrbitTable d
```

- `OMA.S_oeis_a197988.Two1.turn_orbit_table` · line 2549 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.turn_orbit_table (d : Fin 48) :
  OMA.S_oeis_a197988.orbit OMA.S_oeis_a197988.Two1.sampleTurn d = OMA.S_oeis_a197988.Two1.turnOrbitTable d
```

- `OMA.S_oeis_a197988.Two1.turn_sameCycle` · line 2553 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.turn_sameCycle (d e : Fin 48) :
  OMA.S_oeis_a197988.Two1.sampleTurn.SameCycle d e ↔ e ∈ OMA.S_oeis_a197988.Two1.turnOrbitTable d
```

- `OMA.S_oeis_a197988.Two1.turn_orbits` · line 2555 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.turn_orbits :
  OMA.S_oeis_a197988.orbits OMA.S_oeis_a197988.Two1.sampleTurn =
    {{0, 1}, {2, 3}, {4, 5, 6}, {7, 8}, {9, 10, 11}, {12, 13}, {14, 15}, {16, 17, 18}, {19, 20}, {21, 22, 23}, {24, 25},
      {26, 27}, {28, 29, 30}, {31, 32}, {33, 34, 35}, {36, 37, 38}, {39, 40, 41}, {42, 43, 44}, {45, 46, 47}}
```

- `OMA.S_oeis_a197988.Two1.face_label_invariant` · line 2567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.face_label_invariant (d : Fin 48) :
  OMA.S_oeis_a197988.Two1.faceLabel ((OMA.S_oeis_a197988.Two1.sampleTurn * OMA.S_oeis_a197988.Two1.sampleFlip) d) =
    OMA.S_oeis_a197988.Two1.faceLabel d
```

- `OMA.S_oeis_a197988.Two1.face_paths` · line 2569 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.face_paths (d : Fin 48) :
  ((OMA.S_oeis_a197988.Two1.sampleTurn * OMA.S_oeis_a197988.Two1.sampleFlip) ^ OMA.S_oeis_a197988.Two1.faceSteps d) d =
    OMA.S_oeis_a197988.Two1.faceRepresentative (OMA.S_oeis_a197988.Two1.faceLabel d)
```

- `OMA.S_oeis_a197988.Two1.face_label_membership` · line 2573 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.face_label_membership (d e : Fin 48) :
  OMA.S_oeis_a197988.Two1.faceLabel d = OMA.S_oeis_a197988.Two1.faceLabel e ↔
    e ∈ OMA.S_oeis_a197988.Two1.faceOrbitTable d
```

- `OMA.S_oeis_a197988.Two1.face_orbit_table` · line 2575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.face_orbit_table (d : Fin 48) :
  OMA.S_oeis_a197988.orbit (OMA.S_oeis_a197988.Two1.sampleTurn * OMA.S_oeis_a197988.Two1.sampleFlip) d =
    OMA.S_oeis_a197988.Two1.faceOrbitTable d
```

- `OMA.S_oeis_a197988.Two1.face_sameCycle` · line 2579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.face_sameCycle (d e : Fin 48) :
  (OMA.S_oeis_a197988.Two1.sampleTurn * OMA.S_oeis_a197988.Two1.sampleFlip).SameCycle d e ↔
    e ∈ OMA.S_oeis_a197988.Two1.faceOrbitTable d
```

- `OMA.S_oeis_a197988.Two1.face_orbits` · line 2581 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.face_orbits :
  OMA.S_oeis_a197988.orbits (OMA.S_oeis_a197988.Two1.sampleTurn * OMA.S_oeis_a197988.Two1.sampleFlip) =
    {{0, 2, 4, 7, 9, 12, 14, 16, 19, 21, 24, 26, 28, 31, 33}, {1, 3, 6, 34, 36}, {5, 8, 11, 37, 40, 43},
      {10, 13, 15, 18, 41}, {17, 20, 23, 39, 44, 46}, {22, 25, 27, 30, 47}, {29, 32, 35, 38, 42, 45}}
```

- `OMA.S_oeis_a197988.Two1.sample_outside` · line 2585 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_outside :
  OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.Two1.sample = OMA.S_oeis_a197988.Two1.faceOrbitTable 0
```

- `OMA.S_oeis_a197988.Two1.sample_flip` · line 2588 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_flip (d : Fin OMA.S_oeis_a197988.Two1.sample.size) :
  OMA.S_oeis_a197988.Two1.sample.flip (OMA.S_oeis_a197988.Two1.sample.flip d) = d ∧
    OMA.S_oeis_a197988.Two1.sample.flip d ≠ d
```

- `OMA.S_oeis_a197988.Two1.sample_no_loop` · line 2589 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_no_loop (d : Fin 48) :
  ¬OMA.S_oeis_a197988.Two1.sampleTurn.SameCycle d (OMA.S_oeis_a197988.Two1.sample.flip d)
```

- `OMA.S_oeis_a197988.Two1.sample_no_multiple` · line 2592 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_no_multiple (d e : Fin 48) :
  OMA.S_oeis_a197988.Two1.sampleTurn.SameCycle d e →
    OMA.S_oeis_a197988.Two1.sampleTurn.SameCycle (OMA.S_oeis_a197988.Two1.sample.flip d)
        (OMA.S_oeis_a197988.Two1.sample.flip e) →
      d = e
```

- `OMA.S_oeis_a197988.Two1.sample_vertices` · line 2596 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_vertices : 3 ≤ (OMA.S_oeis_a197988.orbits OMA.S_oeis_a197988.Two1.sampleTurn).card
```

- `OMA.S_oeis_a197988.Two1.sample_euler` · line 2599 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_euler :
  (OMA.S_oeis_a197988.orbits OMA.S_oeis_a197988.Two1.sampleTurn).card +
      (OMA.S_oeis_a197988.orbits (OMA.S_oeis_a197988.Two1.sampleTurn * OMA.S_oeis_a197988.Two1.sampleFlip)).card =
    OMA.S_oeis_a197988.Two1.sample.size / 2 + 2
```

- `OMA.S_oeis_a197988.Two1.sample_faces_simple` · line 2602 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_faces_simple (d e : Fin 48) :
  (OMA.S_oeis_a197988.Two1.sampleTurn * OMA.S_oeis_a197988.Two1.sampleFlip).SameCycle d e →
    OMA.S_oeis_a197988.Two1.sampleTurn.SameCycle d e → d = e
```

- `OMA.S_oeis_a197988.Two1.sample_degrees` · line 2605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_degrees (d : Fin OMA.S_oeis_a197988.Two1.sample.size) :
  OMA.S_oeis_a197988.degree OMA.S_oeis_a197988.Two1.sample d = 3 ∨
    OMA.S_oeis_a197988.degree OMA.S_oeis_a197988.Two1.sample d = 2 ∧
      ∃ e ∈ OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.Two1.sample, OMA.S_oeis_a197988.Two1.sampleTurn.SameCycle d e
```

- `OMA.S_oeis_a197988.Two1.sample_inside` · line 2609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_inside :
  OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.Two1.sample =
    {{1, 34, 36, 6, 3}, {5, 37, 43, 40, 11, 8}, {10, 41, 18, 15, 13}, {17, 39, 44, 46, 23, 20}, {22, 47, 30, 27, 25},
      {29, 45, 42, 38, 35, 32}}
```

- `OMA.S_oeis_a197988.Two1.sample_face_sizes` · line 2612 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_face_sizes (F : Finset (Fin OMA.S_oeis_a197988.Two1.sample.size)) :
  F ∈ OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.Two1.sample → F.card = 5 ∨ F.card = 6
```

- `OMA.S_oeis_a197988.Two1.sample_pentagons` · line 2617 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_pentagons :
  {F ∈ OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.Two1.sample | F.card = 5}.card = 3
```

- `OMA.S_oeis_a197988.Two1.sample_rim` · line 2620 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_rim :
  ∃ d ∈ OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.Two1.sample,
    ∃ F ∈ OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.Two1.sample,
      F.card = 5 ∧ OMA.S_oeis_a197988.Two1.sample.flip d ∈ F
```

- `OMA.S_oeis_a197988.Two1.sample_word` · line 2622 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_word :
  ∃ d ∈ OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.Two1.sample,
    OMA.S_oeis_a197988.boundaryWord OMA.S_oeis_a197988.Two1.sample d = OMA.S_oeis_a197988.boundary 2 ∨
      OMA.S_oeis_a197988.boundaryWord OMA.S_oeis_a197988.Two1.sample d = (OMA.S_oeis_a197988.boundary 2).reverse
```

- `OMA.S_oeis_a197988.Two1.sample_rank_zero` · line 2634 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_rank_zero (v d : Fin 48) :
  ¬OMA.S_oeis_a197988.Two1.sampleTurn.SameCycle v d →
    OMA.S_oeis_a197988.Two1.sampleRanks v d = 0 → d = OMA.S_oeis_a197988.Two1.sampleRoots v
```

- `OMA.S_oeis_a197988.Two1.sample_rank_step` · line 2638 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_rank_step (v d : Fin 48) :
  ¬OMA.S_oeis_a197988.Two1.sampleTurn.SameCycle v d →
    OMA.S_oeis_a197988.Two1.sampleRanks v d ≠ 0 →
      ¬OMA.S_oeis_a197988.Two1.sampleTurn.SameCycle v (OMA.S_oeis_a197988.Two1.sampleParents v d) ∧
        OMA.S_oeis_a197988.Two1.sampleRanks v (OMA.S_oeis_a197988.Two1.sampleParents v d) <
            OMA.S_oeis_a197988.Two1.sampleRanks v d ∧
          OMA.S_oeis_a197988.avoiding OMA.S_oeis_a197988.Two1.sample v d (OMA.S_oeis_a197988.Two1.sampleParents v d) ∧
            OMA.S_oeis_a197988.avoiding OMA.S_oeis_a197988.Two1.sample v (OMA.S_oeis_a197988.Two1.sampleParents v d) d
```

- `OMA.S_oeis_a197988.Two1.sample_two_connected` · line 2646 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_two_connected (v d e : Fin 48) :
  ¬OMA.S_oeis_a197988.Two1.sampleTurn.SameCycle v d →
    ¬OMA.S_oeis_a197988.Two1.sampleTurn.SameCycle v e →
      Relation.ReflTransGen (OMA.S_oeis_a197988.avoiding OMA.S_oeis_a197988.Two1.sample v) d e
```

- `OMA.S_oeis_a197988.Two1.sample_spare_vertex` · line 2653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_spare_vertex (d e : Fin 48) :
  ∃ v, ¬OMA.S_oeis_a197988.Two1.sampleTurn.SameCycle v d ∧ ¬OMA.S_oeis_a197988.Two1.sampleTurn.SameCycle v e
```

- `OMA.S_oeis_a197988.Two1.sample_connected` · line 2657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_connected (d e : Fin OMA.S_oeis_a197988.Two1.sample.size) :
  Relation.ReflTransGen (OMA.S_oeis_a197988.adjacent OMA.S_oeis_a197988.Two1.sample) d e
```

- `OMA.S_oeis_a197988.Two1.sample_isPatch` · line 2673 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two1.sample_isPatch :
  OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 2) OMA.S_oeis_a197988.Two1.sample
```

- `OMA.S_oeis_a197988.Two2.turn_label_invariant` · line 2712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.turn_label_invariant (d : Fin 54) :
  OMA.S_oeis_a197988.Two2.turnLabel (OMA.S_oeis_a197988.Two2.sampleTurn d) = OMA.S_oeis_a197988.Two2.turnLabel d
```

- `OMA.S_oeis_a197988.Two2.turn_paths` · line 2714 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.turn_paths (d : Fin 54) :
  (OMA.S_oeis_a197988.Two2.sampleTurn ^ OMA.S_oeis_a197988.Two2.turnSteps d) d =
    OMA.S_oeis_a197988.Two2.turnRepresentative (OMA.S_oeis_a197988.Two2.turnLabel d)
```

- `OMA.S_oeis_a197988.Two2.turn_label_membership` · line 2718 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.turn_label_membership (d e : Fin 54) :
  OMA.S_oeis_a197988.Two2.turnLabel d = OMA.S_oeis_a197988.Two2.turnLabel e ↔
    e ∈ OMA.S_oeis_a197988.Two2.turnOrbitTable d
```

- `OMA.S_oeis_a197988.Two2.turn_orbit_table` · line 2720 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.turn_orbit_table (d : Fin 54) :
  OMA.S_oeis_a197988.orbit OMA.S_oeis_a197988.Two2.sampleTurn d = OMA.S_oeis_a197988.Two2.turnOrbitTable d
```

- `OMA.S_oeis_a197988.Two2.turn_sameCycle` · line 2724 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.turn_sameCycle (d e : Fin 54) :
  OMA.S_oeis_a197988.Two2.sampleTurn.SameCycle d e ↔ e ∈ OMA.S_oeis_a197988.Two2.turnOrbitTable d
```

- `OMA.S_oeis_a197988.Two2.turn_orbits` · line 2726 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.turn_orbits :
  OMA.S_oeis_a197988.orbits OMA.S_oeis_a197988.Two2.sampleTurn =
    {{0, 1}, {2, 3}, {4, 5, 6}, {7, 8}, {9, 10, 11}, {12, 13}, {14, 15}, {16, 17, 18}, {19, 20}, {21, 22, 23}, {24, 25},
      {26, 27}, {28, 29, 30}, {31, 32}, {33, 34, 35}, {36, 37, 38}, {39, 40, 41}, {42, 43, 44}, {45, 46, 47},
      {48, 49, 50}, {51, 52, 53}}
```

- `OMA.S_oeis_a197988.Two2.face_label_invariant` · line 2738 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.face_label_invariant (d : Fin 54) :
  OMA.S_oeis_a197988.Two2.faceLabel ((OMA.S_oeis_a197988.Two2.sampleTurn * OMA.S_oeis_a197988.Two2.sampleFlip) d) =
    OMA.S_oeis_a197988.Two2.faceLabel d
```

- `OMA.S_oeis_a197988.Two2.face_paths` · line 2740 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.face_paths (d : Fin 54) :
  ((OMA.S_oeis_a197988.Two2.sampleTurn * OMA.S_oeis_a197988.Two2.sampleFlip) ^ OMA.S_oeis_a197988.Two2.faceSteps d) d =
    OMA.S_oeis_a197988.Two2.faceRepresentative (OMA.S_oeis_a197988.Two2.faceLabel d)
```

- `OMA.S_oeis_a197988.Two2.face_label_membership` · line 2744 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.face_label_membership (d e : Fin 54) :
  OMA.S_oeis_a197988.Two2.faceLabel d = OMA.S_oeis_a197988.Two2.faceLabel e ↔
    e ∈ OMA.S_oeis_a197988.Two2.faceOrbitTable d
```

- `OMA.S_oeis_a197988.Two2.face_orbit_table` · line 2746 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.face_orbit_table (d : Fin 54) :
  OMA.S_oeis_a197988.orbit (OMA.S_oeis_a197988.Two2.sampleTurn * OMA.S_oeis_a197988.Two2.sampleFlip) d =
    OMA.S_oeis_a197988.Two2.faceOrbitTable d
```

- `OMA.S_oeis_a197988.Two2.face_sameCycle` · line 2750 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.face_sameCycle (d e : Fin 54) :
  (OMA.S_oeis_a197988.Two2.sampleTurn * OMA.S_oeis_a197988.Two2.sampleFlip).SameCycle d e ↔
    e ∈ OMA.S_oeis_a197988.Two2.faceOrbitTable d
```

- `OMA.S_oeis_a197988.Two2.face_orbits` · line 2752 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.face_orbits :
  OMA.S_oeis_a197988.orbits (OMA.S_oeis_a197988.Two2.sampleTurn * OMA.S_oeis_a197988.Two2.sampleFlip) =
    {{0, 2, 4, 7, 9, 12, 14, 16, 19, 21, 24, 26, 28, 31, 33}, {1, 3, 6, 34, 36, 39}, {5, 8, 11, 37, 44},
      {10, 13, 15, 18, 42, 47}, {17, 20, 23, 45, 50}, {22, 25, 27, 30, 48, 53}, {29, 32, 35, 41, 51},
      {38, 40, 43, 46, 49, 52}}
```

- `OMA.S_oeis_a197988.Two2.sample_outside` · line 2756 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_outside :
  OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.Two2.sample = OMA.S_oeis_a197988.Two2.faceOrbitTable 0
```

- `OMA.S_oeis_a197988.Two2.sample_flip` · line 2759 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_flip (d : Fin OMA.S_oeis_a197988.Two2.sample.size) :
  OMA.S_oeis_a197988.Two2.sample.flip (OMA.S_oeis_a197988.Two2.sample.flip d) = d ∧
    OMA.S_oeis_a197988.Two2.sample.flip d ≠ d
```

- `OMA.S_oeis_a197988.Two2.sample_no_loop` · line 2760 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_no_loop (d : Fin 54) :
  ¬OMA.S_oeis_a197988.Two2.sampleTurn.SameCycle d (OMA.S_oeis_a197988.Two2.sample.flip d)
```

- `OMA.S_oeis_a197988.Two2.sample_no_multiple` · line 2763 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_no_multiple (d e : Fin 54) :
  OMA.S_oeis_a197988.Two2.sampleTurn.SameCycle d e →
    OMA.S_oeis_a197988.Two2.sampleTurn.SameCycle (OMA.S_oeis_a197988.Two2.sample.flip d)
        (OMA.S_oeis_a197988.Two2.sample.flip e) →
      d = e
```

- `OMA.S_oeis_a197988.Two2.sample_vertices` · line 2767 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_vertices : 3 ≤ (OMA.S_oeis_a197988.orbits OMA.S_oeis_a197988.Two2.sampleTurn).card
```

- `OMA.S_oeis_a197988.Two2.sample_euler` · line 2770 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_euler :
  (OMA.S_oeis_a197988.orbits OMA.S_oeis_a197988.Two2.sampleTurn).card +
      (OMA.S_oeis_a197988.orbits (OMA.S_oeis_a197988.Two2.sampleTurn * OMA.S_oeis_a197988.Two2.sampleFlip)).card =
    OMA.S_oeis_a197988.Two2.sample.size / 2 + 2
```

- `OMA.S_oeis_a197988.Two2.sample_faces_simple` · line 2773 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_faces_simple (d e : Fin 54) :
  (OMA.S_oeis_a197988.Two2.sampleTurn * OMA.S_oeis_a197988.Two2.sampleFlip).SameCycle d e →
    OMA.S_oeis_a197988.Two2.sampleTurn.SameCycle d e → d = e
```

- `OMA.S_oeis_a197988.Two2.sample_degrees` · line 2776 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_degrees (d : Fin OMA.S_oeis_a197988.Two2.sample.size) :
  OMA.S_oeis_a197988.degree OMA.S_oeis_a197988.Two2.sample d = 3 ∨
    OMA.S_oeis_a197988.degree OMA.S_oeis_a197988.Two2.sample d = 2 ∧
      ∃ e ∈ OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.Two2.sample, OMA.S_oeis_a197988.Two2.sampleTurn.SameCycle d e
```

- `OMA.S_oeis_a197988.Two2.sample_inside` · line 2780 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_inside :
  OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.Two2.sample =
    {{1, 34, 39, 36, 6, 3}, {5, 37, 44, 11, 8}, {10, 42, 47, 18, 15, 13}, {17, 45, 50, 23, 20},
      {22, 48, 53, 30, 27, 25}, {29, 51, 41, 35, 32}, {38, 40, 52, 49, 46, 43}}
```

- `OMA.S_oeis_a197988.Two2.sample_face_sizes` · line 2783 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_face_sizes (F : Finset (Fin OMA.S_oeis_a197988.Two2.sample.size)) :
  F ∈ OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.Two2.sample → F.card = 5 ∨ F.card = 6
```

- `OMA.S_oeis_a197988.Two2.sample_pentagons` · line 2788 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_pentagons :
  {F ∈ OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.Two2.sample | F.card = 5}.card = 3
```

- `OMA.S_oeis_a197988.Two2.sample_rim` · line 2791 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_rim :
  ∃ d ∈ OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.Two2.sample,
    ∃ F ∈ OMA.S_oeis_a197988.inside OMA.S_oeis_a197988.Two2.sample,
      F.card = 5 ∧ OMA.S_oeis_a197988.Two2.sample.flip d ∈ F
```

- `OMA.S_oeis_a197988.Two2.sample_word` · line 2793 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_word :
  ∃ d ∈ OMA.S_oeis_a197988.outside OMA.S_oeis_a197988.Two2.sample,
    OMA.S_oeis_a197988.boundaryWord OMA.S_oeis_a197988.Two2.sample d = OMA.S_oeis_a197988.boundary 2 ∨
      OMA.S_oeis_a197988.boundaryWord OMA.S_oeis_a197988.Two2.sample d = (OMA.S_oeis_a197988.boundary 2).reverse
```

- `OMA.S_oeis_a197988.Two2.sample_rank_zero` · line 2805 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_rank_zero (v d : Fin 54) :
  ¬OMA.S_oeis_a197988.Two2.sampleTurn.SameCycle v d →
    OMA.S_oeis_a197988.Two2.sampleRanks v d = 0 → d = OMA.S_oeis_a197988.Two2.sampleRoots v
```

- `OMA.S_oeis_a197988.Two2.sample_rank_step` · line 2809 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_rank_step (v d : Fin 54) :
  ¬OMA.S_oeis_a197988.Two2.sampleTurn.SameCycle v d →
    OMA.S_oeis_a197988.Two2.sampleRanks v d ≠ 0 →
      ¬OMA.S_oeis_a197988.Two2.sampleTurn.SameCycle v (OMA.S_oeis_a197988.Two2.sampleParents v d) ∧
        OMA.S_oeis_a197988.Two2.sampleRanks v (OMA.S_oeis_a197988.Two2.sampleParents v d) <
            OMA.S_oeis_a197988.Two2.sampleRanks v d ∧
          OMA.S_oeis_a197988.avoiding OMA.S_oeis_a197988.Two2.sample v d (OMA.S_oeis_a197988.Two2.sampleParents v d) ∧
            OMA.S_oeis_a197988.avoiding OMA.S_oeis_a197988.Two2.sample v (OMA.S_oeis_a197988.Two2.sampleParents v d) d
```

- `OMA.S_oeis_a197988.Two2.sample_two_connected` · line 2817 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_two_connected (v d e : Fin 54) :
  ¬OMA.S_oeis_a197988.Two2.sampleTurn.SameCycle v d →
    ¬OMA.S_oeis_a197988.Two2.sampleTurn.SameCycle v e →
      Relation.ReflTransGen (OMA.S_oeis_a197988.avoiding OMA.S_oeis_a197988.Two2.sample v) d e
```

- `OMA.S_oeis_a197988.Two2.sample_spare_vertex` · line 2824 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_spare_vertex (d e : Fin 54) :
  ∃ v, ¬OMA.S_oeis_a197988.Two2.sampleTurn.SameCycle v d ∧ ¬OMA.S_oeis_a197988.Two2.sampleTurn.SameCycle v e
```

- `OMA.S_oeis_a197988.Two2.sample_connected` · line 2828 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_connected (d e : Fin OMA.S_oeis_a197988.Two2.sample.size) :
  Relation.ReflTransGen (OMA.S_oeis_a197988.adjacent OMA.S_oeis_a197988.Two2.sample) d e
```

- `OMA.S_oeis_a197988.Two2.sample_isPatch` · line 2844 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.Two2.sample_isPatch :
  OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary 2) OMA.S_oeis_a197988.Two2.sample
```

- `OMA.S_oeis_a197988.two0_pentagonEdges` · line 2861 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.two0_pentagonEdges : OMA.S_oeis_a197988.pentagonEdgeCount OMA.S_oeis_a197988.Two0.sample = 2
```

- `OMA.S_oeis_a197988.two2_pentagonEdges` · line 2868 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.two2_pentagonEdges : OMA.S_oeis_a197988.pentagonEdgeCount OMA.S_oeis_a197988.Two2.sample = 0
```

- `OMA.S_oeis_a197988.threeTwoClasses_injective` · line 2880 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.threeTwoClasses_injective : Function.Injective OMA.S_oeis_a197988.threeTwoClasses
```

- `OMA.S_oeis_a197988.three_le_card_classes_two` · line 2908 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.three_le_card_classes_two [Finite (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary 2))] :
  3 ≤ Nat.card (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary 2))
```

- `OMA.S_oeis_a197988.residue_three` · line 2924 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.residue_three (t : ℕ) : OMA.S_oeis_a197988.residueLine 3 t = 1
```

- `OMA.S_oeis_a197988.residueLine_add_three` · line 2929 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.residueLine_add_three (n t : ℕ) :
  OMA.S_oeis_a197988.residueLine (n + 3) t = OMA.S_oeis_a197988.residueLine n t + 1
```

- `OMA.S_oeis_a197988.three_residueLines` · line 2935 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.three_residueLines (n t : ℕ) : ∑ b ∈ Finset.range 3, OMA.S_oeis_a197988.residueLine n (t + b) = n
```

- `OMA.S_oeis_a197988.residuePlane_add_three` · line 2943 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.residuePlane_add_three (n t : ℕ) :
  OMA.S_oeis_a197988.residuePlane (n + 3) t = OMA.S_oeis_a197988.residuePlane n t + 2 * n + 3
```

- `OMA.S_oeis_a197988.three_residuePlanes` · line 2954 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.three_residuePlanes (n t : ℕ) :
  ∑ a ∈ Finset.range 3, OMA.S_oeis_a197988.residuePlane n (t + a) = n ^ 2
```

- `OMA.S_oeis_a197988.excludedCube_add_three` · line 2962 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.excludedCube_add_three (n : ℕ) :
  OMA.S_oeis_a197988.excludedCube (n + 3) = OMA.S_oeis_a197988.excludedCube n + 3 * n ^ 2 + 9 * n + 9
```

- `OMA.S_oeis_a197988.markedCount_add_three` · line 2972 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.markedCount_add_three (n : ℕ) :
  OMA.S_oeis_a197988.markedCount (n + 3) = OMA.S_oeis_a197988.markedCount n + 6 * n ^ 2 + 18 * n + 18
```

- `OMA.S_oeis_a197988.excludedCube_add_markedCount` · line 2980 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.excludedCube_add_markedCount (n : ℕ) :
  OMA.S_oeis_a197988.excludedCube n + OMA.S_oeis_a197988.markedCount n = n ^ 3
```

- `OMA.S_oeis_a197988.card_excludedCube` · line 2996 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.card_excludedCube (n : ℕ) :
  {t ∈ OMA.S_oeis_a197988.cubeBox n | (t.1 + t.2.1 + t.2.2) % 3 = 1}.card = OMA.S_oeis_a197988.excludedCube n
```

- `OMA.S_oeis_a197988.card_cubeModel` · line 3005 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.card_cubeModel (n : ℕ) : (OMA.S_oeis_a197988.cubeModel n).card = OMA.S_oeis_a197988.markedCount n
```

- `OMA.S_oeis_a197988.cubeRotation_mem` · line 3016 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.cubeRotation_mem {n : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ OMA.S_oeis_a197988.cubeModel n) :
  OMA.S_oeis_a197988.cubeRotation t ∈ OMA.S_oeis_a197988.cubeModel n
```

- `OMA.S_oeis_a197988.cubeRotation_cube` · line 3024 · verified · axioms none

```lean
OMA.S_oeis_a197988.cubeRotation_cube (t : ℕ × ℕ × ℕ) :
  OMA.S_oeis_a197988.cubeRotation (OMA.S_oeis_a197988.cubeRotation (OMA.S_oeis_a197988.cubeRotation t)) = t
```

- `OMA.S_oeis_a197988.card_cubeRotation_fixed` · line 3028 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.card_cubeRotation_fixed (n : ℕ) :
  {t ∈ OMA.S_oeis_a197988.cubeModel n | OMA.S_oeis_a197988.cubeRotation t = t}.card = n
```

- `OMA.S_oeis_a197988.cube_naive_reflection_three` · line 3052 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.cube_naive_reflection_three : {t ∈ OMA.S_oeis_a197988.cubeModel 3 | (t.1, t.2.2, t.2.1) = t}.card = 6
```

- `OMA.S_oeis_a197988.true_reflection_formula_three` · line 3055 · verified · axioms none

```lean
OMA.S_oeis_a197988.true_reflection_formula_three : OMA.S_oeis_a197988.reflectionCount 3 = 2
```

- `OMA.S_oeis_a197988.RimReverseIsomorphism.flip_eq` · line 3067 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimReverseIsomorphism.flip_eq {M N : OMA.S_oeis_a197988.MapData}
  (self : OMA.S_oeis_a197988.RimReverseIsomorphism M N) (d : Fin M.size) : self.equiv (M.flip d) = N.flip (self.equiv d)
```

- `OMA.S_oeis_a197988.RimReverseIsomorphism.turn_eq` · line 3068 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimReverseIsomorphism.turn_eq {M N : OMA.S_oeis_a197988.MapData}
  (self : OMA.S_oeis_a197988.RimReverseIsomorphism M N) (d : Fin M.size) :
  self.equiv (M.turn d) = (Equiv.symm N.turn) (self.equiv d)
```

- `OMA.S_oeis_a197988.RimReverseIsomorphism.root_cycle` · line 3069 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimReverseIsomorphism.root_cycle {M N : OMA.S_oeis_a197988.MapData}
  (self : OMA.S_oeis_a197988.RimReverseIsomorphism M N) :
  (OMA.S_oeis_a197988.face N).SameCycle (N.flip (self.equiv M.root)) N.root
```

- `OMA.S_oeis_a197988.RimReverseIsomorphism.preserves_degree` · line 3074 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimReverseIsomorphism.preserves_degree {M N : OMA.S_oeis_a197988.MapData}
  (f : OMA.S_oeis_a197988.RimReverseIsomorphism M N) (d : Fin M.size) :
  OMA.S_oeis_a197988.degree M d = OMA.S_oeis_a197988.degree N (f.equiv d)
```

- `OMA.S_oeis_a197988.RimReverseIsomorphism.conjugates_face` · line 3079 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimReverseIsomorphism.conjugates_face {M N : OMA.S_oeis_a197988.MapData}
  (f : OMA.S_oeis_a197988.RimReverseIsomorphism M N) {word : List ℕ} (hN : OMA.S_oeis_a197988.IsPatch word N)
  (d : Fin M.size) :
  N.flip (f.equiv ((OMA.S_oeis_a197988.face M) d)) = (Equiv.symm (OMA.S_oeis_a197988.face N)) (N.flip (f.equiv d))
```

- `OMA.S_oeis_a197988.RimReverseIsomorphism.maps_outside` · line 3084 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimReverseIsomorphism.maps_outside {M N : OMA.S_oeis_a197988.MapData}
  (f : OMA.S_oeis_a197988.RimReverseIsomorphism M N) {word : List ℕ} (hN : OMA.S_oeis_a197988.IsPatch word N)
  {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a197988.outside M) : N.flip (f.equiv d) ∈ OMA.S_oeis_a197988.outside N
```

- `OMA.S_oeis_a197988.RimReverseIsomorphism.maps_breaks` · line 3092 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimReverseIsomorphism.maps_breaks {M N : OMA.S_oeis_a197988.MapData}
  (f : OMA.S_oeis_a197988.RimReverseIsomorphism M N) {word : List ℕ} (hN : OMA.S_oeis_a197988.IsPatch word N)
  {d : Fin M.size} (hd : d ∈ OMA.S_oeis_a197988.breaks M) : N.flip (f.equiv d) ∈ OMA.S_oeis_a197988.breaks N
```

- `OMA.S_oeis_a197988.RimReverseIsomorphism.ext` · line 3110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimReverseIsomorphism.ext {M N : OMA.S_oeis_a197988.MapData}
  (f : OMA.S_oeis_a197988.RimReverseIsomorphism M N) {word : List ℕ} (hM : OMA.S_oeis_a197988.IsPatch word M)
  (g : OMA.S_oeis_a197988.RimReverseIsomorphism M N) (d : Fin M.size) (hd : f.equiv d = g.equiv d) : f = g
```

- `OMA.S_oeis_a197988.rim_reverse_count_le_three` · line 3123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.rim_reverse_count_le_three {n : ℕ} {M N : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M)
  (hN : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) N) :
  Nat.card (OMA.S_oeis_a197988.RimReverseIsomorphism M N) ≤ 3
```

- `OMA.S_oeis_a197988.finite_rim_direct` · line 3137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.finite_rim_direct {word : List ℕ} {M N : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) : Finite (OMA.S_oeis_a197988.RimDirectIsomorphism M N)
```

- `OMA.S_oeis_a197988.finite_rim_reverse` · line 3143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.finite_rim_reverse {word : List ℕ} {M N : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) : Finite (OMA.S_oeis_a197988.RimReverseIsomorphism M N)
```

- `OMA.S_oeis_a197988.signed_isomorphism_count_le_six` · line 3149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.signed_isomorphism_count_le_six {n : ℕ} {M N : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M)
  (hN : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) N) :
  Nat.card (OMA.S_oeis_a197988.RimDirectIsomorphism M N ⊕ OMA.S_oeis_a197988.RimReverseIsomorphism M N) ≤ 6
```

- `OMA.S_oeis_a197988.isomorphic_iff_signed` · line 3159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.isomorphic_iff_signed {M N : OMA.S_oeis_a197988.MapData} :
  OMA.S_oeis_a197988.Isomorphic M N ↔
    Nonempty (OMA.S_oeis_a197988.RimDirectIsomorphism M N ⊕ OMA.S_oeis_a197988.RimReverseIsomorphism M N)
```

- `OMA.S_oeis_a197988.reversing_square_at` · line 3177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.reversing_square_at.{u_1} {A : Type u_1} [Finite A] (p : Equiv.Perm A) (f : A → A)
  (h : ∀ (a : A), f (p a) = (Equiv.symm p) (f a)) {a : A} (ha : p.SameCycle a (f a)) : f (f a) = a
```

- `OMA.S_oeis_a197988.rim_reverse_square` · line 3187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.rim_reverse_square {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) (f : OMA.S_oeis_a197988.RimReverseIsomorphism M M) (d : Fin M.size) :
  f.equiv (f.equiv d) = d
```

- `OMA.S_oeis_a197988.exists_degree_three` · line 3204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.exists_degree_three {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) : ∃ d, OMA.S_oeis_a197988.degree M d = 3
```

- `OMA.S_oeis_a197988.rim_reverse_not_direct` · line 3218 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.rim_reverse_not_direct {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M)
  (f : OMA.S_oeis_a197988.RimReverseIsomorphism M M) : ¬∀ (d : Fin M.size), f.equiv (M.turn d) = M.turn (f.equiv d)
```

- `OMA.S_oeis_a197988.involutive_card_three_fixed` · line 3235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.involutive_card_three_fixed.{u_1} {A : Type u_1} [Fintype A] (hc : Fintype.card A = 3)
  (p : Equiv.Perm A) (hi : Function.Involutive ⇑p) : ∃ a, p a = a
```

- `OMA.S_oeis_a197988.RimReverseIsomorphism.onFaces_involutive` · line 3255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimReverseIsomorphism.onFaces_involutive {M : OMA.S_oeis_a197988.MapData} {word : List ℕ}
  (f : OMA.S_oeis_a197988.RimReverseIsomorphism M M) (hM : OMA.S_oeis_a197988.IsPatch word M) :
  Function.Involutive ⇑f.onFaces
```

- `OMA.S_oeis_a197988.RimReverseIsomorphism.onFaces_image_orbit` · line 3260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimReverseIsomorphism.onFaces_image_orbit {M : OMA.S_oeis_a197988.MapData} {word : List ℕ}
  (f : OMA.S_oeis_a197988.RimReverseIsomorphism M M) (hM : OMA.S_oeis_a197988.IsPatch word M) (d : Fin M.size) :
  Finset.image (⇑f.onFaces) (OMA.S_oeis_a197988.orbit (OMA.S_oeis_a197988.face M) d) =
    OMA.S_oeis_a197988.orbit (OMA.S_oeis_a197988.face M) (f.onFaces d)
```

- `OMA.S_oeis_a197988.RimReverseIsomorphism.onFaces_maps_inside` · line 3276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.RimReverseIsomorphism.onFaces_maps_inside {M : OMA.S_oeis_a197988.MapData} {word : List ℕ}
  (f : OMA.S_oeis_a197988.RimReverseIsomorphism M M) (hM : OMA.S_oeis_a197988.IsPatch word M) {F : Finset (Fin M.size)}
  (hF : F ∈ OMA.S_oeis_a197988.inside M) : Finset.image (⇑f.onFaces) F ∈ OMA.S_oeis_a197988.inside M
```

- `OMA.S_oeis_a197988.reflection_fixed_pentagon` · line 3292 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.reflection_fixed_pentagon {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) (f : OMA.S_oeis_a197988.RimReverseIsomorphism M M) :
  ∃ F ∈ OMA.S_oeis_a197988.inside M, F.card = 5 ∧ Finset.image (⇑f.onFaces) F = F
```

- `OMA.S_oeis_a197988.reversing_boundary_fixed_unique` · line 3326 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.reversing_boundary_fixed_unique {n : ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) (f : OMA.S_oeis_a197988.RimReverseIsomorphism M M)
  {a b : Fin M.size} (ha : a ∈ OMA.S_oeis_a197988.outside M) (hb : b ∈ OMA.S_oeis_a197988.outside M)
  (hfa : f.onFaces a = a) (hfb : f.onFaces b = b) : a = b
```

- `OMA.S_oeis_a197988.reflection_unique_axis` · line 3354 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.reflection_unique_axis {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M)
  (f : OMA.S_oeis_a197988.RimReverseIsomorphism M M) : ∃! d, f.onFaces ↑d = ↑d
```

- `OMA.S_oeis_a197988.boundary_vertices_card` · line 3387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.boundary_vertices_card {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) :
  (OMA.S_oeis_a197988.boundaryVertices M).card = (OMA.S_oeis_a197988.outside M).card
```

- `OMA.S_oeis_a197988.boundary_vertices_subset` · line 3395 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.boundary_vertices_subset (M : OMA.S_oeis_a197988.MapData) :
  OMA.S_oeis_a197988.boundaryVertices M ⊆ OMA.S_oeis_a197988.orbits M.turn
```

- `OMA.S_oeis_a197988.boundary_le_vertices` · line 3400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.boundary_le_vertices {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) :
  (OMA.S_oeis_a197988.outside M).card ≤ (OMA.S_oeis_a197988.orbits M.turn).card
```

- `OMA.S_oeis_a197988.hexagon_lower_bound` · line 3405 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.hexagon_lower_bound {n : ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) :
  3 * n ≤ 2 * {F ∈ OMA.S_oeis_a197988.inside M | F.card = 6}.card + 4
```

- `OMA.S_oeis_a197988.interior_vertices_count` · line 3411 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.interior_vertices_count {n : ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) :
  (OMA.S_oeis_a197988.interiorVertices M).card + 3 * n = 2 * {F ∈ OMA.S_oeis_a197988.inside M | F.card = 6}.card + 4
```

- `OMA.S_oeis_a197988.zero_hexagons_iff_first` · line 3418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.zero_hexagons_iff_first {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) :
  {F ∈ OMA.S_oeis_a197988.inside M | F.card = 6}.card = 0 ↔ n = 1
```

- `OMA.S_oeis_a197988.reflectionPairs_early` · line 3444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.reflectionPairs_early {n h : ℕ} (hh : h < n) (he : 3 * h < n) :
  (OMA.S_oeis_a197988.reflectionPairs n h).card = 2 * h + 1
```

- `OMA.S_oeis_a197988.reflectionPairs_late` · line 3452 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.reflectionPairs_late {n h : ℕ} (hh : h < n) (he : n ≤ 3 * h) :
  (OMA.S_oeis_a197988.reflectionPairs n h).card = n - h - if (n + h) % 2 = 0 then 1 else 0
```

- `OMA.S_oeis_a197988.firstReflectionCount_early` · line 3466 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.firstReflectionCount_early {n h : ℕ} (hh : h < n) (he : 3 * h < n) :
  OMA.S_oeis_a197988.firstReflectionCount n h = 2 * h + 1 + if (n + h) % 2 = 0 then n + h else 0
```

- `OMA.S_oeis_a197988.firstReflectionCount_late` · line 3472 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.firstReflectionCount_late {n h : ℕ} (hh : h < n) (he : n ≤ 3 * h) :
  OMA.S_oeis_a197988.firstReflectionCount n h = n - h + if (n + h) % 2 = 0 then 2 * (n - h - 1) else 0
```

- `OMA.S_oeis_a197988.sum_odds_range` · line 3480 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sum_odds_range (k : ℕ) : ∑ h ∈ Finset.range k, (2 * h + 1) = k ^ 2
```

- `OMA.S_oeis_a197988.even_prefix_sum` · line 3485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.even_prefix_sum (m : ℕ) :
  (∑ i ∈ Finset.range m, if i % 2 = 0 then i else 0) = (m - 1) / 2 * ((m - 1) / 2 + 1)
```

- `OMA.S_oeis_a197988.descending_sum` · line 3503 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.descending_sum (m : ℕ) : 2 * ∑ h ∈ Finset.range m, (m - h) = m * (m + 1)
```

- `OMA.S_oeis_a197988.even_descending_sum` · line 3516 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.even_descending_sum (m : ℕ) :
  (∑ h ∈ Finset.range m, if (m - h) % 2 = 0 then 2 * (m - h - 1) else 0) = 2 * (m / 2) ^ 2
```

- `OMA.S_oeis_a197988.allReflectionStrips_sum` · line 3541 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.allReflectionStrips_sum {n : ℕ} (hn : 0 < n) :
  have k := (n + 2) / 3;
  have L := n - k;
  have A := (n + k - 1) / 2;
  have B := (n - 1) / 2;
  2 * OMA.S_oeis_a197988.allReflectionStrips n + 2 * B * (B + 1) =
    2 * k ^ 2 + 2 * A * (A + 1) + L * (L + 1) + 4 * (L / 2) ^ 2
```

- `OMA.S_oeis_a197988.allReflectionStrips_closed` · line 3583 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.allReflectionStrips_closed (n : ℕ) :
  2 * OMA.S_oeis_a197988.allReflectionStrips n + 2 * (n / 3) = n * (n + 1) + 2 * (n / 2) ^ 2
```

- `OMA.S_oeis_a197988.allReflectionStrips_step` · line 3643 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.allReflectionStrips_step (n : ℕ) :
  OMA.S_oeis_a197988.allReflectionStrips (n + 1) =
    OMA.S_oeis_a197988.allReflectionStrips n + OMA.S_oeis_a197988.reflectionCount (n + 1)
```

- `OMA.S_oeis_a197988.reflectionCount_from_strip_rules` · line 3664 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.reflectionCount_from_strip_rules {n : ℕ} (hn : 0 < n) :
  OMA.S_oeis_a197988.allReflectionStrips n - OMA.S_oeis_a197988.allReflectionStrips (n - 1) =
    OMA.S_oeis_a197988.reflectionCount n
```

- `OMA.S_oeis_a197988.triangularCount_step` · line 3685 · verified · axioms `propext`

```lean
OMA.S_oeis_a197988.triangularCount_step (n : ℕ) :
  OMA.S_oeis_a197988.triangularCount (n + 1) = OMA.S_oeis_a197988.triangularCount n + n + 1
```

- `OMA.S_oeis_a197988.compositionCount_step` · line 3689 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.compositionCount_step (n : ℕ) :
  OMA.S_oeis_a197988.compositionCount (n + 1) =
    OMA.S_oeis_a197988.compositionCount n + 2 * OMA.S_oeis_a197988.triangularCount (n + 1)
```

- `OMA.S_oeis_a197988.tailTriangleCount_step` · line 3695 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.tailTriangleCount_step (n : ℕ) :
  OMA.S_oeis_a197988.tailTriangleCount (n + 3) =
    OMA.S_oeis_a197988.tailTriangleCount n + OMA.S_oeis_a197988.triangularCount (n + 3)
```

- `OMA.S_oeis_a197988.triangularSeries_step` · line 3710 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.triangularSeries_step :
  OMA.S_oeis_a197988.triangularSeries * (1 - PowerSeries.X) = OMA.S_oeis_a197988.linearSeries
```

- `OMA.S_oeis_a197988.triangularSeries_gf` · line 3724 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.triangularSeries_gf : OMA.S_oeis_a197988.triangularSeries * (1 - PowerSeries.X) ^ 3 = PowerSeries.X
```

- `OMA.S_oeis_a197988.compositionSeries_step` · line 3729 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.compositionSeries_step :
  OMA.S_oeis_a197988.compositionSeries * (1 - PowerSeries.X) = 2 * OMA.S_oeis_a197988.triangularSeries
```

- `OMA.S_oeis_a197988.compositionSeries_gf` · line 3745 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.compositionSeries_gf :
  OMA.S_oeis_a197988.compositionSeries * (1 - PowerSeries.X) ^ 4 = 2 * PowerSeries.X
```

- `OMA.S_oeis_a197988.tailTriangleSeries_step` · line 3750 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.tailTriangleSeries_step :
  OMA.S_oeis_a197988.tailTriangleSeries * (1 - PowerSeries.X ^ 3) = OMA.S_oeis_a197988.triangularSeries
```

- `OMA.S_oeis_a197988.tailTriangleSeries_gf` · line 3762 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.tailTriangleSeries_gf :
  OMA.S_oeis_a197988.tailTriangleSeries * ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
    PowerSeries.X
```

- `OMA.S_oeis_a197988.markedSeries_from_strip_sums` · line 3768 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.markedSeries_from_strip_sums :
  OMA.S_oeis_a197988.markedSeries +
      (1 + 2 * PowerSeries.X + 2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4) * OMA.S_oeis_a197988.tailTriangleSeries =
    (1 + PowerSeries.X + PowerSeries.X ^ 2) * OMA.S_oeis_a197988.compositionSeries
```

- `OMA.S_oeis_a197988.coeff_tailTriangle_shift` · line 3788 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.coeff_tailTriangle_shift (n k : ℕ) :
  (PowerSeries.coeff n) (OMA.S_oeis_a197988.tailTriangleSeries * PowerSeries.X ^ k) =
    ↑(OMA.S_oeis_a197988.tailTriangleCount (n - k))
```

- `OMA.S_oeis_a197988.coeff_composition_shift` · line 3796 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.coeff_composition_shift (n k : ℕ) :
  (PowerSeries.coeff n) (OMA.S_oeis_a197988.compositionSeries * PowerSeries.X ^ k) =
    ↑(OMA.S_oeis_a197988.compositionCount (n - k))
```

- `OMA.S_oeis_a197988.markedCount_from_strip_sums` · line 3804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.markedCount_from_strip_sums (n : ℕ) :
  OMA.S_oeis_a197988.markedCount n + OMA.S_oeis_a197988.tailTriangleCount n +
          2 * OMA.S_oeis_a197988.tailTriangleCount (n - 1) +
        2 * OMA.S_oeis_a197988.tailTriangleCount (n - 3) +
      OMA.S_oeis_a197988.tailTriangleCount (n - 4) =
    OMA.S_oeis_a197988.compositionCount n + OMA.S_oeis_a197988.compositionCount (n - 1) +
      OMA.S_oeis_a197988.compositionCount (n - 2)
```

- `OMA.S_oeis_a197988.weighted_pair_line_count` · line 3819 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.weighted_pair_line_count (m : ℕ) :
  {k ∈ Finset.range (m + 1) | 0 < k ∧ 2 * k ≤ m}.card + {k ∈ Finset.range (m + 1) | 2 * k < m}.card = m
```

- `OMA.S_oeis_a197988.rectangle_coordinates` · line 3833 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.rectangle_coordinates (N A B k l : ℕ) (hAB : A + B = 3 * N) :
  2 * k + l ≤ A ∧ k + 2 * l ≤ B ∧ (2 * k + l) % 3 = A % 3 ↔ ∃! t, k + l + t.1 + t.2 = N ∧ 2 * k + l + 3 * t.1 = A
```

- `OMA.S_oeis_a197988.reverse_turn_inverse` · line 3855 · verified · axioms `Quot.sound`

```lean
OMA.S_oeis_a197988.reverse_turn_inverse {M N : OMA.S_oeis_a197988.MapData} (e : Fin M.size ≃ Fin N.size)
  (ht : ∀ (d : Fin M.size), e (M.turn d) = (Equiv.symm N.turn) (e d)) (d : Fin M.size) :
  e ((Equiv.symm M.turn) d) = N.turn (e d)
```

- `OMA.S_oeis_a197988.reverse_face_map` · line 3862 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.reverse_face_map {M N : OMA.S_oeis_a197988.MapData} {word : List ℕ}
  (hN : OMA.S_oeis_a197988.IsPatch word N) (e : Fin M.size ≃ Fin N.size)
  (hf : ∀ (d : Fin M.size), e (M.flip d) = N.flip (e d))
  (ht : ∀ (d : Fin M.size), e (M.turn d) = (Equiv.symm N.turn) (e d)) (d : Fin M.size) :
  N.flip (e ((OMA.S_oeis_a197988.face M) d)) = (Equiv.symm (OMA.S_oeis_a197988.face N)) (N.flip (e d))
```

- `OMA.S_oeis_a197988.isomorphic_refl` · line 3898 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.isomorphic_refl (M : OMA.S_oeis_a197988.MapData) : OMA.S_oeis_a197988.Isomorphic M M
```

- `OMA.S_oeis_a197988.isomorphic_symm` · line 3901 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.isomorphic_symm {word : List ℕ} {M N : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) (h : OMA.S_oeis_a197988.Isomorphic M N) : OMA.S_oeis_a197988.Isomorphic N M
```

- `OMA.S_oeis_a197988.isomorphic_trans` · line 3907 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.isomorphic_trans {word : List ℕ} {M N P : OMA.S_oeis_a197988.MapData}
  (hP : OMA.S_oeis_a197988.IsPatch word P) (hMN : OMA.S_oeis_a197988.Isomorphic M N)
  (hNP : OMA.S_oeis_a197988.Isomorphic N P) : OMA.S_oeis_a197988.Isomorphic M P
```

- `OMA.S_oeis_a197988.patch_isomorphic_equivalence` · line 3945 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.patch_isomorphic_equivalence (word : List ℕ) :
  Equivalence fun M N => OMA.S_oeis_a197988.Isomorphic ↑M ↑N
```

- `OMA.S_oeis_a197988.class_eq_iff_isomorphic` · line 3950 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.class_eq_iff_isomorphic {word : List ℕ} (M N : { M // OMA.S_oeis_a197988.IsPatch word M }) :
  Quot.mk (fun P Q => OMA.S_oeis_a197988.Isomorphic ↑P ↑Q) M =
      Quot.mk (fun P Q => OMA.S_oeis_a197988.Isomorphic ↑P ↑Q) N ↔
    OMA.S_oeis_a197988.Isomorphic ↑M ↑N
```

- `OMA.S_oeis_a197988.direct_aut_count_one_or_three` · line 4013 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.direct_aut_count_one_or_three {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) :
  Nat.card (OMA.S_oeis_a197988.RimDirectIsomorphism M M) = 1 ∨
    Nat.card (OMA.S_oeis_a197988.RimDirectIsomorphism M M) = 3
```

- `OMA.S_oeis_a197988.reverse_aut_count_if_nonempty` · line 4074 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.reverse_aut_count_if_nonempty {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) (f : OMA.S_oeis_a197988.RimReverseIsomorphism M M) :
  Nat.card (OMA.S_oeis_a197988.RimReverseIsomorphism M M) = Nat.card (OMA.S_oeis_a197988.RimDirectIsomorphism M M)
```

- `OMA.S_oeis_a197988.signed_aut_count_cases` · line 4091 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.signed_aut_count_cases {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) :
  have c := Nat.card (OMA.S_oeis_a197988.RimDirectIsomorphism M M ⊕ OMA.S_oeis_a197988.RimReverseIsomorphism M M);
  c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 6
```

- `OMA.S_oeis_a197988.automorphism_profile_cases` · line 4109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.automorphism_profile_cases {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) :
  have d := Nat.card (OMA.S_oeis_a197988.RimDirectIsomorphism M M);
  have r := Nat.card (OMA.S_oeis_a197988.RimReverseIsomorphism M M);
  d = 1 ∧ r = 0 ∨ d = 1 ∧ r = 1 ∨ d = 3 ∧ r = 0 ∨ d = 3 ∧ r = 3
```

- `OMA.S_oeis_a197988.automorphism_weight_balance` · line 4125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.automorphism_weight_balance {n : ℕ} {M : OMA.S_oeis_a197988.MapData} (hn : 0 < n)
  (hM : OMA.S_oeis_a197988.IsPatch (OMA.S_oeis_a197988.boundary n) M) :
  have d := Nat.card (OMA.S_oeis_a197988.RimDirectIsomorphism M M);
  have r := Nat.card (OMA.S_oeis_a197988.RimReverseIsomorphism M M);
  6 / (d + r) + 3 * (2 * r / (d + r)) + 2 * (3 * (d - 1) / (d + r)) = 6
```

- `OMA.S_oeis_a197988.class_weight_balance` · line 4170 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.class_weight_balance {n : ℕ} (hn : 0 < n)
  (c : OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n)) :
  OMA.S_oeis_a197988.markedWeight n c + 3 * OMA.S_oeis_a197988.reflectionWeight n c +
      2 * OMA.S_oeis_a197988.rotationWeight n c =
    6
```

- `OMA.S_oeis_a197988.weighted_class_count` · line 4174 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.weighted_class_count {n : ℕ} (hn : 0 < n)
  [Finite (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n))] :
  6 * Nat.card (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n)) =
    OMA.S_oeis_a197988.weightedMarkedTotal n + 3 * OMA.S_oeis_a197988.weightedReflectionTotal n +
      2 * OMA.S_oeis_a197988.weightedRotationTotal n
```

- `OMA.S_oeis_a197988.main_of_symmetry_sums` · line 4185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.main_of_symmetry_sums
  (hfinite : ∀ (n : ℕ), 0 < n → Finite (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n)))
  (hm : ∀ (n : ℕ) (hn : 0 < n), OMA.S_oeis_a197988.weightedMarkedTotal n = OMA.S_oeis_a197988.markedCount n)
  (hr : ∀ (n : ℕ) (hn : 0 < n), OMA.S_oeis_a197988.weightedReflectionTotal n = OMA.S_oeis_a197988.reflectionCount n)
  (hz : ∀ (n : ℕ) (hn : 0 < n), OMA.S_oeis_a197988.weightedRotationTotal n = n) :
  (∀ (n : ℕ), 0 < n → Finite (OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n))) ∧
    OMA.S_oeis_a197988.series *
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      (PowerSeries.X ^ 7 + PowerSeries.X ^ 5 + PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 3 + 2 * PowerSeries.X + 1) *
        PowerSeries.X
```

- `OMA.S_oeis_a197988.boundary_curvature` · line 4210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.boundary_curvature (p : ℕ) (word : List ℕ) (M : OMA.S_oeis_a197988.MapData)
  (hflip : ∀ (d : Fin M.size), M.flip (M.flip d) = d ∧ M.flip d ≠ d)
  (heuler :
    (OMA.S_oeis_a197988.orbits M.turn).card + (OMA.S_oeis_a197988.orbits (OMA.S_oeis_a197988.face M)).card =
      M.size / 2 + 2)
  (hsimple : ∀ (d e : Fin M.size), (OMA.S_oeis_a197988.face M).SameCycle d e → M.turn.SameCycle d e → d = e)
  (hdegree :
    ∀ (d : Fin M.size),
      OMA.S_oeis_a197988.degree M d = 3 ∨
        OMA.S_oeis_a197988.degree M d = 2 ∧ ∃ e ∈ OMA.S_oeis_a197988.outside M, M.turn.SameCycle d e)
  (hfaces : ∀ F ∈ OMA.S_oeis_a197988.inside M, F.card = 5 ∨ F.card = 6)
  (hpent : {F ∈ OMA.S_oeis_a197988.inside M | F.card = 5}.card = p) (d : Fin M.size)
  (hd : d ∈ OMA.S_oeis_a197988.outside M)
  (hword : OMA.S_oeis_a197988.boundaryWord M d = word ∨ OMA.S_oeis_a197988.boundaryWord M d = word.reverse) :
  2 * List.count 2 word + p = word.length + 6
```

- `OMA.S_oeis_a197988.side_degree_excess` · line 4258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.side_degree_excess (s : ℕ) :
  2 * List.count 2 (OMA.S_oeis_a197988.side s) = (OMA.S_oeis_a197988.side s).length + 1
```

- `OMA.S_oeis_a197988.sides_degree_excess` · line 4262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.sides_degree_excess (ss : List ℕ) :
  2 * List.count 2 (List.flatMap OMA.S_oeis_a197988.side ss) =
    (List.flatMap OMA.S_oeis_a197988.side ss).length + ss.length
```

- `OMA.S_oeis_a197988.pentagons_plus_sides` · line 4271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.pentagons_plus_sides (p : ℕ) (ss : List ℕ)
  (h :
    2 * List.count 2 (List.flatMap OMA.S_oeis_a197988.side ss) + p =
      (List.flatMap OMA.S_oeis_a197988.side ss).length + 6) :
  p + ss.length = 6
```

- `OMA.S_oeis_a197988.involutive_odd_fixed` · line 4285 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.involutive_odd_fixed.{u_1} {A : Type u_1} [Fintype A] (p : Equiv.Perm A)
  (hi : Function.Involutive ⇑p) (hc : Odd (Fintype.card A)) : ∃ a, p a = a
```

- `OMA.S_oeis_a197988.reversing_odd_cycle_fixed_unique` · line 4295 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.reversing_odd_cycle_fixed_unique.{u_1} {A : Type u_1} [Fintype A] [DecidableEq A]
  (p q : Equiv.Perm A) (S : Finset A) (hp : p.IsCycleOn ↑S) (hq : Function.Involutive ⇑q)
  (hcomm : ∀ (a : A), q (p a) = (Equiv.symm p) (q a)) (hmap : ∀ a ∈ S, q a ∈ S) (hodd : Odd S.card) : ∃! a, q ↑a = ↑a
```

- `OMA.S_oeis_a197988.reflection_pentagon_unique_axis_dart` · line 4330 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a197988.reflection_pentagon_unique_axis_dart {word : List ℕ} {M : OMA.S_oeis_a197988.MapData}
  (hM : OMA.S_oeis_a197988.IsPatch word M) (f : OMA.S_oeis_a197988.RimReverseIsomorphism M M) {F : Finset (Fin M.size)}
  (hF : F ∈ OMA.S_oeis_a197988.inside M) (h5 : F.card = 5) (hfix : Finset.image (⇑f.onFaces) F = F) :
  ∃! d, f.onFaces ↑d = ↑d
```

## Beaten and unfiled work

- [`oeis-a197988.lean`](unfiled/oeis-a197988.lean) · unfiled · Proof attempt for A197988: Number of isomorphism classes of nanocones with 3 pentagons and a symmetric boundary of length n. · `type_of% @OMA.S_oeis_a197988.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
