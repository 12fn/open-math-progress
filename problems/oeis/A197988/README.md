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

**Lean files.** [`Arithmetic.lean`](lean/unverified/Arithmetic.lean), [`AutomorphismCounts.lean`](lean/unverified/AutomorphismCounts.lean), [`AxiomAudit.lean`](lean/unverified/AxiomAudit.lean), [`Basic.lean`](lean/unverified/Basic.lean), [`BoundaryAudit.lean`](lean/unverified/BoundaryAudit.lean), [`BreakEdges.lean`](lean/unverified/BreakEdges.lean), [`BreakProbe.lean`](lean/unverified/BreakProbe.lean), [`CanonicalOne.lean`](lean/unverified/CanonicalOne.lean), [`Checks.lean`](lean/unverified/Checks.lean), [`CubeModel.lean`](lean/unverified/CubeModel.lean), [`FirstBoundary.lean`](lean/unverified/FirstBoundary.lean), [`GeneralCurvature.lean`](lean/unverified/GeneralCurvature.lean), [`InteriorCounts.lean`](lean/unverified/InteriorCounts.lean), [`IsomorphismEquivalence.lean`](lean/unverified/IsomorphismEquivalence.lean), [`LemmaIndexCheck.lean`](lean/unverified/LemmaIndexCheck.lean), [`LocalGeometry.lean`](lean/unverified/LocalGeometry.lean), [`MarkedStrips.lean`](lean/unverified/MarkedStrips.lean), [`ModuleAxiomAudit.lean`](lean/unverified/ModuleAxiomAudit.lean), [`ModuleIndexCheck.lean`](lean/unverified/ModuleIndexCheck.lean), [`MoreChecks.lean`](lean/unverified/MoreChecks.lean), [`Morphisms.lean`](lean/unverified/Morphisms.lean), [`NanoconeOrbits-external.lean`](lean/unverified/NanoconeOrbits-external.lean), [`NoZero.lean`](lean/unverified/NoZero.lean), [`OrbitCertificate.lean`](lean/unverified/OrbitCertificate.lean), [`PentagonInvariant.lean`](lean/unverified/PentagonInvariant.lean), [`ProbeFlip.lean`](lean/unverified/ProbeFlip.lean), [`ProbeFlipArray.lean`](lean/unverified/ProbeFlipArray.lean), [`ProbeSimple.lean`](lean/unverified/ProbeSimple.lean), [`ProbeTwo.lean`](lean/unverified/ProbeTwo.lean), [`ProductProbe.lean`](lean/unverified/ProductProbe.lean), [`QuasiPolynomial.lean`](lean/unverified/QuasiPolynomial.lean), [`Reach.lean`](lean/unverified/Reach.lean), [`ReflectionAxis.lean`](lean/unverified/ReflectionAxis.lean), [`ReflectionFace.lean`](lean/unverified/ReflectionFace.lean), [`ReflectionPentagons.lean`](lean/unverified/ReflectionPentagons.lean), [`ReflectionSquare.lean`](lean/unverified/ReflectionSquare.lean), [`ReflectionStrips.lean`](lean/unverified/ReflectionStrips.lean), [`Reflections.lean`](lean/unverified/Reflections.lean), [`RimRotation.lean`](lean/unverified/RimRotation.lean), [`RimSymmetry.lean`](lean/unverified/RimSymmetry.lean), [`RootRigidity.lean`](lean/unverified/RootRigidity.lean), [`Sample.lean`](lean/unverified/Sample.lean), [`SmallCounts.lean`](lean/unverified/SmallCounts.lean), [`Structural.lean`](lean/unverified/Structural.lean), [`SymmetryProbe.lean`](lean/unverified/SymmetryProbe.lean), [`Two0.lean`](lean/unverified/Two0.lean), [`Two0Data.lean`](lean/unverified/Two0Data.lean), [`Two0Wrap.lean`](lean/unverified/Two0Wrap.lean), [`Two1.lean`](lean/unverified/Two1.lean), [`Two1Data.lean`](lean/unverified/Two1Data.lean), [`Two2.lean`](lean/unverified/Two2.lean), [`Two2Data.lean`](lean/unverified/Two2Data.lean), [`TwoProbe.lean`](lean/unverified/TwoProbe.lean), [`WalkInvariant.lean`](lean/unverified/WalkInvariant.lean), [`WeightedReduction.lean`](lean/unverified/WeightedReduction.lean), [`Salvage.lean`](lean/unverified/Salvage.lean)

## Lemma index

### [`Arithmetic.lean`](lean/unverified/Arithmetic.lean)

**unverified (not standalone, imports `Basic.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Basic'

- `linearSeries_gf` · line 11 · unverified · axioms unavailable

```lean
lemma linearSeries_gf : linearSeries * (1-X)^2 = X
```

- `cubicSeries_gf` · line 25 · unverified · axioms unavailable

```lean
lemma cubicSeries_gf : cubicSeries * (1-X)^4 = X + 4*X^2 + X^3
```

- `epsilonSeries_gf` · line 43 · unverified · axioms unavailable

```lean
lemma epsilonSeries_gf : epsilonSeries * (1-X^3) = X-X^2
```

- `evenSeries_gf` · line 58 · unverified · axioms unavailable

```lean
lemma evenSeries_gf : evenSeries * (1-X^2)^2 = X^2+X^4
```

- `multiplesSeries_gf` · line 68 · unverified · axioms unavailable

```lean
lemma multiplesSeries_gf : multiplesSeries * (1-X^3) = X^3
```

- `markedSeries_gf` · line 82 · unverified · axioms unavailable

```lean
lemma markedSeries_gf : markedSeries * ((1-X)^4*(1+X+X^2)) =
    X*(X^4+2*X^3+6*X^2+2*X+1)
```

- `reflectionSeries_gf` · line 102 · unverified · axioms unavailable

```lean
lemma reflectionSeries_gf : reflectionSeries * ((1-X)^2*(1+X)^2*(1+X+X^2)) =
    X*(2*X^5+3*X^4+4*X^3+4*X^2+4*X+1)
```

- `target_gf_of_explicit_fixed_counts` · line 111 · unverified · axioms unavailable

```lean
lemma target_gf_of_explicit_fixed_counts (S : PowerSeries ℚ)
    (h : 6*S = markedSeries+3*reflectionSeries+2*linearSeries) :
    S*((1-X)^4*(1+X)^2*(1+X+X^2)) =
      (X^7+X^5+X^4+2*X^3+2*X+1)*X
```

- `coeff_markedSeries` · line 131 · unverified · axioms unavailable

```lean
lemma coeff_markedSeries (n : ℕ) : coeff n markedSeries = (markedCount n : ℚ)
```

- `coeff_reflectionSeries` · line 145 · unverified · axioms unavailable

```lean
lemma coeff_reflectionSeries (n : ℕ) : coeff n reflectionSeries = (reflectionCount n : ℚ)
```

- `coeff_nat_mul` · line 153 · unverified · axioms unavailable

```lean
lemma coeff_nat_mul (c n : ℕ) (S : PowerSeries ℚ) :
    coeff n ((c:PowerSeries ℚ)*S) = (c:ℚ)*coeff n S
```

- `main_of_integer_counts` · line 157 · unverified · axioms unavailable

```lean
lemma main_of_integer_counts
    (hc : ∀ n : ℕ, 0<n → 6*Nat.card (Classes (boundary n)) =
      markedCount n + 3*reflectionCount n + 2*n) :
    (∀ n : ℕ, 0<n → Finite (Classes (boundary n))) ∧
      series*((1-X)^4*(1+X)^2*(1+X+X^2)) =
        (X^7+X^5+X^4+2*X^3+2*X+1)*X
```

- `explicit_fixed_counts_of_target_gf` · line 179 · unverified · axioms unavailable

```lean
lemma explicit_fixed_counts_of_target_gf (S : PowerSeries ℚ)
    (h : S*((1-X)^4*(1+X)^2*(1+X+X^2)) =
      (X^7+X^5+X^4+2*X^3+2*X+1)*X) :
    6*S = markedSeries+3*reflectionSeries+2*linearSeries
```

- `integer_counts_of_target_gf` · line 194 · unverified · axioms unavailable

```lean
lemma integer_counts_of_target_gf
    (h : series*((1-X)^4*(1+X)^2*(1+X+X^2)) =
      (X^7+X^5+X^4+2*X^3+2*X+1)*X) :
    ∀ n : ℕ, 0<n → 6*Nat.card (Classes (boundary n)) =
      markedCount n + 3*reflectionCount n + 2*n
```

- `main_iff_integer_counts` · line 206 · unverified · axioms unavailable

```lean
lemma main_iff_integer_counts :
    ((∀ n : ℕ, 0<n → Finite (Classes (boundary n))) ∧
      series*((1-X)^4*(1+X)^2*(1+X+X^2)) =
        (X^7+X^5+X^4+2*X^3+2*X+1)*X) ↔
    (∀ n : ℕ, 0<n → 6*Nat.card (Classes (boundary n)) =
      markedCount n + 3*reflectionCount n + 2*n)
```

### [`AutomorphismCounts.lean`](lean/unverified/AutomorphismCounts.lean)

**unverified (not standalone, imports `IsomorphismEquivalence.lean`, `ReflectionSquare.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'IsomorphismEquivalence'

- `direct_aut_count_one_or_three` · line 57 · unverified · axioms unavailable

```lean
lemma direct_aut_count_one_or_three {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) :
    Nat.card (RimDirectIsomorphism M M)=1 ∨ Nat.card (RimDirectIsomorphism M M)=3
```

- `reverse_aut_count_if_nonempty` · line 118 · unverified · axioms unavailable

```lean
lemma reverse_aut_count_if_nonempty {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    (f : RimReverseIsomorphism M M) :
    Nat.card (RimReverseIsomorphism M M)=Nat.card (RimDirectIsomorphism M M)
```

- `signed_aut_count_cases` · line 135 · unverified · axioms unavailable

```lean
lemma signed_aut_count_cases {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) :
    let c
```

- `automorphism_profile_cases` · line 153 · unverified · axioms unavailable

```lean
lemma automorphism_profile_cases {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) :
    let d
```

- `automorphism_weight_balance` · line 169 · unverified · axioms unavailable

```lean
lemma automorphism_weight_balance {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) :
    let d
```

### [`AxiomAudit.lean`](lean/unverified/AxiomAudit.lean)

**unverified (not standalone, imports `salvage.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'salvage'

No named theorems or lemmas found.

### [`Basic.lean`](lean/unverified/Basic.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.

### [`BoundaryAudit.lean`](lean/unverified/BoundaryAudit.lean)

**unverified (not standalone, imports `Basic.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Basic'

- `mem_orbit` · line 6 · unverified · axioms unavailable

```lean
@[simp] lemma mem_orbit {k : ℕ} {r : Equiv.Perm (Fin k)} {d e : Fin k} :
    e ∈ orbit r d ↔ r.SameCycle d e
```

- `orbit_eq_iff` · line 11 · unverified · axioms unavailable

```lean
lemma orbit_eq_iff {k : ℕ} {r : Equiv.Perm (Fin k)} {d e : Fin k} :
    orbit r d = orbit r e ↔ r.SameCycle d e
```

- `orbit_mem_orbits` · line 23 · unverified · axioms unavailable

```lean
lemma orbit_mem_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
    orbit r d ∈ orbits r
```

- `sum_card_orbits` · line 29 · unverified · axioms unavailable

```lean
lemma sum_card_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) :
    ∑ S ∈ orbits r, S.card = k
```

- `isCycleOn_orbit` · line 47 · unverified · axioms unavailable

```lean
lemma isCycleOn_orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
    r.IsCycleOn (orbit r d : Set (Fin k))
```

- `count_boundaryWord` · line 54 · unverified · axioms unavailable

```lean
lemma count_boundaryWord (M : MapData) (d : Fin M.size) (hd : d ∈ outside M) :
    (boundaryWord M d).count 2 = ((outside M).filter (fun e => degree M e = 2)).card
```

- `count_degreeTwo` · line 83 · unverified · axioms unavailable

```lean
lemma count_degreeTwo (M : MapData)
    (hsimple : ∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e)
    (hboundary : ∀ d, degree M d = 2 → ∃ e ∈ outside M, M.turn.SameCycle d e) :
    ((outside M).filter (fun d => degree M d = 2)).card =
      ((orbits M.turn).filter (fun V => V.card = 2)).card
```

- `sum_card_add_filter` · line 104 · unverified · axioms unavailable

```lean
lemma sum_card_add_filter {k : ℕ} (S : Finset (Finset (Fin k))) (a : ℕ)
    (h : ∀ F ∈ S, F.card = a ∨ F.card = a + 1) :
    (∑ F ∈ S, F.card) + (S.filter (fun F => F.card = a)).card = (a + 1) * S.card
```

- `patch_boundary_count` · line 120 · unverified · axioms unavailable

```lean
lemma patch_boundary_count (word : List ℕ) (M : MapData) (h : IsPatch word M) :
    2 * word.count 2 = word.length + 3
```

### [`BreakEdges.lean`](lean/unverified/BreakEdges.lean)

**unverified (not standalone, imports `BoundaryAudit.lean`, `RootRigidity.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RootRigidity'

- `boundaryWord_next` · line 11 · unverified · axioms unavailable

```lean
lemma boundaryWord_next {M : MapData} {d : Fin M.size} (hd : d ∈ outside M) :
    boundaryWord M (face M d) = (boundaryWord M d).rotate 1
```

- `pairTwos_boundaryWord` · line 24 · unverified · axioms unavailable

```lean
lemma pairTwos_boundaryWord {M : MapData} {d : Fin M.size} (hd : d ∈ outside M) :
    pairTwos (boundaryWord M d) = (breaks M).card
```

- `zip_count_path` · line 63 · unverified · axioms unavailable

```lean
lemma zip_count_path (a b : ℕ) (w : List ℕ) :
    ((a::w).zip (w++[b])).count (2,2)=pathTwos a (w++[b])
```

- `pairTwos_cons` · line 72 · unverified · axioms unavailable

```lean
lemma pairTwos_cons (a : ℕ) (w : List ℕ) :
    pairTwos (a::w)=pathTwos a (w++[a])
```

- `pathTwos_23` · line 76 · unverified · axioms unavailable

```lean
lemma pathTwos_23 (a n : ℕ) (w : List ℕ) :
    pathTwos a ((List.replicate n [2,3]).flatten++w) =
    if n=0 then pathTwos a w else (if a=2 then 1 else 0)+pathTwos 3 w
```

- `pathTwos_32` · line 87 · unverified · axioms unavailable

```lean
lemma pathTwos_32 (a n : ℕ) (w : List ℕ) :
    pathTwos a ((List.replicate n [3,2]).flatten++w) =
    if n=0 then pathTwos a w else pathTwos 2 w
```

- `pairTwos_boundary` · line 98 · unverified · axioms unavailable

```lean
lemma pairTwos_boundary (n : ℕ) (hn : 0<n) : pairTwos (boundary n)=3
```

- `pairTwos_boundary_reverse` · line 108 · unverified · axioms unavailable

```lean
lemma pairTwos_boundary_reverse (n : ℕ) (hn : 0<n) : pairTwos ((boundary n).reverse)=3
```

- `card_breaks` · line 116 · unverified · axioms unavailable

```lean
lemma card_breaks {n : ℕ} {M : MapData} (hn : 0<n) (hM : IsPatch (boundary n) M) :
    (breaks M).card=3
```

### [`BreakProbe.lean`](lean/unverified/BreakProbe.lean)

**unverified (not standalone, imports `Basic.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Basic'

No named theorems or lemmas found.

### [`CanonicalOne.lean`](lean/unverified/CanonicalOne.lean)

**unverified (not standalone, imports `FirstBoundary.lean`, `Sample.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FirstBoundary'

- `inward_turn` · line 29 · unverified · axioms unavailable

```lean
lemma inward_turn (hM : IsPatch (boundary 1) M) (i : Fin 3) :
    M.turn (B.inward i)=B.inward (i+1)
```

- `canonicalMap_turn` · line 35 · unverified · axioms unavailable

```lean
lemma canonicalMap_turn (hM : IsPatch (boundary 1) M) :
    ∀ d, B.canonicalMap (CanonicalOne.map.turn d)=M.turn (B.canonicalMap d)
```

- `canonicalMap_flip` · line 88 · unverified · axioms unavailable

```lean
lemma canonicalMap_flip (hM : IsPatch (boundary 1) M) :
    ∀ d, B.canonicalMap (CanonicalOne.map.flip d)=M.flip (B.canonicalMap d)
```

- `canonicalMap_surjective` · line 162 · unverified · axioms unavailable

```lean
lemma canonicalMap_surjective (hM : IsPatch (boundary 1) M) : Function.Surjective B.canonicalMap
```

- `size_eq_twenty_four` · line 166 · unverified · axioms unavailable

```lean
lemma size_eq_twenty_four (hM : IsPatch (boundary 1) M) : M.size=24
```

- `canonicalMap_bijective` · line 172 · unverified · axioms unavailable

```lean
lemma canonicalMap_bijective (hM : IsPatch (boundary 1) M) : Function.Bijective B.canonicalMap
```

- `size_first_patch` · line 182 · unverified · axioms unavailable

```lean
lemma size_first_patch {M : MapData} (hM : IsPatch (boundary 1) M) : M.size=24
```

- `finite_classes_one` · line 186 · unverified · axioms unavailable

```lean
lemma finite_classes_one : Finite (Classes (boundary 1))
```

- `first_patches_isomorphic` · line 189 · unverified · axioms unavailable

```lean
lemma first_patches_isomorphic {M N : MapData}
    (hM : IsPatch (boundary 1) M) (hN : IsPatch (boundary 1) N) : Isomorphic M N
```

- `classes_one_subsingleton` · line 222 · unverified · axioms unavailable

```lean
lemma classes_one_subsingleton : Subsingleton (Classes (boundary 1))
```

- `card_classes_one` · line 230 · unverified · axioms unavailable

```lean
lemma card_classes_one : Nat.card (Classes (boundary 1))=1
```

### [`Checks.lean`](lean/unverified/Checks.lean)

**unverified (not standalone, imports `Basic.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Basic'

No named theorems or lemmas found.

### [`CubeModel.lean`](lean/unverified/CubeModel.lean)

**unverified (not standalone, imports `Arithmetic.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Arithmetic'

- `residue_three` · line 9 · unverified · axioms unavailable

```lean
lemma residue_three (t : ℕ) : residueLine 3 t=1
```

- `residueLine_add_three` · line 14 · unverified · axioms unavailable

```lean
lemma residueLine_add_three (n t : ℕ) : residueLine (n+3) t=residueLine n t+1
```

- `three_residueLines` · line 20 · unverified · axioms unavailable

```lean
lemma three_residueLines (n t : ℕ) : (∑ b ∈ Finset.range 3, residueLine n (t+b))=n
```

- `residuePlane_add_three` · line 28 · unverified · axioms unavailable

```lean
lemma residuePlane_add_three (n t : ℕ) : residuePlane (n+3) t=residuePlane n t+2*n+3
```

- `three_residuePlanes` · line 39 · unverified · axioms unavailable

```lean
lemma three_residuePlanes (n t : ℕ) : (∑ a ∈ Finset.range 3, residuePlane n (t+a))=n^2
```

- `excludedCube_add_three` · line 47 · unverified · axioms unavailable

```lean
lemma excludedCube_add_three (n : ℕ) :
    excludedCube (n+3)=excludedCube n+3*n^2+9*n+9
```

- `markedCount_add_three` · line 57 · unverified · axioms unavailable

```lean
lemma markedCount_add_three (n : ℕ) :
    markedCount (n+3)=markedCount n+6*n^2+18*n+18
```

- `excludedCube_add_markedCount` · line 65 · unverified · axioms unavailable

```lean
lemma excludedCube_add_markedCount (n : ℕ) : excludedCube n+markedCount n=n^3
```

- `card_excludedCube` · line 81 · unverified · axioms unavailable

```lean
lemma card_excludedCube (n : ℕ) :
    ((cubeBox n).filter (fun t => (t.1+t.2.1+t.2.2)%3=1)).card=excludedCube n
```

- `card_cubeModel` · line 90 · unverified · axioms unavailable

```lean
lemma card_cubeModel (n : ℕ) : (cubeModel n).card=markedCount n
```

- `cubeRotation_mem` · line 101 · unverified · axioms unavailable

```lean
lemma cubeRotation_mem {n : ℕ} {t : ℕ×ℕ×ℕ} (ht : t ∈ cubeModel n) :
    cubeRotation t ∈ cubeModel n
```

- `cubeRotation_cube` · line 109 · unverified · axioms unavailable

```lean
lemma cubeRotation_cube (t : ℕ×ℕ×ℕ) : cubeRotation (cubeRotation (cubeRotation t))=t
```

- `card_cubeRotation_fixed` · line 113 · unverified · axioms unavailable

```lean
lemma card_cubeRotation_fixed (n : ℕ) :
    ((cubeModel n).filter (fun t => cubeRotation t=t)).card=n
```

- `cube_naive_reflection_three` · line 137 · unverified · axioms unavailable

```lean
lemma cube_naive_reflection_three :
    ((cubeModel 3).filter (fun t => (t.1,t.2.2,t.2.1)=t)).card=6
```

- `true_reflection_formula_three` · line 140 · unverified · axioms unavailable

```lean
lemma true_reflection_formula_three : reflectionCount 3=2
```

### [`FirstBoundary.lean`](lean/unverified/FirstBoundary.lean)

**unverified (not standalone, imports `LocalGeometry.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LocalGeometry'

- `turn_not_outside` · line 5 · unverified · axioms unavailable

```lean
lemma turn_not_outside {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    {d : Fin M.size} (hd : d ∈ outside M) : M.turn d ∉ outside M
```

- `inverse_turn_not_outside` · line 15 · unverified · axioms unavailable

```lean
lemma inverse_turn_not_outside {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    {d : Fin M.size} (hd : d ∈ outside M) : M.turn.symm d ∉ outside M
```

- `inward_degree_three` · line 21 · unverified · axioms unavailable

```lean
lemma inward_degree_three {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    {d : Fin M.size} (hd : d ∈ outside M) (hdeg : degree M d=3) :
    degree M (M.flip (M.turn d))=3
```

- `exists_firstFrame` · line 47 · unverified · axioms unavailable

```lean
lemma exists_firstFrame {M : MapData} (hM : IsPatch (boundary 1) M) :
    Nonempty (FirstFrame M)
```

- `corner_mem` · line 135 · unverified · axioms unavailable

```lean
lemma corner_mem (i : Fin 3) : B.corner i ∈ outside M
```

- `corner_degree` · line 136 · unverified · axioms unavailable

```lean
lemma corner_degree (i : Fin 3) : degree M (B.corner i)=3
```

- `inward_degree` · line 141 · unverified · axioms unavailable

```lean
lemma inward_degree {word : List ℕ} (hM : IsPatch word M) (i : Fin 3) :
    degree M (B.inward i)=3
```

- `previous` · line 144 · unverified · axioms unavailable

```lean
lemma previous (i : Fin 9) : (face M).symm (B.x (i+1)) = B.x i
```

- `reverse_step` · line 148 · unverified · axioms unavailable

```lean
lemma reverse_step {word : List ℕ} (hM : IsPatch word M) (i : Fin 9) :
    face M (M.turn.symm (B.x (i+1))) = M.turn (B.x i)
```

- `arc` · line 152 · unverified · axioms unavailable

```lean
lemma arc {word : List ℕ} (hM : IsPatch word M) (i : Fin 3) :
    (face M^4) (B.inward (i+1)) = M.turn (B.corner i)
```

- `power_eq` · line 195 · unverified · axioms unavailable

```lean
lemma power_eq (k : ℕ) (hk : k<9) : (face M^k) (B.x 0)=B.x ⟨k,hk⟩
```

- `covers` · line 205 · unverified · axioms unavailable

```lean
lemma covers (hcard : (outside M).card=9) {d : Fin M.size} (hd : d ∈ outside M) :
    ∃ i, B.x i=d
```

- `flip_boundary` · line 213 · unverified · axioms unavailable

```lean
lemma flip_boundary (i : Fin 9) : M.flip (B.x i)=M.turn.symm (B.x (i+1))
```

- `reverse_samecycle` · line 217 · unverified · axioms unavailable

```lean
lemma reverse_samecycle {word : List ℕ} (hM : IsPatch word M) :
    ∀ j : Fin 9, ∃ i : Fin 3,
      (face M).SameCycle (M.turn.symm (B.x j)) (M.turn (B.corner i))
```

- `rim_supplies_pentagon` · line 265 · unverified · axioms unavailable

```lean
lemma rim_supplies_pentagon (hM : IsPatch (boundary 1) M) :
    ∃ i : Fin 3, (orbit (face M) (M.turn (B.corner i))).card=5
```

- `arc_alternatives` · line 279 · unverified · axioms unavailable

```lean
lemma arc_alternatives {word : List ℕ} (hM : IsPatch word M) (i : Fin 3) :
    M.turn (B.inward i)=B.inward (i+1) ∨
    M.turn (M.flip (M.turn (B.inward i)))=B.inward (i+1)
```

- `arc_pentagon` · line 300 · unverified · axioms unavailable

```lean
lemma arc_pentagon {word : List ℕ} (hM : IsPatch word M) (i : Fin 3)
    (hp : (orbit (face M) (M.turn (B.corner i))).card=5) :
    M.turn (B.inward i)=B.inward (i+1)
```

- `all_arcs_pentagonal` · line 311 · unverified · axioms unavailable

```lean
lemma all_arcs_pentagonal {word : List ℕ} (hM : IsPatch word M)
    (hp : ∃ i : Fin 3, M.turn (B.inward i)=B.inward (i+1)) :
    ∀ i : Fin 3, M.turn (B.inward i)=B.inward (i+1)
```

### [`GeneralCurvature.lean`](lean/unverified/GeneralCurvature.lean)

**unverified (not standalone, imports `BoundaryAudit.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BoundaryAudit'

- `boundary_curvature` · line 7 · unverified · axioms unavailable

```lean
lemma boundary_curvature (p : ℕ) (word : List ℕ) (M : MapData)
    (hflip : ∀ d, M.flip (M.flip d)=d ∧ M.flip d≠d)
    (heuler : (orbits M.turn).card+(orbits (face M)).card=M.size/2+2)
    (hsimple : ∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d=e)
    (hdegree : ∀ d, degree M d=3 ∨ (degree M d=2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e))
    (hfaces : ∀ F ∈ inside M, F.card=5 ∨ F.card=6)
    (hpent : ((inside M).filter (fun F => F.card=5)).card=p)
    (d : Fin M.size) (hd : d ∈ outside M)
    (hword : boundaryWord M d=word ∨ boundaryWord M d=word.reverse) :
    2*word.count 2+p=word.length+6
```

- `side_degree_excess` · line 55 · unverified · axioms unavailable

```lean
lemma side_degree_excess (s : ℕ) : 2*(side s).count 2=(side s).length+1
```

- `sides_degree_excess` · line 59 · unverified · axioms unavailable

```lean
lemma sides_degree_excess (ss : List ℕ) :
    2*(ss.flatMap side).count 2=(ss.flatMap side).length+ss.length
```

- `pentagons_plus_sides` · line 68 · unverified · axioms unavailable

```lean
lemma pentagons_plus_sides (p : ℕ) (ss : List ℕ)
    (h : 2*(ss.flatMap side).count 2+p=(ss.flatMap side).length+6) :
    p+ss.length=6
```

### [`InteriorCounts.lean`](lean/unverified/InteriorCounts.lean)

**unverified (not standalone, imports `CanonicalOne.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CanonicalOne'

- `boundary_vertices_card` · line 11 · unverified · axioms unavailable

```lean
lemma boundary_vertices_card {word : List ℕ} {M : MapData} (hM : IsPatch word M) :
    (boundaryVertices M).card=(outside M).card
```

- `boundary_vertices_subset` · line 19 · unverified · axioms unavailable

```lean
lemma boundary_vertices_subset (M : MapData) : boundaryVertices M ⊆ orbits M.turn
```

- `boundary_le_vertices` · line 24 · unverified · axioms unavailable

```lean
lemma boundary_le_vertices {word : List ℕ} {M : MapData} (hM : IsPatch word M) :
    (outside M).card ≤ (orbits M.turn).card
```

- `hexagon_lower_bound` · line 29 · unverified · axioms unavailable

```lean
lemma hexagon_lower_bound {n : ℕ} {M : MapData} (hM : IsPatch (boundary n) M) :
    3*n ≤ 2*((inside M).filter (fun F => F.card=6)).card+4
```

- `interior_vertices_count` · line 35 · unverified · axioms unavailable

```lean
lemma interior_vertices_count {n : ℕ} {M : MapData} (hM : IsPatch (boundary n) M) :
    (interiorVertices M).card+3*n=2*((inside M).filter (fun F => F.card=6)).card+4
```

- `zero_hexagons_iff_first` · line 42 · unverified · axioms unavailable

```lean
lemma zero_hexagons_iff_first {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) :
    ((inside M).filter (fun F => F.card=6)).card=0 ↔ n=1
```

### [`IsomorphismEquivalence.lean`](lean/unverified/IsomorphismEquivalence.lean)

**unverified (not standalone, imports `Reflections.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Reflections'

- `reverse_turn_inverse` · line 5 · unverified · axioms unavailable

```lean
lemma reverse_turn_inverse {M N : MapData} (e : Fin M.size ≃ Fin N.size)
    (ht : ∀ d, e (M.turn d)=N.turn.symm (e d)) (d : Fin M.size) :
    e (M.turn.symm d)=N.turn (e d)
```

- `reverse_face_map` · line 12 · unverified · axioms unavailable

```lean
lemma reverse_face_map {M N : MapData} {word : List ℕ} (hN : IsPatch word N)
    (e : Fin M.size ≃ Fin N.size)
    (hf : ∀ d, e (M.flip d)=N.flip (e d))
    (ht : ∀ d, e (M.turn d)=N.turn.symm (e d)) (d : Fin M.size) :
    N.flip (e (face M d))=(face N).symm (N.flip (e d))
```

- `isomorphic_refl` · line 48 · unverified · axioms unavailable

```lean
lemma isomorphic_refl (M : MapData) : Isomorphic M M
```

- `isomorphic_symm` · line 51 · unverified · axioms unavailable

```lean
lemma isomorphic_symm {word : List ℕ} {M N : MapData} (hM : IsPatch word M)
    (h : Isomorphic M N) : Isomorphic N M
```

- `isomorphic_trans` · line 57 · unverified · axioms unavailable

```lean
lemma isomorphic_trans {word : List ℕ} {M N P : MapData}
    (hP : IsPatch word P) (hMN : Isomorphic M N) (hNP : Isomorphic N P) :
    Isomorphic M P
```

- `patch_isomorphic_equivalence` · line 95 · unverified · axioms unavailable

```lean
lemma patch_isomorphic_equivalence (word : List ℕ) :
    Equivalence (fun M N : {M // IsPatch word M} => Isomorphic M.val N.val)
```

- `class_eq_iff_isomorphic` · line 100 · unverified · axioms unavailable

```lean
lemma class_eq_iff_isomorphic {word : List ℕ} (M N : {M // IsPatch word M}) :
    (Quot.mk _ M : Classes word)=Quot.mk _ N ↔ Isomorphic M.val N.val
```

### [`LemmaIndexCheck.lean`](lean/unverified/LemmaIndexCheck.lean)

**unverified (not standalone, imports `salvage.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'salvage'

No named theorems or lemmas found.

### [`LocalGeometry.lean`](lean/unverified/LocalGeometry.lean)

**unverified (not standalone, imports `Morphisms.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Morphisms'

- `pentagon_triangle_forces_three` · line 5 · unverified · axioms unavailable

```lean
lemma pentagon_triangle_forces_three {word : List ℕ} {M : MapData}
    (hM : IsPatch word M) (a b c : Fin M.size)
    (ha : degree M a=3) (hc : degree M c=3) (hab : M.turn a=b)
    (hbc : M.turn b=c ∨ M.turn (M.flip (M.turn b))=c)
    (hca : M.turn c=a ∨ M.turn (M.flip (M.turn c))=a) :
    M.turn b=c ∧ M.turn c=a
```

- `face_reverse` · line 29 · unverified · axioms unavailable

```lean
lemma face_reverse {word : List ℕ} {M : MapData} (hM : IsPatch word M) (d : Fin M.size) :
    face M (M.turn.symm d) = M.turn ((face M).symm d)
```

- `face_inner` · line 36 · unverified · axioms unavailable

```lean
lemma face_inner {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    {d : Fin M.size} (hd : degree M d=3) :
    face M (M.flip (M.turn d)) = M.turn.symm d
```

- `face_cycle_inside` · line 42 · unverified · axioms unavailable

```lean
lemma face_cycle_inside {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    {d : Fin M.size} (hd : d ∉ outside M) :
    (orbit (face M) d).card=5 ∨ (orbit (face M) d).card=6
```

- `interior_no_four_cycle` · line 51 · unverified · axioms unavailable

```lean
lemma interior_no_four_cycle {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    {d : Fin M.size} (hd : d ∉ outside M) : (face M^4) d ≠ d
```

### [`MarkedStrips.lean`](lean/unverified/MarkedStrips.lean)

**unverified (not standalone, imports `Arithmetic.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Arithmetic'

- `triangularCount_step` · line 12 · unverified · axioms unavailable

```lean
lemma triangularCount_step (n : ℕ) : triangularCount (n+1)=triangularCount n+n+1
```

- `compositionCount_step` · line 16 · unverified · axioms unavailable

```lean
lemma compositionCount_step (n : ℕ) :
    compositionCount (n+1)=compositionCount n+2*triangularCount (n+1)
```

- `tailTriangleCount_step` · line 22 · unverified · axioms unavailable

```lean
lemma tailTriangleCount_step (n : ℕ) :
    tailTriangleCount (n+3)=tailTriangleCount n+triangularCount (n+3)
```

- `triangularSeries_step` · line 37 · unverified · axioms unavailable

```lean
lemma triangularSeries_step : triangularSeries*(1-X)=linearSeries
```

- `triangularSeries_gf` · line 51 · unverified · axioms unavailable

```lean
lemma triangularSeries_gf : triangularSeries*(1-X)^3=X
```

- `compositionSeries_step` · line 56 · unverified · axioms unavailable

```lean
lemma compositionSeries_step : compositionSeries*(1-X)=2*triangularSeries
```

- `compositionSeries_gf` · line 72 · unverified · axioms unavailable

```lean
lemma compositionSeries_gf : compositionSeries*(1-X)^4=2*X
```

- `tailTriangleSeries_step` · line 77 · unverified · axioms unavailable

```lean
lemma tailTriangleSeries_step : tailTriangleSeries*(1-X^3)=triangularSeries
```

- `tailTriangleSeries_gf` · line 89 · unverified · axioms unavailable

```lean
lemma tailTriangleSeries_gf : tailTriangleSeries*((1-X)^4*(1+X+X^2))=X
```

- `markedSeries_from_strip_sums` · line 95 · unverified · axioms unavailable

```lean
lemma markedSeries_from_strip_sums :
    markedSeries+(1+2*X+2*X^3+X^4)*tailTriangleSeries=
      (1+X+X^2)*compositionSeries
```

- `coeff_tailTriangle_shift` · line 115 · unverified · axioms unavailable

```lean
lemma coeff_tailTriangle_shift (n k : ℕ) :
    coeff n (tailTriangleSeries*X^k)=(tailTriangleCount (n-k) : ℚ)
```

- `coeff_composition_shift` · line 123 · unverified · axioms unavailable

```lean
lemma coeff_composition_shift (n k : ℕ) :
    coeff n (compositionSeries*X^k)=(compositionCount (n-k) : ℚ)
```

- `markedCount_from_strip_sums` · line 131 · unverified · axioms unavailable

```lean
lemma markedCount_from_strip_sums (n : ℕ) :
    markedCount n+tailTriangleCount n+2*tailTriangleCount (n-1)+
        2*tailTriangleCount (n-3)+tailTriangleCount (n-4)=
      compositionCount n+compositionCount (n-1)+compositionCount (n-2)
```

- `weighted_pair_line_count` · line 146 · unverified · axioms unavailable

```lean
lemma weighted_pair_line_count (m : ℕ) :
    ((Finset.range (m+1)).filter (fun k => 0<k ∧ 2*k≤ m)).card+
      ((Finset.range (m+1)).filter (fun k => 2*k< m)).card=m
```

- `rectangle_coordinates` · line 160 · unverified · axioms unavailable

```lean
lemma rectangle_coordinates (N A B k l : ℕ) (hAB : A+B=3*N) :
    (2*k+l≤A ∧ k+2*l≤B ∧ (2*k+l)%3=A%3) ↔
      ∃! t : ℕ×ℕ, k+l+t.1+t.2=N ∧ 2*k+l+3*t.1=A
```

### [`ModuleAxiomAudit.lean`](lean/unverified/ModuleAxiomAudit.lean)

**unverified (not standalone, imports `CubeModel.lean`, `GeneralCurvature.lean`, `InteriorCounts.lean`, `MarkedStrips.lean`, `QuasiPolynomial.lean`, `ReflectionFace.lean`, `ReflectionStrips.lean`, `RimRotation.lean`, `SmallCounts.lean`, `WeightedReduction.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SmallCounts'

No named theorems or lemmas found.

### [`ModuleIndexCheck.lean`](lean/unverified/ModuleIndexCheck.lean)

**unverified (not standalone, imports `CubeModel.lean`, `GeneralCurvature.lean`, `InteriorCounts.lean`, `MarkedStrips.lean`, `QuasiPolynomial.lean`, `ReflectionFace.lean`, `ReflectionStrips.lean`, `RimRotation.lean`, `SmallCounts.lean`, `WeightedReduction.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SmallCounts'

No named theorems or lemmas found.

### [`MoreChecks.lean`](lean/unverified/MoreChecks.lean)

**unverified (not standalone, imports `Basic.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Basic'

No named theorems or lemmas found.

### [`Morphisms.lean`](lean/unverified/Morphisms.lean)

**unverified (not standalone, imports `NoZero.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'NoZero'

- `map_perm_pow` · line 5 · unverified · axioms unavailable

```lean
lemma map_perm_pow {A B : Type*} (p : Equiv.Perm A) (q : Equiv.Perm B)
    (f : A → B) (h : ∀ a, f (p a) = q (f a)) (n : ℕ) (a : A) :
    f ((p^n) a) = (q^n) (f a)
```

- `map_perm_sameCycle` · line 12 · unverified · axioms unavailable

```lean
lemma map_perm_sameCycle {A B : Type*} [Finite A]
    (p : Equiv.Perm A) (q : Equiv.Perm B) (f : A → B)
    (h : ∀ a, f (p a) = q (f a)) {a b : A} (hab : p.SameCycle a b) :
    q.SameCycle (f a) (f b)
```

- `map_connected_surjective` · line 20 · unverified · axioms unavailable

```lean
lemma map_connected_surjective {M N : MapData}
    (hn : ∀ d e, Relation.ReflTransGen (adjacent N) d e)
    (f : Fin M.size → Fin N.size)
    (ht : ∀ d, f (M.turn d) = N.turn (f d))
    (hf : ∀ d, f (M.flip d) = N.flip (f d)) : Function.Surjective f
```

- `degree_sameCycle` · line 36 · unverified · axioms unavailable

```lean
lemma degree_sameCycle {M : MapData} {d e : Fin M.size}
    (h : M.turn.SameCycle d e) : degree M d = degree M e
```

- `degree_three_turn_thrice` · line 40 · unverified · axioms unavailable

```lean
lemma degree_three_turn_thrice {M : MapData} {d : Fin M.size} (hd : degree M d = 3) :
    M.turn (M.turn (M.turn d)) = d
```

- `degree_three_cycle` · line 46 · unverified · axioms unavailable

```lean
lemma degree_three_cycle {M : MapData} {d e : Fin M.size} (hd : degree M d = 3)
    (he : M.turn.SameCycle d e) : e=d ∨ e=M.turn d ∨ e=M.turn (M.turn d)
```

- `turn_ne_of_degree_gt_one` · line 58 · unverified · axioms unavailable

```lean
lemma turn_ne_of_degree_gt_one {M : MapData} {d : Fin M.size} (h : 1<degree M d) :
    M.turn d ≠ d
```

- `degree_three_inverse_ne` · line 76 · unverified · axioms unavailable

```lean
lemma degree_three_inverse_ne {M : MapData} {d : Fin M.size} (hd : degree M d=3) :
    M.turn d ≠ M.turn.symm d
```

### [`NanoconeOrbits-external.lean`](lean/unverified/NanoconeOrbits-external.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `finite_of_identity` · line 47 · unverified · axioms unavailable

```lean
theorem finite_of_identity {C G : Type*} [Group G] (H : C → Subgroup G)
    (hp : 0 < Nat.card (MarkedFixed H 1)) : Finite C
```

- `burnside` · line 54 · unverified · axioms unavailable

```lean
theorem burnside {C G : Type*} [Finite C] [Group G] [Fintype G] (H : C → Subgroup G) :
    ∑ g : G, Nat.card (MarkedFixed H g) = Nat.card C * Nat.card G
```

- `group_count` · line 89 · unverified · axioms unavailable

```lean
theorem group_count {C : Type*} (k : ℕ) (H : C → Subgroup (Equiv.Perm (Fin k)))
    (m r z : ℕ) (hp : 0 < m) (hi : Nat.card (MarkedFixed H 1) = m)
    (hr : ∀ s ∈ invols k, Nat.card (MarkedFixed H s) = r)
    (hz : ∀ s ∈ rots k, Nat.card (MarkedFixed H s) = z) :
    Finite C ∧ Nat.card C * k.factorial = m + (invols k).card * r + (rots k).card * z
```

- `group_three` · line 112 · unverified · axioms unavailable

```lean
theorem group_three {C : Type*} (H : C → Subgroup (Equiv.Perm (Fin 3)))
    (m r z : ℕ) (hp : 0 < m) (hi : Nat.card (MarkedFixed H 1) = m)
    (hr : ∀ s ∈ invols 3, Nat.card (MarkedFixed H s) = r)
    (hz : ∀ s ∈ rots 3, Nat.card (MarkedFixed H s) = z) :
    Finite C ∧ Nat.card C * 6 = m + 3*r + 2*z
```

- `group_two` · line 120 · unverified · axioms unavailable

```lean
theorem group_two {C : Type*} (H : C → Subgroup (Equiv.Perm (Fin 2)))
    (m r : ℕ) (hp : 0 < m) (hi : Nat.card (MarkedFixed H 1) = m)
    (hr : ∀ s ∈ invols 2, Nat.card (MarkedFixed H s) = r) :
    Finite C ∧ Nat.card C * 2 = m + r
```

- `anchor_exists` · line 135 · unverified · axioms unavailable

```lean
private theorem anchor_exists (n : ℕ) (c : Classes (boundary n)) :
    ∃ d ∈ outside c.out.val, boundaryWord c.out.val d = boundary n ∨
      boundaryWord c.out.val d = (boundary n).reverse
```

- `count` · line 160 · unverified · axioms unavailable

```lean
theorem count (n m r z : ℕ) (hm : 0 < m)
    (hi : Nat.card (fixed n 1) = m)
    (hr : ∀ s ∈ invols 3, Nat.card (fixed n s) = r)
    (hz : ∀ s ∈ rots 3, Nat.card (fixed n s) = z)
    : Finite (Classes (boundary n)) ∧ Nat.card (Classes (boundary n)) * 6 =
      m + 3*r + 2*z
```

- `anchor_exists` · line 175 · unverified · axioms unavailable

```lean
private theorem anchor_exists (n : ℕ) (c : Classes (boundary n)) :
    ∃ d ∈ outside c.out.val, boundaryWord c.out.val d = boundary n ∨
      boundaryWord c.out.val d = (boundary n).reverse
```

- `count` · line 200 · unverified · axioms unavailable

```lean
theorem count (n m r : ℕ) (hm : 0 < m)
    (hi : Nat.card (fixed n 1) = m)
    (hr : ∀ s ∈ invols 2, Nat.card (fixed n s) = r)
    : Finite (Classes (boundary n)) ∧ Nat.card (Classes (boundary n)) * 2 =
      m + r
```

- `pairs_interval` · line 225 · unverified · axioms unavailable

```lean
theorem pairs_interval (s t : ℕ) (ht : 0 < t) :
    pairs s t = Finset.Ico ((s+2)/2-t) (min ((s+1)/2) (s+1-t))
```

- `kite` · line 231 · unverified · axioms unavailable

```lean
theorem kite (a b : ℕ) :
    ((Finset.Icc 1 b).filter (fun y => y ≤ a)).card * 2 = 2 * min a b
```

- `total_even` · line 241 · unverified · axioms unavailable

```lean
theorem total_even (w t : ℕ) (ht : 0 < t) :
    total (2*w) t =
      if t ≤ w then 3*t-2 else 2*w + (2*w+1-t)
```

- `total_odd` · line 247 · unverified · axioms unavailable

```lean
theorem total_odd (w t : ℕ) (ht : 0 < t) :
    total (2*w+1) t = min t (2*w+2-t)
```

- `integral_eq` · line 270 · unverified · axioms unavailable

```lean
theorem integral_eq (l : Line) (k : ℕ) :
    ∑ j ∈ Finset.range k, l.value (j+1) = l.integral k
```

- `value_strip` · line 297 · unverified · axioms unavailable

```lean
theorem value_strip (n e t : ℕ) (he : e ≤ 1) (h1 : 1 ≤ t) (ht : t ≤ n+e) :
    (total (2*n+e-t) t : ℤ) =
    if t ≤ (2*n+e)/3 then (lower e).value t else (upper e (2*n+e)).value t
```

- `split_sum` · line 321 · unverified · axioms unavailable

```lean
private theorem split_sum (f g : ℕ → ℤ) {k a : ℕ} (h : k ≤ a) :
    (∑ j ∈ Finset.range a, if j<k then f j else g j) =
    (∑ j ∈ Finset.range k, f j) + (∑ j ∈ Finset.range a, g j) - ∑ j ∈ Finset.range k, g j
```

- `cumulative_eq` · line 331 · unverified · axioms unavailable

```lean
theorem cumulative_eq (n e : ℕ) (he : e ≤ 1) : cumulative n e = closed n e
```

- `period6` · line 360 · unverified · axioms unavailable

```lean
theorem period6 (k e d : ℕ) (he : e ≤ 1) (hd : d < 6) :
    cumulative (6*k+d) e = polynomial e d k
```

- `cumulative_qp` · line 500 · unverified · axioms unavailable

```lean
theorem cumulative_qp (n e : ℕ) (he : e ≤ 1) :
    cumulative n e = polynomial e (n % 6) ((n / 6 : ℕ) : ℤ)
```

- `recur` · line 512 · unverified · axioms unavailable

```lean
theorem recur (n e : ℕ) (he : e ≤ 1) :
    delta e (n+7)+delta e (n+6)-delta e (n+5)-2*delta e (n+4)-
      delta e (n+3)+delta e (n+2)+delta e (n+1) = 0
```

- `idx` · line 533 · unverified · axioms unavailable

```lean
private theorem idx : seq id * (1-X)^2 = X
```

- `symmetric` · line 554 · unverified · axioms unavailable

```lean
theorem symmetric (m r : ℕ → ℕ)
    (hi : ∀ n, 0 < n → 0 < m n ∧ Nat.card (Symmetric.fixed n 1) = m n)
    (hr : ∀ n, 0 < n → ∀ g ∈ invols 3, Nat.card (Symmetric.fixed n g) = r n)
    (hz : ∀ n, 0 < n → ∀ g ∈ rots 3, Nat.card (Symmetric.fixed n g) = n)
    (MI : seq m * denI = X*(X^4+2*X^3+6*X^2+2*X+1))
    (RR : seq r * denR = X*(2*X^5+3*X^4+4*X^3+4*X^2+4*X+1)) :
    type_of% @OMA.S_oeis_a197988.main
```

- `nearSymmetric` · line 584 · unverified · axioms unavailable

```lean
theorem nearSymmetric (m r : ℕ → ℕ)
    (hi : ∀ n, 0 < n → 0 < m n ∧ Nat.card (NearSymmetric.fixed n 1) = m n)
    (hr : ∀ n, 0 < n → ∀ g ∈ invols 2, Nat.card (NearSymmetric.fixed n g) = r n)
    (MI : seq m * denI = X*(X^3+5*X^2+3*X+3))
    (RR : seq r * denR = X*(5*X^3+7*X^2+5*X+1)) :
    type_of% @OMA.S_oeis_a198014.main
```

- `output_coeff` · line 620 · unverified · axioms unavailable

```lean
private theorem output_coeff (e k : ℕ) :
    coeff k (target e) = (if k=1 then 1 else 0)+
      (if k=2 then (if e=0 then 4 else 5) else 0)+
      (if k=3 then (if e=0 then 4 else 7) else 0)+
      (if k=4 then (if e=0 then 4 else 5) else 0)+
      (if k=5 ∧ e=0 then 3 else 0)+(if k=6 ∧ e=0 then 2 else 0)
```

- `generating` · line 631 · unverified · axioms unavailable

```lean
theorem generating (e : ℕ) (he : e ≤ 1) : F e * Series.denR = target e
```

- `identifies` · line 659 · unverified · axioms unavailable

```lean
private theorem identifies (e : ℕ) {r : ℕ → ℕ}
    (h : ∀ n, 0 < n → (r n : ℤ)=Reflection.delta e n) :
    Series.seq r = Reflection.F e
```

- `Symmetric.from_strips` · line 670 · unverified · axioms unavailable

```lean
theorem Symmetric.from_strips
    (hi : ∀ n, 0 < n → 0 < Nat.card (fixed n 1))
    (marked : Series.seq (fun n => Nat.card (fixed n 1)) * Series.denI =
      X*(X^4+2*X^3+6*X^2+2*X+1))
    (hr : ∀ n, 0 < n → ∀ g ∈ invols 3, (Nat.card (fixed n g) : ℤ) = Reflection.delta 0 n)
    (hz : ∀ n, 0 < n → ∀ g ∈ rots 3, Nat.card (fixed n g) = n) :
    type_of% @OMA.S_oeis_a197988.main
```

- `NearSymmetric.from_strips` · line 686 · unverified · axioms unavailable

```lean
theorem NearSymmetric.from_strips
    (hi : ∀ n, 0 < n → 0 < Nat.card (fixed n 1))
    (marked : Series.seq (fun n => Nat.card (fixed n 1)) * Series.denI =
      X*(X^3+5*X^2+3*X+3))
    (hr : ∀ n, 0 < n → ∀ g ∈ invols 2, (Nat.card (fixed n g) : ℤ) = Reflection.delta 1 n) :
    type_of% @OMA.S_oeis_a198014.main
```

### [`NoZero.lean`](lean/unverified/NoZero.lean)

**unverified (not standalone, imports `BoundaryAudit.lean`, `Structural.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Structural'

- `degree_two_cycle` · line 6 · unverified · axioms unavailable

```lean
lemma degree_two_cycle {M : MapData} {d e : Fin M.size} (hd : degree M d = 2)
    (he : M.turn.SameCycle d e) : e = d ∨ e = M.turn d
```

- `degree_two_turn_twice` · line 17 · unverified · axioms unavailable

```lean
lemma degree_two_turn_twice {M : MapData} {d : Fin M.size} (hd : degree M d = 2) :
    M.turn (M.turn d) = d
```

- `degree_two_inverse` · line 23 · unverified · axioms unavailable

```lean
lemma degree_two_inverse {M : MapData} {d : Fin M.size} (hd : degree M d = 2) :
    M.turn.symm d = M.turn d
```

- `outside_apply` · line 28 · unverified · axioms unavailable

```lean
lemma outside_apply {M : MapData} {d : Fin M.size} (hd : d ∈ outside M) :
    face M d ∈ outside M
```

- `outside_symm_apply` · line 32 · unverified · axioms unavailable

```lean
lemma outside_symm_apply {M : MapData} {d : Fin M.size} (hd : d ∈ outside M) :
    (face M).symm d ∈ outside M
```

- `size_le_twice_boundary_of_degree_two` · line 36 · unverified · axioms unavailable

```lean
lemma size_le_twice_boundary_of_degree_two {word : List ℕ} {M : MapData}
    (hm : IsPatch word M) (hd : ∀ d ∈ outside M, degree M d = 2) :
    M.size ≤ 2 * (outside M).card
```

- `no_zero_patch` · line 81 · unverified · axioms unavailable

```lean
lemma no_zero_patch (M : MapData) : ¬ IsPatch (boundary 0) M
```

- `classes_zero_isEmpty` · line 101 · unverified · axioms unavailable

```lean
lemma classes_zero_isEmpty : IsEmpty (Classes (boundary 0))
```

### [`OrbitCertificate.lean`](lean/unverified/OrbitCertificate.lean)

**unverified (not standalone, imports `Structural.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Structural'

- `sameCycle_iff_label` · line 5 · unverified · axioms unavailable

```lean
lemma sameCycle_iff_label {k : ℕ} (f : Equiv.Perm (Fin k))
    (label : Fin k → ℕ) (representative : ℕ → Fin k) (steps : Fin k → ℕ)
    (hl : ∀ d, label (f d)=label d)
    (hp : ∀ d, (f^steps d) d=representative (label d)) (d e : Fin k) :
    f.SameCycle d e ↔ label d=label e
```

### [`PentagonInvariant.lean`](lean/unverified/PentagonInvariant.lean)

**unverified (not standalone, imports `Morphisms.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Morphisms'

- `orbit_card_transport` · line 5 · unverified · axioms unavailable

```lean
lemma orbit_card_transport {a b : ℕ} (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b))
    (f : Fin a ≃ Fin b) (hf : ∀ d, f (p d)=q (f d)) (d : Fin a) :
    (orbit p d).card=(orbit q (f d)).card
```

- `orbit_inverse` · line 27 · unverified · axioms unavailable

```lean
lemma orbit_inverse {k : ℕ} (p : Equiv.Perm (Fin k)) (d : Fin k) :
    orbit p.symm d=orbit p d
```

- `flip_inverse` · line 33 · unverified · axioms unavailable

```lean
lemma flip_inverse {word : List ℕ} {M : MapData} (hM : IsPatch word M) : M.flip.symm=M.flip
```

- `isomorphic_pentagonEdgeCount` · line 43 · unverified · axioms unavailable

```lean
lemma isomorphic_pentagonEdgeCount {word : List ℕ} {M N : MapData}
    (hN : IsPatch word N) (h : Isomorphic M N) : pentagonEdgeCount M=pentagonEdgeCount N
```

- `classPentagonEdgeCount_mk` · line 81 · unverified · axioms unavailable

```lean
lemma classPentagonEdgeCount_mk (word : List ℕ) (M : MapData) (hM : IsPatch word M) :
    classPentagonEdgeCount word (Quot.mk _ ⟨M,hM⟩)=pentagonEdgeCount M
```

### [`ProbeFlip.lean`](lean/unverified/ProbeFlip.lean)

**unverified (not standalone, imports `Reach.lean`, `WalkInvariant.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Reach'

No named theorems or lemmas found.

### [`ProbeFlipArray.lean`](lean/unverified/ProbeFlipArray.lean)

**unverified (not standalone, imports `Reach.lean`, `WalkInvariant.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Reach'

No named theorems or lemmas found.

### [`ProbeSimple.lean`](lean/unverified/ProbeSimple.lean)

**unverified (not standalone, imports `Reach.lean`, `WalkInvariant.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Reach'

No named theorems or lemmas found.

### [`ProbeTwo.lean`](lean/unverified/ProbeTwo.lean)

**unverified (not standalone, imports `Reach.lean`, `WalkInvariant.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Reach'

No named theorems or lemmas found.

### [`ProductProbe.lean`](lean/unverified/ProductProbe.lean)

**unverified (not standalone, imports `Basic.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Basic'

No named theorems or lemmas found.

### [`QuasiPolynomial.lean`](lean/unverified/QuasiPolynomial.lean)

**unverified (not standalone, imports `Arithmetic.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Arithmetic'

- `residue_count_identity` · line 13 · unverified · axioms unavailable

```lean
lemma residue_count_identity (r k : ℕ) (hr : r<6) :
    6*residueCount r k = markedCount (6*k+r)+3*reflectionCount (6*k+r)+2*(6*k+r)
```

- `integer_counts_iff_residue_counts` · line 25 · unverified · axioms unavailable

```lean
lemma integer_counts_iff_residue_counts :
    (∀ n : ℕ, 0<n → 6*Nat.card (Classes (boundary n)) =
      markedCount n+3*reflectionCount n+2*n) ↔
    (∀ r k : ℕ, r<6 → 0<6*k+r →
      Nat.card (Classes (boundary (6*k+r))) = residueCount r k)
```

### [`Reach.lean`](lean/unverified/Reach.lean)

**unverified (not standalone, imports `Basic.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Basic'

- `reach_of_rank` · line 3 · unverified · axioms unavailable

```lean
lemma reach_of_rank {α : Type*} (r : α → α → Prop) (P : α → Prop)
    (root : α) (rank : α → ℕ) (parent : α → α)
    (hz : ∀ x, P x → rank x = 0 → x = root)
    (hs : ∀ x, P x → rank x ≠ 0 →
      P (parent x) ∧ rank (parent x) < rank x ∧ r x (parent x) ∧ r (parent x) x) :
    ∀ x, P x → Relation.ReflTransGen r x root ∧ Relation.ReflTransGen r root x
```

### [`ReflectionAxis.lean`](lean/unverified/ReflectionAxis.lean)

**unverified (not standalone, imports `ReflectionPentagons.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ReflectionPentagons'

- `reversing_boundary_fixed_unique` · line 5 · unverified · axioms unavailable

```lean
lemma reversing_boundary_fixed_unique {n : ℕ} {M : MapData}
    (hM : IsPatch (boundary n) M) (f : RimReverseIsomorphism M M)
    {a b : Fin M.size} (ha : a ∈ outside M) (hb : b ∈ outside M)
    (hfa : f.onFaces a=a) (hfb : f.onFaces b=b) : a=b
```

- `reflection_unique_axis` · line 33 · unverified · axioms unavailable

```lean
lemma reflection_unique_axis {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimReverseIsomorphism M M) :
    ∃! d : {d // d ∈ breaks M}, f.onFaces d.val=d.val
```

### [`ReflectionFace.lean`](lean/unverified/ReflectionFace.lean)

**unverified (not standalone, imports `ReflectionAxis.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ReflectionAxis'

- `involutive_odd_fixed` · line 5 · unverified · axioms unavailable

```lean
lemma involutive_odd_fixed {A : Type*} [Fintype A] (p : Equiv.Perm A)
    (hi : Function.Involutive p) (hc : Odd (Fintype.card A)) : ∃ a, p a=a
```

- `reversing_odd_cycle_fixed_unique` · line 15 · unverified · axioms unavailable

```lean
lemma reversing_odd_cycle_fixed_unique {A : Type*} [Fintype A] [DecidableEq A]
    (p q : Equiv.Perm A) (S : Finset A)
    (hp : p.IsCycleOn (S:Set A)) (hq : Function.Involutive q)
    (hcomm : ∀ a, q (p a)=p.symm (q a))
    (hmap : ∀ a ∈ S, q a ∈ S) (hodd : Odd S.card) :
    ∃! a : {a // a ∈ S}, q a.val=a.val
```

- `reflection_pentagon_unique_axis_dart` · line 50 · unverified · axioms unavailable

```lean
lemma reflection_pentagon_unique_axis_dart {word : List ℕ} {M : MapData}
    (hM : IsPatch word M) (f : RimReverseIsomorphism M M)
    {F : Finset (Fin M.size)} (hF : F ∈ inside M) (h5 : F.card=5)
    (hfix : F.image f.onFaces=F) :
    ∃! d : {d // d ∈ F}, f.onFaces d.val=d.val
```

### [`ReflectionPentagons.lean`](lean/unverified/ReflectionPentagons.lean)

**unverified (not standalone, imports `ReflectionSquare.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ReflectionSquare'

- `involutive_card_three_fixed` · line 5 · unverified · axioms unavailable

```lean
lemma involutive_card_three_fixed {A : Type*} [Fintype A] (hc : Fintype.card A=3)
    (p : Equiv.Perm A) (hi : Function.Involutive p) : ∃ a, p a=a
```

- `onFaces_involutive` · line 25 · unverified · axioms unavailable

```lean
lemma onFaces_involutive : Function.Involutive f.onFaces
```

- `onFaces_image_orbit` · line 30 · unverified · axioms unavailable

```lean
lemma onFaces_image_orbit (d : Fin M.size) :
    (orbit (face M) d).image f.onFaces=orbit (face M) (f.onFaces d)
```

- `onFaces_maps_inside` · line 46 · unverified · axioms unavailable

```lean
lemma onFaces_maps_inside {F : Finset (Fin M.size)} (hF : F ∈ inside M) :
    F.image f.onFaces ∈ inside M
```

- `reflection_fixed_pentagon` · line 62 · unverified · axioms unavailable

```lean
lemma reflection_fixed_pentagon {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    (f : RimReverseIsomorphism M M) :
    ∃ F ∈ inside M, F.card=5 ∧ F.image f.onFaces=F
```

### [`ReflectionSquare.lean`](lean/unverified/ReflectionSquare.lean)

**unverified (not standalone, imports `Reflections.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Reflections'

- `reversing_square_at` · line 5 · unverified · axioms unavailable

```lean
lemma reversing_square_at {A : Type*} [Finite A] (p : Equiv.Perm A) (f : A → A)
    (h : ∀ a, f (p a)=p.symm (f a)) {a : A} (ha : p.SameCycle a (f a)) :
    f (f a)=a
```

- `rim_reverse_square` · line 15 · unverified · axioms unavailable

```lean
lemma rim_reverse_square {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    (f : RimReverseIsomorphism M M) (d : Fin M.size) : f.equiv (f.equiv d)=d
```

- `exists_degree_three` · line 32 · unverified · axioms unavailable

```lean
lemma exists_degree_three {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) : ∃ d : Fin M.size, degree M d=3
```

- `rim_reverse_not_direct` · line 46 · unverified · axioms unavailable

```lean
lemma rim_reverse_not_direct {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimReverseIsomorphism M M) :
    ¬ (∀ d, f.equiv (M.turn d)=M.turn (f.equiv d))
```

### [`ReflectionStrips.lean`](lean/unverified/ReflectionStrips.lean)

**unverified (not standalone, imports `Arithmetic.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Arithmetic'

- `reflectionPairs_early` · line 10 · unverified · axioms unavailable

```lean
lemma reflectionPairs_early {n h : ℕ} (hh : h<n) (he : 3*h<n) :
    (reflectionPairs n h).card=2*h+1
```

- `reflectionPairs_late` · line 18 · unverified · axioms unavailable

```lean
lemma reflectionPairs_late {n h : ℕ} (hh : h<n) (he : n≤3*h) :
    (reflectionPairs n h).card=n-h-(if (n+h)%2=0 then 1 else 0)
```

- `firstReflectionCount_early` · line 32 · unverified · axioms unavailable

```lean
lemma firstReflectionCount_early {n h : ℕ} (hh : h<n) (he : 3*h<n) :
    firstReflectionCount n h=2*h+1+(if (n+h)%2=0 then n+h else 0)
```

- `firstReflectionCount_late` · line 38 · unverified · axioms unavailable

```lean
lemma firstReflectionCount_late {n h : ℕ} (hh : h<n) (he : n≤3*h) :
    firstReflectionCount n h=n-h+(if (n+h)%2=0 then 2*(n-h-1) else 0)
```

- `sum_odds_range` · line 46 · unverified · axioms unavailable

```lean
lemma sum_odds_range (k : ℕ) : (∑ h ∈ Finset.range k, (2*h+1))=k^2
```

- `even_prefix_sum` · line 51 · unverified · axioms unavailable

```lean
lemma even_prefix_sum (m : ℕ) :
    (∑ i ∈ Finset.range m, if i%2=0 then i else 0)=((m-1)/2)*((m-1)/2+1)
```

- `descending_sum` · line 69 · unverified · axioms unavailable

```lean
lemma descending_sum (m : ℕ) : 2*(∑ h ∈ Finset.range m, (m-h))=m*(m+1)
```

- `even_descending_sum` · line 82 · unverified · axioms unavailable

```lean
lemma even_descending_sum (m : ℕ) :
    (∑ h ∈ Finset.range m, if (m-h)%2=0 then 2*(m-h-1) else 0)=2*(m/2)^2
```

- `allReflectionStrips_sum` · line 107 · unverified · axioms unavailable

```lean
lemma allReflectionStrips_sum {n : ℕ} (hn : 0<n) :
    let k
```

- `allReflectionStrips_closed` · line 149 · unverified · axioms unavailable

```lean
lemma allReflectionStrips_closed (n : ℕ) :
    2*allReflectionStrips n+2*(n/3)=n*(n+1)+2*(n/2)^2
```

- `allReflectionStrips_step` · line 209 · unverified · axioms unavailable

```lean
lemma allReflectionStrips_step (n : ℕ) :
    allReflectionStrips (n+1)=allReflectionStrips n+reflectionCount (n+1)
```

- `reflectionCount_from_strip_rules` · line 230 · unverified · axioms unavailable

```lean
lemma reflectionCount_from_strip_rules {n : ℕ} (hn : 0<n) :
    allReflectionStrips n-allReflectionStrips (n-1)=reflectionCount n
```

### [`Reflections.lean`](lean/unverified/Reflections.lean)

**unverified (not standalone, imports `PentagonInvariant.lean`, `RimSymmetry.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RimSymmetry'

- `preserves_degree` · line 15 · unverified · axioms unavailable

```lean
lemma preserves_degree (d : Fin M.size) : degree M d=degree N (f.equiv d)
```

- `conjugates_face` · line 20 · unverified · axioms unavailable

```lean
lemma conjugates_face {word : List ℕ} (hN : IsPatch word N) (d : Fin M.size) :
    N.flip (f.equiv (face M d))=(face N).symm (N.flip (f.equiv d))
```

- `maps_outside` · line 25 · unverified · axioms unavailable

```lean
lemma maps_outside {word : List ℕ} (hN : IsPatch word N)
    {d : Fin M.size} (hd : d ∈ outside M) : N.flip (f.equiv d) ∈ outside N
```

- `maps_breaks` · line 33 · unverified · axioms unavailable

```lean
lemma maps_breaks {word : List ℕ} (hN : IsPatch word N)
    {d : Fin M.size} (hd : d ∈ breaks M) : N.flip (f.equiv d) ∈ breaks N
```

- `ext` · line 51 · unverified · axioms unavailable

```lean
lemma ext {word : List ℕ} (hM : IsPatch word M)
    (g : RimReverseIsomorphism M N) (d : Fin M.size) (hd : f.equiv d=g.equiv d) : f=g
```

- `rim_reverse_count_le_three` · line 64 · unverified · axioms unavailable

```lean
lemma rim_reverse_count_le_three {n : ℕ} {M N : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (hN : IsPatch (boundary n) N) :
    Nat.card (RimReverseIsomorphism M N) ≤ 3
```

- `finite_rim_direct` · line 78 · unverified · axioms unavailable

```lean
lemma finite_rim_direct {word : List ℕ} {M N : MapData} (hM : IsPatch word M) :
    Finite (RimDirectIsomorphism M N)
```

- `finite_rim_reverse` · line 84 · unverified · axioms unavailable

```lean
lemma finite_rim_reverse {word : List ℕ} {M N : MapData} (hM : IsPatch word M) :
    Finite (RimReverseIsomorphism M N)
```

- `signed_isomorphism_count_le_six` · line 90 · unverified · axioms unavailable

```lean
lemma signed_isomorphism_count_le_six {n : ℕ} {M N : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (hN : IsPatch (boundary n) N) :
    Nat.card (RimDirectIsomorphism M N ⊕ RimReverseIsomorphism M N) ≤ 6
```

- `isomorphic_iff_signed` · line 100 · unverified · axioms unavailable

```lean
lemma isomorphic_iff_signed {M N : MapData} :
    Isomorphic M N ↔ Nonempty (RimDirectIsomorphism M N ⊕ RimReverseIsomorphism M N)
```

### [`RimRotation.lean`](lean/unverified/RimRotation.lean)

**unverified (not standalone, imports `RimSymmetry.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RimSymmetry'

- `fixedPointFree_perm_card_three_orbit` · line 5 · unverified · axioms unavailable

```lean
lemma fixedPointFree_perm_card_three_orbit {A : Type*} [Fintype A]
    (hc : Fintype.card A=3) (p : Equiv.Perm A) (h : ∀ a, p a≠a) (a b : A) :
    ∃ j : ℕ, j<3 ∧ (p^j) a=b
```

- `maps_meetsRim` · line 26 · unverified · axioms unavailable

```lean
lemma maps_meetsRim {M N : MapData} (f : RimDirectIsomorphism M N)
    {F : Finset (Fin M.size)} (hF : meetsRim M F) : meetsRim N (F.image f.equiv)
```

- `rotation_pentagons_on_rim` · line 33 · unverified · axioms unavailable

```lean
lemma rotation_pentagons_on_rim {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimDirectIsomorphism M M) (hf : f.equiv≠1) :
    ∀ F ∈ inside M, F.card=5 → meetsRim M F
```

- `commuting_power_at` · line 69 · unverified · axioms unavailable

```lean
lemma commuting_power_at {A : Type*} (p q : Equiv.Perm A)
    (hcomm : ∀ a, q (p a)=p (q a)) (d : A) (k : ℕ) (hk : q d=(p^k) d)
    (j : ℕ) : (q^j) d=(p^(j*k)) d
```

- `rim_direct_boundary_shift` · line 80 · unverified · axioms unavailable

```lean
lemma rim_direct_boundary_shift {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimDirectIsomorphism M M)
    {d : Fin M.size} (hd : d ∈ outside M) :
    f.equiv d=d ∨ f.equiv d=(face M^(2*n+1)) d ∨ f.equiv d=(face M^(2*(2*n+1))) d
```

- `nontrivial_rim_direct_boundary_shift` · line 110 · unverified · axioms unavailable

```lean
lemma nontrivial_rim_direct_boundary_shift {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimDirectIsomorphism M M) (hf : f.equiv≠1)
    {d : Fin M.size} (hd : d ∈ outside M) :
    f.equiv d=(face M^(2*n+1)) d ∨ f.equiv d=(face M^(2*(2*n+1))) d
```

### [`RimSymmetry.lean`](lean/unverified/RimSymmetry.lean)

**unverified (not standalone, imports `BreakEdges.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BreakEdges'

- `maps_outside` · line 12 · unverified · axioms unavailable

```lean
lemma maps_outside {d : Fin M.size} (hd : d ∈ outside M) : f.equiv d ∈ outside N
```

- `maps_breaks` · line 17 · unverified · axioms unavailable

```lean
lemma maps_breaks {d : Fin M.size} (hd : d ∈ breaks M) : f.equiv d ∈ breaks N
```

- `ext` · line 25 · unverified · axioms unavailable

```lean
lemma ext {word : List ℕ} (hM : IsPatch word M)
    (g : RimDirectIsomorphism M N) (d : Fin M.size) (hd : f.equiv d=g.equiv d) : f=g
```

- `mem_outside_iff` · line 49 · unverified · axioms unavailable

```lean
lemma mem_outside_iff (d : Fin M.size) : f.equiv d ∈ outside N ↔ d ∈ outside M
```

- `image_orbit` · line 55 · unverified · axioms unavailable

```lean
lemma image_orbit (d : Fin M.size) : (orbit (face M) d).image f.equiv=orbit (face N) (f.equiv d)
```

- `maps_inside` · line 67 · unverified · axioms unavailable

```lean
lemma maps_inside {F : Finset (Fin M.size)} (hF : F ∈ inside M) : F.image f.equiv ∈ inside N
```

- `rim_direct_count_le_three` · line 80 · unverified · axioms unavailable

```lean
lemma rim_direct_count_le_three {n : ℕ} {M N : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (hN : IsPatch (boundary n) N) :
    Nat.card (RimDirectIsomorphism M N) ≤ 3
```

- `fixedPointFree_perm_three` · line 94 · unverified · axioms unavailable

```lean
lemma fixedPointFree_perm_three (p : Equiv.Perm (Fin 3))
    (h : ∀ a, p a≠a) : p^3=1
```

- `fixedPointFree_perm_card_three` · line 99 · unverified · axioms unavailable

```lean
lemma fixedPointFree_perm_card_three {A : Type*} [Fintype A]
    (hc : Fintype.card A=3) (p : Equiv.Perm A) (h : ∀ a, p a≠a) : p^3=1
```

- `rim_direct_cube` · line 115 · unverified · axioms unavailable

```lean
lemma rim_direct_cube {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimDirectIsomorphism M M) : f.equiv^3=1
```

- `rim_direct_no_fixed_dart` · line 151 · unverified · axioms unavailable

```lean
lemma rim_direct_no_fixed_dart {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    (f : RimDirectIsomorphism M M) (hf : f.equiv≠1) (d : Fin M.size) : f.equiv d≠d
```

- `rim_direct_moves_pentagon` · line 159 · unverified · axioms unavailable

```lean
lemma rim_direct_moves_pentagon {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimDirectIsomorphism M M) (hf : f.equiv≠1)
    (F : Finset (Fin M.size)) (hF : F.card=5) : F.image f.equiv≠F
```

### [`RootRigidity.lean`](lean/unverified/RootRigidity.lean)

**unverified (not standalone, imports `Morphisms.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Morphisms'

- `connected_maps_equal` · line 5 · unverified · axioms unavailable

```lean
lemma connected_maps_equal {M N : MapData}
    (hc : ∀ d e, Relation.ReflTransGen (adjacent M) d e)
    (f g : Fin M.size → Fin N.size)
    (hft : ∀ d, f (M.turn d)=N.turn (f d))
    (hgt : ∀ d, g (M.turn d)=N.turn (g d))
    (hff : ∀ d, f (M.flip d)=N.flip (f d))
    (hgf : ∀ d, g (M.flip d)=N.flip (g d))
    (d : Fin M.size) (hd : f d=g d) : f=g
```

- `directIsomorphism_ext` · line 28 · unverified · axioms unavailable

```lean
lemma directIsomorphism_ext {word : List ℕ} {M N : MapData} (hM : IsPatch word M)
    (f g : DirectIsomorphism M N) (d : Fin M.size) (hd : f.equiv d=g.equiv d) : f=g
```

- `finite_directIsomorphisms` · line 38 · unverified · axioms unavailable

```lean
lemma finite_directIsomorphisms {word : List ℕ} {M N : MapData} (hM : IsPatch word M) :
    Finite (DirectIsomorphism M N)
```

- `directIsomorphism_count_le` · line 44 · unverified · axioms unavailable

```lean
lemma directIsomorphism_count_le {word : List ℕ} {M N : MapData} (hM : IsPatch word M) :
    Nat.card (DirectIsomorphism M N) ≤ N.size
```

- `directIsomorphism_preserves_face` · line 49 · unverified · axioms unavailable

```lean
lemma directIsomorphism_preserves_face {M N : MapData} (f : DirectIsomorphism M N)
    (d : Fin M.size) : f.equiv (face M d)=face N (f.equiv d)
```

- `directIsomorphism_preserves_degree` · line 53 · unverified · axioms unavailable

```lean
lemma directIsomorphism_preserves_degree {M N : MapData} (f : DirectIsomorphism M N)
    (d : Fin M.size) : degree M d=degree N (f.equiv d)
```

### [`Sample.lean`](lean/unverified/Sample.lean)

**unverified (not standalone, imports `Reach.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Reach'

- `sample_flip` · line 21 · unverified · axioms unavailable

```lean
lemma sample_flip : ∀ d, sample.flip (sample.flip d) = d ∧ sample.flip d ≠ d
```

- `sample_no_loop` · line 22 · unverified · axioms unavailable

```lean
lemma sample_no_loop : ∀ d, ¬ sample.turn.SameCycle d (sample.flip d)
```

- `sample_no_multiple` · line 23 · unverified · axioms unavailable

```lean
lemma sample_no_multiple : ∀ d e, sample.turn.SameCycle d e →
    sample.turn.SameCycle (sample.flip d) (sample.flip e) → d = e
```

- `sample_vertices` · line 25 · unverified · axioms unavailable

```lean
lemma sample_vertices : (orbits sample.turn).card = 10
```

- `sample_euler` · line 26 · unverified · axioms unavailable

```lean
lemma sample_euler : (orbits sample.turn).card + (orbits (face sample)).card = sample.size / 2 + 2
```

- `sample_faces_simple` · line 27 · unverified · axioms unavailable

```lean
lemma sample_faces_simple : ∀ d e, (face sample).SameCycle d e → sample.turn.SameCycle d e → d = e
```

- `sample_degrees` · line 28 · unverified · axioms unavailable

```lean
lemma sample_degrees : ∀ d, degree sample d = 3 ∨ (degree sample d = 2 ∧
    ∃ e ∈ outside sample, sample.turn.SameCycle d e)
```

- `sample_inside` · line 30 · unverified · axioms unavailable

```lean
lemma sample_inside : inside sample =
    {({1,19,21,6,3} : Finset (Fin 24)), {5,22,13,10,8}, {12,23,20,17,15}}
```

- `sample_face_sizes` · line 32 · unverified · axioms unavailable

```lean
lemma sample_face_sizes : ∀ F ∈ inside sample, F.card = 5 ∨ F.card = 6
```

- `sample_pentagons` · line 37 · unverified · axioms unavailable

```lean
lemma sample_pentagons : ((inside sample).filter (fun F => F.card = 5)).card = 3
```

- `sample_rim` · line 38 · unverified · axioms unavailable

```lean
lemma sample_rim : ∃ d ∈ outside sample, ∃ F ∈ inside sample, F.card = 5 ∧ sample.flip d ∈ F
```

- `sample_word` · line 40 · unverified · axioms unavailable

```lean
lemma sample_word : ∃ d ∈ outside sample, boundaryWord sample d = boundary 1 ∨
    boundaryWord sample d = (boundary 1).reverse
```

- `sample_rank_zero` · line 49 · unverified · axioms unavailable

```lean
lemma sample_rank_zero : ∀ v d, ¬ sample.turn.SameCycle v d →
    sampleRanks v d = 0 → d = sampleRoots v
```

- `sample_rank_step` · line 52 · unverified · axioms unavailable

```lean
lemma sample_rank_step : ∀ v d, ¬ sample.turn.SameCycle v d →
    sampleRanks v d ≠ 0 →
    ¬ sample.turn.SameCycle v (sampleParents v d) ∧
    sampleRanks v (sampleParents v d) < sampleRanks v d ∧
    avoiding sample v d (sampleParents v d) ∧
    avoiding sample v (sampleParents v d) d
```

- `sample_two_connected` · line 61 · unverified · axioms unavailable

```lean
lemma sample_two_connected : ∀ v d e, ¬ sample.turn.SameCycle v d →
    ¬ sample.turn.SameCycle v e → Relation.ReflTransGen (avoiding sample v) d e
```

- `sample_spare_vertex` · line 69 · unverified · axioms unavailable

```lean
lemma sample_spare_vertex : ∀ d e, ∃ v : Fin sample.size,
    ¬ sample.turn.SameCycle v d ∧ ¬ sample.turn.SameCycle v e
```

- `sample_connected` · line 72 · unverified · axioms unavailable

```lean
lemma sample_connected : ∀ d e, Relation.ReflTransGen (adjacent sample) d e
```

- `sample_isPatch` · line 80 · unverified · axioms unavailable

```lean
lemma sample_isPatch : IsPatch (boundary 1) sample
```

- `classes_one_nonempty` · line 86 · unverified · axioms unavailable

```lean
lemma classes_one_nonempty : Nonempty (Classes (boundary 1))
```

### [`SmallCounts.lean`](lean/unverified/SmallCounts.lean)

**unverified (not standalone, imports `CanonicalOne.lean`, `PentagonInvariant.lean`, `Two0.lean`, `Two1.lean`, `Two2.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CanonicalOne'

- `two0_pentagonEdges` · line 11 · unverified · axioms unavailable

```lean
lemma two0_pentagonEdges : pentagonEdgeCount Two0.sample=2
```

- `two2_pentagonEdges` · line 18 · unverified · axioms unavailable

```lean
lemma two2_pentagonEdges : pentagonEdgeCount Two2.sample=0
```

- `threeTwoClasses_injective` · line 30 · unverified · axioms unavailable

```lean
lemma threeTwoClasses_injective : Function.Injective threeTwoClasses
```

- `three_le_card_classes_two` · line 58 · unverified · axioms unavailable

```lean
lemma three_le_card_classes_two [Finite (Classes (boundary 2))] :
    3≤Nat.card (Classes (boundary 2))
```

### [`Structural.lean`](lean/unverified/Structural.lean)

**unverified (not standalone, imports `Basic.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Basic'

- `length_side` · line 5 · unverified · axioms unavailable

```lean
lemma length_side (n : ℕ) : (side n).length = 2*n+1
```

- `length_boundary` · line 9 · unverified · axioms unavailable

```lean
lemma length_boundary (n : ℕ) : (boundary n).length = 6*n+3
```

- `length_boundaryWord` · line 13 · unverified · axioms unavailable

```lean
lemma length_boundaryWord (M : MapData) (d : Fin M.size) :
    (boundaryWord M d).length = (outside M).card
```

- `outside_card` · line 17 · unverified · axioms unavailable

```lean
lemma outside_card {n : ℕ} {M : MapData} (h : IsPatch (boundary n) M) :
    (outside M).card = 6*n+3
```

- `mem_orbit` · line 23 · unverified · axioms unavailable

```lean
lemma mem_orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (d e : Fin k) :
    e ∈ orbit r d ↔ r.SameCycle d e
```

- `mem_own_orbit` · line 27 · unverified · axioms unavailable

```lean
lemma mem_own_orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
    d ∈ orbit r d
```

- `orbit_mem_orbits` · line 31 · unverified · axioms unavailable

```lean
lemma orbit_mem_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
    orbit r d ∈ orbits r
```

- `orbit_eq_of_mem` · line 35 · unverified · axioms unavailable

```lean
lemma orbit_eq_of_mem {k : ℕ} (r : Equiv.Perm (Fin k)) (d e : Fin k)
    (h : e ∈ orbit r d) : orbit r e = orbit r d
```

- `orbits_disjoint` · line 41 · unverified · axioms unavailable

```lean
lemma orbits_disjoint {k : ℕ} (r : Equiv.Perm (Fin k))
    {A B : Finset (Fin k)} (ha : A ∈ orbits r) (hb : B ∈ orbits r) (hne : A ≠ B) :
    Disjoint A B
```

- `union_orbits` · line 50 · unverified · axioms unavailable

```lean
lemma union_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) :
    (orbits r).biUnion id = Finset.univ
```

- `sum_card_orbits` · line 56 · unverified · axioms unavailable

```lean
lemma sum_card_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) :
    ∑ F ∈ orbits r, F.card = k
```

- `face_counting` · line 63 · unverified · axioms unavailable

```lean
lemma face_counting (M : MapData) :
    (outside M).card + ∑ F ∈ inside M, F.card = M.size
```

- `interior_counting` · line 69 · unverified · axioms unavailable

```lean
lemma interior_counting {word : List ℕ} {M : MapData} (h : IsPatch word M) :
    ∑ F ∈ inside M, F.card =
      15 + 6 * ((inside M).filter (fun F => F.card = 6)).card
```

- `size_eq` · line 82 · unverified · axioms unavailable

```lean
lemma size_eq {n : ℕ} {M : MapData} (h : IsPatch (boundary n) M) :
    M.size = 6 * ((inside M).filter (fun F => F.card = 6)).card + 6*n + 18
```

- `size_lower_bound` · line 88 · unverified · axioms unavailable

```lean
lemma size_lower_bound {n : ℕ} {M : MapData} (h : IsPatch (boundary n) M) :
    6*n+18 ≤ M.size
```

- `finite_patches_of_bound` · line 93 · unverified · axioms unavailable

```lean
lemma finite_patches_of_bound (word : List ℕ) (B : ℕ)
    (hB : ∀ M, IsPatch word M → M.size ≤ B) : Finite {M // IsPatch word M}
```

- `finite_classes_of_bound` · line 110 · unverified · axioms unavailable

```lean
lemma finite_classes_of_bound (word : List ℕ) (B : ℕ)
    (hB : ∀ M, IsPatch word M → M.size ≤ B) : Finite (Classes word)
```

- `number_faces` · line 116 · unverified · axioms unavailable

```lean
lemma number_faces {word : List ℕ} {M : MapData} (h : IsPatch word M) :
    (orbits (face M)).card = ((inside M).filter (fun F => F.card = 6)).card + 4
```

- `number_vertices` · line 135 · unverified · axioms unavailable

```lean
lemma number_vertices {n : ℕ} {M : MapData} (h : IsPatch (boundary n) M) :
    (orbits M.turn).card = 2 * ((inside M).filter (fun F => F.card = 6)).card + 3*n+7
```

- `finite_classes_of_hexagon_bound` · line 143 · unverified · axioms unavailable

```lean
lemma finite_classes_of_hexagon_bound (n H : ℕ)
    (hh : ∀ M, IsPatch (boundary n) M →
      ((inside M).filter (fun F => F.card = 6)).card ≤ H) :
    Finite (Classes (boundary n))
```

- `isomorphic_size` · line 153 · unverified · axioms unavailable

```lean
lemma isomorphic_size {M N : MapData} (h : Isomorphic M N) : M.size = N.size
```

- `classSize_mk` · line 160 · unverified · axioms unavailable

```lean
lemma classSize_mk (word : List ℕ) (M : MapData) (h : IsPatch word M) :
    classSize word (Quot.mk _ ⟨M,h⟩) = M.size
```

- `bounded_of_finite_classes` · line 163 · unverified · axioms unavailable

```lean
lemma bounded_of_finite_classes (word : List ℕ) [Finite (Classes word)] :
    ∃ B : ℕ, ∀ M, IsPatch word M → M.size ≤ B
```

- `finite_classes_iff_bounded` · line 171 · unverified · axioms unavailable

```lean
lemma finite_classes_iff_bounded (word : List ℕ) :
    Finite (Classes word) ↔ ∃ B : ℕ, ∀ M, IsPatch word M → M.size ≤ B
```

- `finite_classes_iff_hexagon_bound` · line 180 · unverified · axioms unavailable

```lean
lemma finite_classes_iff_hexagon_bound (n : ℕ) :
    Finite (Classes (boundary n)) ↔
      ∃ H : ℕ, ∀ M, IsPatch (boundary n) M →
        ((inside M).filter (fun F => F.card = 6)).card ≤ H
```

### [`SymmetryProbe.lean`](lean/unverified/SymmetryProbe.lean)

**unverified (not standalone, imports `RimSymmetry.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RimSymmetry'

No named theorems or lemmas found.

### [`Two0.lean`](lean/unverified/Two0.lean)

**unverified (not standalone, imports `Two0Data.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Two0Data'

- `sample_isPatch` · line 5 · unverified · axioms unavailable

```lean
lemma sample_isPatch : IsPatch (boundary 2) sample
```

### [`Two0Data.lean`](lean/unverified/Two0Data.lean)

**unverified (not standalone, imports `OrbitCertificate.lean`, `Reach.lean`, `WalkInvariant.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Reach'

- `turn_label_invariant` · line 31 · unverified · axioms unavailable

```lean
lemma turn_label_invariant : ∀ d, turnLabel (sampleTurn d)=turnLabel d
```

- `turn_paths` · line 33 · unverified · axioms unavailable

```lean
lemma turn_paths : ∀ d, (sampleTurn^turnSteps d) d=turnRepresentative (turnLabel d)
```

- `turn_label_membership` · line 37 · unverified · axioms unavailable

```lean
lemma turn_label_membership : ∀ d e, turnLabel d=turnLabel e ↔ e∈turnOrbitTable d
```

- `turn_orbit_table` · line 39 · unverified · axioms unavailable

```lean
lemma turn_orbit_table (d : Fin 54) : orbit sampleTurn d=turnOrbitTable d
```

- `turn_sameCycle` · line 43 · unverified · axioms unavailable

```lean
lemma turn_sameCycle (d e : Fin 54) : sampleTurn.SameCycle d e ↔ e∈turnOrbitTable d
```

- `turn_orbits` · line 45 · unverified · axioms unavailable

```lean
lemma turn_orbits : orbits sampleTurn = {{0,1},{2,3},{4,5,6},{7,8},{9,10,11},{12,13},{14,15},{16,17,18},{19,20},{21,22,23},{24,25},{26,27},{28,29,30},{31,32},{33,34,35},{36,37,38},{39,40,41},{42,43,44},{45,46,47},{48,49,50},{51,52,53}}
```

- `face_label_invariant` · line 57 · unverified · axioms unavailable

```lean
lemma face_label_invariant : ∀ d, faceLabel (((sampleTurn * sampleFlip)) d)=faceLabel d
```

- `face_paths` · line 59 · unverified · axioms unavailable

```lean
lemma face_paths : ∀ d, (((sampleTurn * sampleFlip))^faceSteps d) d=faceRepresentative (faceLabel d)
```

- `face_label_membership` · line 63 · unverified · axioms unavailable

```lean
lemma face_label_membership : ∀ d e, faceLabel d=faceLabel e ↔ e∈faceOrbitTable d
```

- `face_orbit_table` · line 65 · unverified · axioms unavailable

```lean
lemma face_orbit_table (d : Fin 54) : orbit ((sampleTurn * sampleFlip)) d=faceOrbitTable d
```

- `face_sameCycle` · line 69 · unverified · axioms unavailable

```lean
lemma face_sameCycle (d e : Fin 54) : ((sampleTurn * sampleFlip)).SameCycle d e ↔ e∈faceOrbitTable d
```

- `face_orbits` · line 71 · unverified · axioms unavailable

```lean
lemma face_orbits : orbits ((sampleTurn * sampleFlip)) = {{0,2,4,7,9,12,14,16,19,21,24,26,28,31,33},{1,3,6,34,36},{5,8,11,37,41,43},{10,13,15,18,39,47},{17,20,23,45,50},{22,25,27,30,48,53},{29,32,35,38,42,51},{40,44,46,49,52}}
```

- `sample_outside` · line 75 · unverified · axioms unavailable

```lean
lemma sample_outside : outside sample = faceOrbitTable 0
```

- `sample_flip` · line 78 · unverified · axioms unavailable

```lean
lemma sample_flip : ∀ d, sample.flip (sample.flip d) = d ∧ sample.flip d ≠ d
```

- `sample_no_loop` · line 79 · unverified · axioms unavailable

```lean
lemma sample_no_loop : ∀ d, ¬ sampleTurn.SameCycle d (sample.flip d)
```

- `sample_no_multiple` · line 82 · unverified · axioms unavailable

```lean
lemma sample_no_multiple : ∀ d e, sampleTurn.SameCycle d e →
    sampleTurn.SameCycle (sample.flip d) (sample.flip e) → d = e
```

- `sample_vertices` · line 86 · unverified · axioms unavailable

```lean
lemma sample_vertices : 3 ≤ (orbits sampleTurn).card
```

- `sample_euler` · line 89 · unverified · axioms unavailable

```lean
lemma sample_euler : (orbits sampleTurn).card + (orbits ((sampleTurn * sampleFlip))).card = sample.size / 2 + 2
```

- `sample_faces_simple` · line 92 · unverified · axioms unavailable

```lean
lemma sample_faces_simple : ∀ d e, ((sampleTurn * sampleFlip)).SameCycle d e → sampleTurn.SameCycle d e → d = e
```

- `sample_degrees` · line 95 · unverified · axioms unavailable

```lean
lemma sample_degrees : ∀ d, degree sample d = 3 ∨ (degree sample d = 2 ∧
    ∃ e ∈ outside sample, sampleTurn.SameCycle d e)
```

- `sample_inside` · line 99 · unverified · axioms unavailable

```lean
lemma sample_inside : inside sample = {{1,34,36,6,3},{5,37,43,41,11,8},{10,39,47,18,15,13},{17,45,50,23,20},{22,48,53,30,27,25},{29,51,42,38,35,32},{40,44,52,49,46}}
```

- `sample_face_sizes` · line 102 · unverified · axioms unavailable

```lean
lemma sample_face_sizes : ∀ F ∈ inside sample, F.card = 5 ∨ F.card = 6
```

- `sample_pentagons` · line 107 · unverified · axioms unavailable

```lean
lemma sample_pentagons : ((inside sample).filter (fun F => F.card = 5)).card = 3
```

- `sample_rim` · line 110 · unverified · axioms unavailable

```lean
lemma sample_rim : ∃ d ∈ outside sample, ∃ F ∈ inside sample, F.card = 5 ∧ sample.flip d ∈ F
```

- `sample_word` · line 112 · unverified · axioms unavailable

```lean
lemma sample_word : ∃ d ∈ outside sample, boundaryWord sample d = boundary 2 ∨
    boundaryWord sample d = (boundary 2).reverse
```

- `sample_rank_zero` · line 124 · unverified · axioms unavailable

```lean
lemma sample_rank_zero : ∀ v d, ¬ sampleTurn.SameCycle v d →
    sampleRanks v d = 0 → d = sampleRoots v
```

- `sample_rank_step` · line 128 · unverified · axioms unavailable

```lean
lemma sample_rank_step : ∀ v d, ¬ sampleTurn.SameCycle v d →
    sampleRanks v d ≠ 0 →
    ¬ sampleTurn.SameCycle v (sampleParents v d) ∧
    sampleRanks v (sampleParents v d) < sampleRanks v d ∧
    avoiding sample v d (sampleParents v d) ∧
    avoiding sample v (sampleParents v d) d
```

- `sample_two_connected` · line 136 · unverified · axioms unavailable

```lean
lemma sample_two_connected : ∀ v d e, ¬ sampleTurn.SameCycle v d →
    ¬ sampleTurn.SameCycle v e → Relation.ReflTransGen (avoiding sample v) d e
```

- `sample_spare_vertex` · line 143 · unverified · axioms unavailable

```lean
lemma sample_spare_vertex : ∀ d e, ∃ v : Fin sample.size,
    ¬ sampleTurn.SameCycle v d ∧ ¬ sampleTurn.SameCycle v e
```

- `sample_connected` · line 147 · unverified · axioms unavailable

```lean
lemma sample_connected : ∀ d e, Relation.ReflTransGen (adjacent sample) d e
```

### [`Two0Wrap.lean`](lean/unverified/Two0Wrap.lean)

**unverified (not standalone, imports `Two0Data.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Two0Data'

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

### [`Two1.lean`](lean/unverified/Two1.lean)

**unverified (not standalone, imports `Two1Data.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Two1Data'

- `sample_isPatch` · line 5 · unverified · axioms unavailable

```lean
lemma sample_isPatch : IsPatch (boundary 2) sample
```

### [`Two1Data.lean`](lean/unverified/Two1Data.lean)

**unverified (not standalone, imports `OrbitCertificate.lean`, `Reach.lean`, `WalkInvariant.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Reach'

- `turn_label_invariant` · line 31 · unverified · axioms unavailable

```lean
lemma turn_label_invariant : ∀ d, turnLabel (sampleTurn d)=turnLabel d
```

- `turn_paths` · line 33 · unverified · axioms unavailable

```lean
lemma turn_paths : ∀ d, (sampleTurn^turnSteps d) d=turnRepresentative (turnLabel d)
```

- `turn_label_membership` · line 37 · unverified · axioms unavailable

```lean
lemma turn_label_membership : ∀ d e, turnLabel d=turnLabel e ↔ e∈turnOrbitTable d
```

- `turn_orbit_table` · line 39 · unverified · axioms unavailable

```lean
lemma turn_orbit_table (d : Fin 48) : orbit sampleTurn d=turnOrbitTable d
```

- `turn_sameCycle` · line 43 · unverified · axioms unavailable

```lean
lemma turn_sameCycle (d e : Fin 48) : sampleTurn.SameCycle d e ↔ e∈turnOrbitTable d
```

- `turn_orbits` · line 45 · unverified · axioms unavailable

```lean
lemma turn_orbits : orbits sampleTurn = {{0,1},{2,3},{4,5,6},{7,8},{9,10,11},{12,13},{14,15},{16,17,18},{19,20},{21,22,23},{24,25},{26,27},{28,29,30},{31,32},{33,34,35},{36,37,38},{39,40,41},{42,43,44},{45,46,47}}
```

- `face_label_invariant` · line 57 · unverified · axioms unavailable

```lean
lemma face_label_invariant : ∀ d, faceLabel (((sampleTurn * sampleFlip)) d)=faceLabel d
```

- `face_paths` · line 59 · unverified · axioms unavailable

```lean
lemma face_paths : ∀ d, (((sampleTurn * sampleFlip))^faceSteps d) d=faceRepresentative (faceLabel d)
```

- `face_label_membership` · line 63 · unverified · axioms unavailable

```lean
lemma face_label_membership : ∀ d e, faceLabel d=faceLabel e ↔ e∈faceOrbitTable d
```

- `face_orbit_table` · line 65 · unverified · axioms unavailable

```lean
lemma face_orbit_table (d : Fin 48) : orbit ((sampleTurn * sampleFlip)) d=faceOrbitTable d
```

- `face_sameCycle` · line 69 · unverified · axioms unavailable

```lean
lemma face_sameCycle (d e : Fin 48) : ((sampleTurn * sampleFlip)).SameCycle d e ↔ e∈faceOrbitTable d
```

- `face_orbits` · line 71 · unverified · axioms unavailable

```lean
lemma face_orbits : orbits ((sampleTurn * sampleFlip)) = {{0,2,4,7,9,12,14,16,19,21,24,26,28,31,33},{1,3,6,34,36},{5,8,11,37,40,43},{10,13,15,18,41},{17,20,23,39,44,46},{22,25,27,30,47},{29,32,35,38,42,45}}
```

- `sample_outside` · line 75 · unverified · axioms unavailable

```lean
lemma sample_outside : outside sample = faceOrbitTable 0
```

- `sample_flip` · line 78 · unverified · axioms unavailable

```lean
lemma sample_flip : ∀ d, sample.flip (sample.flip d) = d ∧ sample.flip d ≠ d
```

- `sample_no_loop` · line 79 · unverified · axioms unavailable

```lean
lemma sample_no_loop : ∀ d, ¬ sampleTurn.SameCycle d (sample.flip d)
```

- `sample_no_multiple` · line 82 · unverified · axioms unavailable

```lean
lemma sample_no_multiple : ∀ d e, sampleTurn.SameCycle d e →
    sampleTurn.SameCycle (sample.flip d) (sample.flip e) → d = e
```

- `sample_vertices` · line 86 · unverified · axioms unavailable

```lean
lemma sample_vertices : 3 ≤ (orbits sampleTurn).card
```

- `sample_euler` · line 89 · unverified · axioms unavailable

```lean
lemma sample_euler : (orbits sampleTurn).card + (orbits ((sampleTurn * sampleFlip))).card = sample.size / 2 + 2
```

- `sample_faces_simple` · line 92 · unverified · axioms unavailable

```lean
lemma sample_faces_simple : ∀ d e, ((sampleTurn * sampleFlip)).SameCycle d e → sampleTurn.SameCycle d e → d = e
```

- `sample_degrees` · line 95 · unverified · axioms unavailable

```lean
lemma sample_degrees : ∀ d, degree sample d = 3 ∨ (degree sample d = 2 ∧
    ∃ e ∈ outside sample, sampleTurn.SameCycle d e)
```

- `sample_inside` · line 99 · unverified · axioms unavailable

```lean
lemma sample_inside : inside sample = {{1,34,36,6,3},{5,37,43,40,11,8},{10,41,18,15,13},{17,39,44,46,23,20},{22,47,30,27,25},{29,45,42,38,35,32}}
```

- `sample_face_sizes` · line 102 · unverified · axioms unavailable

```lean
lemma sample_face_sizes : ∀ F ∈ inside sample, F.card = 5 ∨ F.card = 6
```

- `sample_pentagons` · line 107 · unverified · axioms unavailable

```lean
lemma sample_pentagons : ((inside sample).filter (fun F => F.card = 5)).card = 3
```

- `sample_rim` · line 110 · unverified · axioms unavailable

```lean
lemma sample_rim : ∃ d ∈ outside sample, ∃ F ∈ inside sample, F.card = 5 ∧ sample.flip d ∈ F
```

- `sample_word` · line 112 · unverified · axioms unavailable

```lean
lemma sample_word : ∃ d ∈ outside sample, boundaryWord sample d = boundary 2 ∨
    boundaryWord sample d = (boundary 2).reverse
```

- `sample_rank_zero` · line 124 · unverified · axioms unavailable

```lean
lemma sample_rank_zero : ∀ v d, ¬ sampleTurn.SameCycle v d →
    sampleRanks v d = 0 → d = sampleRoots v
```

- `sample_rank_step` · line 128 · unverified · axioms unavailable

```lean
lemma sample_rank_step : ∀ v d, ¬ sampleTurn.SameCycle v d →
    sampleRanks v d ≠ 0 →
    ¬ sampleTurn.SameCycle v (sampleParents v d) ∧
    sampleRanks v (sampleParents v d) < sampleRanks v d ∧
    avoiding sample v d (sampleParents v d) ∧
    avoiding sample v (sampleParents v d) d
```

- `sample_two_connected` · line 136 · unverified · axioms unavailable

```lean
lemma sample_two_connected : ∀ v d e, ¬ sampleTurn.SameCycle v d →
    ¬ sampleTurn.SameCycle v e → Relation.ReflTransGen (avoiding sample v) d e
```

- `sample_spare_vertex` · line 143 · unverified · axioms unavailable

```lean
lemma sample_spare_vertex : ∀ d e, ∃ v : Fin sample.size,
    ¬ sampleTurn.SameCycle v d ∧ ¬ sampleTurn.SameCycle v e
```

- `sample_connected` · line 147 · unverified · axioms unavailable

```lean
lemma sample_connected : ∀ d e, Relation.ReflTransGen (adjacent sample) d e
```

### [`Two2.lean`](lean/unverified/Two2.lean)

**unverified (not standalone, imports `Two2Data.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Two2Data'

- `sample_isPatch` · line 5 · unverified · axioms unavailable

```lean
lemma sample_isPatch : IsPatch (boundary 2) sample
```

### [`Two2Data.lean`](lean/unverified/Two2Data.lean)

**unverified (not standalone, imports `OrbitCertificate.lean`, `Reach.lean`, `WalkInvariant.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Reach'

- `turn_label_invariant` · line 31 · unverified · axioms unavailable

```lean
lemma turn_label_invariant : ∀ d, turnLabel (sampleTurn d)=turnLabel d
```

- `turn_paths` · line 33 · unverified · axioms unavailable

```lean
lemma turn_paths : ∀ d, (sampleTurn^turnSteps d) d=turnRepresentative (turnLabel d)
```

- `turn_label_membership` · line 37 · unverified · axioms unavailable

```lean
lemma turn_label_membership : ∀ d e, turnLabel d=turnLabel e ↔ e∈turnOrbitTable d
```

- `turn_orbit_table` · line 39 · unverified · axioms unavailable

```lean
lemma turn_orbit_table (d : Fin 54) : orbit sampleTurn d=turnOrbitTable d
```

- `turn_sameCycle` · line 43 · unverified · axioms unavailable

```lean
lemma turn_sameCycle (d e : Fin 54) : sampleTurn.SameCycle d e ↔ e∈turnOrbitTable d
```

- `turn_orbits` · line 45 · unverified · axioms unavailable

```lean
lemma turn_orbits : orbits sampleTurn = {{0,1},{2,3},{4,5,6},{7,8},{9,10,11},{12,13},{14,15},{16,17,18},{19,20},{21,22,23},{24,25},{26,27},{28,29,30},{31,32},{33,34,35},{36,37,38},{39,40,41},{42,43,44},{45,46,47},{48,49,50},{51,52,53}}
```

- `face_label_invariant` · line 57 · unverified · axioms unavailable

```lean
lemma face_label_invariant : ∀ d, faceLabel (((sampleTurn * sampleFlip)) d)=faceLabel d
```

- `face_paths` · line 59 · unverified · axioms unavailable

```lean
lemma face_paths : ∀ d, (((sampleTurn * sampleFlip))^faceSteps d) d=faceRepresentative (faceLabel d)
```

- `face_label_membership` · line 63 · unverified · axioms unavailable

```lean
lemma face_label_membership : ∀ d e, faceLabel d=faceLabel e ↔ e∈faceOrbitTable d
```

- `face_orbit_table` · line 65 · unverified · axioms unavailable

```lean
lemma face_orbit_table (d : Fin 54) : orbit ((sampleTurn * sampleFlip)) d=faceOrbitTable d
```

- `face_sameCycle` · line 69 · unverified · axioms unavailable

```lean
lemma face_sameCycle (d e : Fin 54) : ((sampleTurn * sampleFlip)).SameCycle d e ↔ e∈faceOrbitTable d
```

- `face_orbits` · line 71 · unverified · axioms unavailable

```lean
lemma face_orbits : orbits ((sampleTurn * sampleFlip)) = {{0,2,4,7,9,12,14,16,19,21,24,26,28,31,33},{1,3,6,34,36,39},{5,8,11,37,44},{10,13,15,18,42,47},{17,20,23,45,50},{22,25,27,30,48,53},{29,32,35,41,51},{38,40,43,46,49,52}}
```

- `sample_outside` · line 75 · unverified · axioms unavailable

```lean
lemma sample_outside : outside sample = faceOrbitTable 0
```

- `sample_flip` · line 78 · unverified · axioms unavailable

```lean
lemma sample_flip : ∀ d, sample.flip (sample.flip d) = d ∧ sample.flip d ≠ d
```

- `sample_no_loop` · line 79 · unverified · axioms unavailable

```lean
lemma sample_no_loop : ∀ d, ¬ sampleTurn.SameCycle d (sample.flip d)
```

- `sample_no_multiple` · line 82 · unverified · axioms unavailable

```lean
lemma sample_no_multiple : ∀ d e, sampleTurn.SameCycle d e →
    sampleTurn.SameCycle (sample.flip d) (sample.flip e) → d = e
```

- `sample_vertices` · line 86 · unverified · axioms unavailable

```lean
lemma sample_vertices : 3 ≤ (orbits sampleTurn).card
```

- `sample_euler` · line 89 · unverified · axioms unavailable

```lean
lemma sample_euler : (orbits sampleTurn).card + (orbits ((sampleTurn * sampleFlip))).card = sample.size / 2 + 2
```

- `sample_faces_simple` · line 92 · unverified · axioms unavailable

```lean
lemma sample_faces_simple : ∀ d e, ((sampleTurn * sampleFlip)).SameCycle d e → sampleTurn.SameCycle d e → d = e
```

- `sample_degrees` · line 95 · unverified · axioms unavailable

```lean
lemma sample_degrees : ∀ d, degree sample d = 3 ∨ (degree sample d = 2 ∧
    ∃ e ∈ outside sample, sampleTurn.SameCycle d e)
```

- `sample_inside` · line 99 · unverified · axioms unavailable

```lean
lemma sample_inside : inside sample = {{1,34,39,36,6,3},{5,37,44,11,8},{10,42,47,18,15,13},{17,45,50,23,20},{22,48,53,30,27,25},{29,51,41,35,32},{38,40,52,49,46,43}}
```

- `sample_face_sizes` · line 102 · unverified · axioms unavailable

```lean
lemma sample_face_sizes : ∀ F ∈ inside sample, F.card = 5 ∨ F.card = 6
```

- `sample_pentagons` · line 107 · unverified · axioms unavailable

```lean
lemma sample_pentagons : ((inside sample).filter (fun F => F.card = 5)).card = 3
```

- `sample_rim` · line 110 · unverified · axioms unavailable

```lean
lemma sample_rim : ∃ d ∈ outside sample, ∃ F ∈ inside sample, F.card = 5 ∧ sample.flip d ∈ F
```

- `sample_word` · line 112 · unverified · axioms unavailable

```lean
lemma sample_word : ∃ d ∈ outside sample, boundaryWord sample d = boundary 2 ∨
    boundaryWord sample d = (boundary 2).reverse
```

- `sample_rank_zero` · line 124 · unverified · axioms unavailable

```lean
lemma sample_rank_zero : ∀ v d, ¬ sampleTurn.SameCycle v d →
    sampleRanks v d = 0 → d = sampleRoots v
```

- `sample_rank_step` · line 128 · unverified · axioms unavailable

```lean
lemma sample_rank_step : ∀ v d, ¬ sampleTurn.SameCycle v d →
    sampleRanks v d ≠ 0 →
    ¬ sampleTurn.SameCycle v (sampleParents v d) ∧
    sampleRanks v (sampleParents v d) < sampleRanks v d ∧
    avoiding sample v d (sampleParents v d) ∧
    avoiding sample v (sampleParents v d) d
```

- `sample_two_connected` · line 136 · unverified · axioms unavailable

```lean
lemma sample_two_connected : ∀ v d e, ¬ sampleTurn.SameCycle v d →
    ¬ sampleTurn.SameCycle v e → Relation.ReflTransGen (avoiding sample v) d e
```

- `sample_spare_vertex` · line 143 · unverified · axioms unavailable

```lean
lemma sample_spare_vertex : ∀ d e, ∃ v : Fin sample.size,
    ¬ sampleTurn.SameCycle v d ∧ ¬ sampleTurn.SameCycle v e
```

- `sample_connected` · line 147 · unverified · axioms unavailable

```lean
lemma sample_connected : ∀ d e, Relation.ReflTransGen (adjacent sample) d e
```

### [`TwoProbe.lean`](lean/unverified/TwoProbe.lean)

**unverified (not standalone, imports `OrbitCertificate.lean`, `Reach.lean`, `WalkInvariant.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Reach'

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

### [`WalkInvariant.lean`](lean/unverified/WalkInvariant.lean)

**unverified (not standalone, imports `Basic.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Basic'

- `equiv_commutes_inverse` · line 12 · unverified · axioms unavailable

```lean
lemma equiv_commutes_inverse {α β : Type*} (h : α ≃ β) (r : Equiv.Perm α)
    (s : Equiv.Perm β) (hc : ∀ d, h (r d) = s (h d)) :
    ∀ d, h (r.symm d) = s.symm (h d)
```

- `walks_transport` · line 19 · unverified · axioms unavailable

```lean
lemma walks_transport (M N : MapData) (h : Fin M.size ≃ Fin N.size)
    (hf : ∀ d, h (M.flip d) = N.flip (h d))
    (ht : (∀ d, h (M.turn d) = N.turn (h d)) ∨
      (∀ d, h (M.turn d) = N.turn.symm (h d))) :
    ∀ n d e, walks M n d e = walks N n (h d) (h e)
```

- `isomorphic_walkTrace` · line 37 · unverified · axioms unavailable

```lean
lemma isomorphic_walkTrace (n : ℕ) {M N : MapData} (hMN : Isomorphic M N) :
    walkTrace n M = walkTrace n N
```

- `classTrace_mk` · line 50 · unverified · axioms unavailable

```lean
lemma classTrace_mk (word : List ℕ) (n : ℕ) (M : MapData) (h : IsPatch word M) :
    classTrace word n (Quot.mk _ ⟨M,h⟩) = walkTrace n M
```

### [`WeightedReduction.lean`](lean/unverified/WeightedReduction.lean)

**unverified (not standalone, imports `Arithmetic.lean`, `AutomorphismCounts.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'AutomorphismCounts'

- `class_weight_balance` · line 34 · unverified · axioms unavailable

```lean
lemma class_weight_balance {n : ℕ} (hn : 0<n) (c : Classes (boundary n)) :
    markedWeight n c+3*reflectionWeight n c+2*rotationWeight n c=6
```

- `weighted_class_count` · line 38 · unverified · axioms unavailable

```lean
lemma weighted_class_count {n : ℕ} (hn : 0<n) [Finite (Classes (boundary n))] :
    6*Nat.card (Classes (boundary n))=
      weightedMarkedTotal n+3*weightedReflectionTotal n+2*weightedRotationTotal n
```

- `main_of_symmetry_sums` · line 49 · unverified · axioms unavailable

```lean
lemma main_of_symmetry_sums
    (hfinite : ∀ n : ℕ, 0<n → Finite (Classes (boundary n)))
    (hm : ∀ n (hn : 0<n), letI := hfinite n hn; weightedMarkedTotal n=markedCount n)
    (hr : ∀ n (hn : 0<n), letI := hfinite n hn; weightedReflectionTotal n=reflectionCount n)
    (hz : ∀ n (hn : 0<n), letI := hfinite n hn; weightedRotationTotal n=n) :
    (∀ n : ℕ, 0<n → Finite (Classes (boundary n))) ∧
    series * ((1-PowerSeries.X)^4 * (1+PowerSeries.X)^2 * (1+PowerSeries.X+PowerSeries.X^2)) =
      (PowerSeries.X^7+PowerSeries.X^5+PowerSeries.X^4+2*PowerSeries.X^3+2*PowerSeries.X+1)*PowerSeries.X
```

### [`Salvage.lean`](lean/unverified/Salvage.lean)

**unverified — fails.**

First error

> 20-minute limit reached or process killed

- `length_side` · line 95 · unverified · axioms unavailable

```lean
lemma length_side (n : ℕ) : (side n).length = 2*n+1
```

- `length_boundary` · line 99 · unverified · axioms unavailable

```lean
lemma length_boundary (n : ℕ) : (boundary n).length = 6*n+3
```

- `length_boundaryWord` · line 103 · unverified · axioms unavailable

```lean
lemma length_boundaryWord (M : MapData) (d : Fin M.size) :
    (boundaryWord M d).length = (outside M).card
```

- `outside_card` · line 107 · unverified · axioms unavailable

```lean
lemma outside_card {n : ℕ} {M : MapData} (h : IsPatch (boundary n) M) :
    (outside M).card = 6*n+3
```

- `mem_orbit` · line 113 · unverified · axioms unavailable

```lean
lemma mem_orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (d e : Fin k) :
    e ∈ orbit r d ↔ r.SameCycle d e
```

- `mem_own_orbit` · line 117 · unverified · axioms unavailable

```lean
lemma mem_own_orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
    d ∈ orbit r d
```

- `orbit_mem_orbits` · line 121 · unverified · axioms unavailable

```lean
lemma orbit_mem_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
    orbit r d ∈ orbits r
```

- `orbit_eq_of_mem` · line 125 · unverified · axioms unavailable

```lean
lemma orbit_eq_of_mem {k : ℕ} (r : Equiv.Perm (Fin k)) (d e : Fin k)
    (h : e ∈ orbit r d) : orbit r e = orbit r d
```

- `orbits_disjoint` · line 131 · unverified · axioms unavailable

```lean
lemma orbits_disjoint {k : ℕ} (r : Equiv.Perm (Fin k))
    {A B : Finset (Fin k)} (ha : A ∈ orbits r) (hb : B ∈ orbits r) (hne : A ≠ B) :
    Disjoint A B
```

- `union_orbits` · line 140 · unverified · axioms unavailable

```lean
lemma union_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) :
    (orbits r).biUnion id = Finset.univ
```

- `sum_card_orbits` · line 146 · unverified · axioms unavailable

```lean
lemma sum_card_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) :
    ∑ F ∈ orbits r, F.card = k
```

- `face_counting` · line 153 · unverified · axioms unavailable

```lean
lemma face_counting (M : MapData) :
    (outside M).card + ∑ F ∈ inside M, F.card = M.size
```

- `interior_counting` · line 159 · unverified · axioms unavailable

```lean
lemma interior_counting {word : List ℕ} {M : MapData} (h : IsPatch word M) :
    ∑ F ∈ inside M, F.card =
      15 + 6 * ((inside M).filter (fun F => F.card = 6)).card
```

- `size_eq` · line 172 · unverified · axioms unavailable

```lean
lemma size_eq {n : ℕ} {M : MapData} (h : IsPatch (boundary n) M) :
    M.size = 6 * ((inside M).filter (fun F => F.card = 6)).card + 6*n + 18
```

- `size_lower_bound` · line 178 · unverified · axioms unavailable

```lean
lemma size_lower_bound {n : ℕ} {M : MapData} (h : IsPatch (boundary n) M) :
    6*n+18 ≤ M.size
```

- `finite_patches_of_bound` · line 183 · unverified · axioms unavailable

```lean
lemma finite_patches_of_bound (word : List ℕ) (B : ℕ)
    (hB : ∀ M, IsPatch word M → M.size ≤ B) : Finite {M // IsPatch word M}
```

- `finite_classes_of_bound` · line 200 · unverified · axioms unavailable

```lean
lemma finite_classes_of_bound (word : List ℕ) (B : ℕ)
    (hB : ∀ M, IsPatch word M → M.size ≤ B) : Finite (Classes word)
```

- `number_faces` · line 206 · unverified · axioms unavailable

```lean
lemma number_faces {word : List ℕ} {M : MapData} (h : IsPatch word M) :
    (orbits (face M)).card = ((inside M).filter (fun F => F.card = 6)).card + 4
```

- `number_vertices` · line 225 · unverified · axioms unavailable

```lean
lemma number_vertices {n : ℕ} {M : MapData} (h : IsPatch (boundary n) M) :
    (orbits M.turn).card = 2 * ((inside M).filter (fun F => F.card = 6)).card + 3*n+7
```

- `finite_classes_of_hexagon_bound` · line 233 · unverified · axioms unavailable

```lean
lemma finite_classes_of_hexagon_bound (n H : ℕ)
    (hh : ∀ M, IsPatch (boundary n) M →
      ((inside M).filter (fun F => F.card = 6)).card ≤ H) :
    Finite (Classes (boundary n))
```

- `isomorphic_size` · line 243 · unverified · axioms unavailable

```lean
lemma isomorphic_size {M N : MapData} (h : Isomorphic M N) : M.size = N.size
```

- `classSize_mk` · line 250 · unverified · axioms unavailable

```lean
lemma classSize_mk (word : List ℕ) (M : MapData) (h : IsPatch word M) :
    classSize word (Quot.mk _ ⟨M,h⟩) = M.size
```

- `bounded_of_finite_classes` · line 253 · unverified · axioms unavailable

```lean
lemma bounded_of_finite_classes (word : List ℕ) [Finite (Classes word)] :
    ∃ B : ℕ, ∀ M, IsPatch word M → M.size ≤ B
```

- `finite_classes_iff_bounded` · line 261 · unverified · axioms unavailable

```lean
lemma finite_classes_iff_bounded (word : List ℕ) :
    Finite (Classes word) ↔ ∃ B : ℕ, ∀ M, IsPatch word M → M.size ≤ B
```

- `finite_classes_iff_hexagon_bound` · line 270 · unverified · axioms unavailable

```lean
lemma finite_classes_iff_hexagon_bound (n : ℕ) :
    Finite (Classes (boundary n)) ↔
      ∃ H : ℕ, ∀ M, IsPatch (boundary n) M →
        ((inside M).filter (fun F => F.card = 6)).card ≤ H
```

- `reach_of_rank` · line 290 · unverified · axioms unavailable

```lean
lemma reach_of_rank {α : Type*} (r : α → α → Prop) (P : α → Prop)
    (root : α) (rank : α → ℕ) (parent : α → α)
    (hz : ∀ x, P x → rank x = 0 → x = root)
    (hs : ∀ x, P x → rank x ≠ 0 →
      P (parent x) ∧ rank (parent x) < rank x ∧ r x (parent x) ∧ r (parent x) x) :
    ∀ x, P x → Relation.ReflTransGen r x root ∧ Relation.ReflTransGen r root x
```

- `sample_flip` · line 333 · unverified · axioms unavailable

```lean
lemma sample_flip : ∀ d, sample.flip (sample.flip d) = d ∧ sample.flip d ≠ d
```

- `sample_no_loop` · line 334 · unverified · axioms unavailable

```lean
lemma sample_no_loop : ∀ d, ¬ sample.turn.SameCycle d (sample.flip d)
```

- `sample_no_multiple` · line 335 · unverified · axioms unavailable

```lean
lemma sample_no_multiple : ∀ d e, sample.turn.SameCycle d e →
    sample.turn.SameCycle (sample.flip d) (sample.flip e) → d = e
```

- `sample_vertices` · line 337 · unverified · axioms unavailable

```lean
lemma sample_vertices : (orbits sample.turn).card = 10
```

- `sample_euler` · line 338 · unverified · axioms unavailable

```lean
lemma sample_euler : (orbits sample.turn).card + (orbits (face sample)).card = sample.size / 2 + 2
```

- `sample_faces_simple` · line 339 · unverified · axioms unavailable

```lean
lemma sample_faces_simple : ∀ d e, (face sample).SameCycle d e → sample.turn.SameCycle d e → d = e
```

- `sample_degrees` · line 340 · unverified · axioms unavailable

```lean
lemma sample_degrees : ∀ d, degree sample d = 3 ∨ (degree sample d = 2 ∧
    ∃ e ∈ outside sample, sample.turn.SameCycle d e)
```

- `sample_inside` · line 342 · unverified · axioms unavailable

```lean
lemma sample_inside : inside sample =
    {({1,19,21,6,3} : Finset (Fin 24)), {5,22,13,10,8}, {12,23,20,17,15}}
```

- `sample_face_sizes` · line 344 · unverified · axioms unavailable

```lean
lemma sample_face_sizes : ∀ F ∈ inside sample, F.card = 5 ∨ F.card = 6
```

- `sample_pentagons` · line 349 · unverified · axioms unavailable

```lean
lemma sample_pentagons : ((inside sample).filter (fun F => F.card = 5)).card = 3
```

- `sample_rim` · line 350 · unverified · axioms unavailable

```lean
lemma sample_rim : ∃ d ∈ outside sample, ∃ F ∈ inside sample, F.card = 5 ∧ sample.flip d ∈ F
```

- `sample_word` · line 352 · unverified · axioms unavailable

```lean
lemma sample_word : ∃ d ∈ outside sample, boundaryWord sample d = boundary 1 ∨
    boundaryWord sample d = (boundary 1).reverse
```

- `sample_rank_zero` · line 361 · unverified · axioms unavailable

```lean
lemma sample_rank_zero : ∀ v d, ¬ sample.turn.SameCycle v d →
    sampleRanks v d = 0 → d = sampleRoots v
```

- `sample_rank_step` · line 364 · unverified · axioms unavailable

```lean
lemma sample_rank_step : ∀ v d, ¬ sample.turn.SameCycle v d →
    sampleRanks v d ≠ 0 →
    ¬ sample.turn.SameCycle v (sampleParents v d) ∧
    sampleRanks v (sampleParents v d) < sampleRanks v d ∧
    avoiding sample v d (sampleParents v d) ∧
    avoiding sample v (sampleParents v d) d
```

- `sample_two_connected` · line 373 · unverified · axioms unavailable

```lean
lemma sample_two_connected : ∀ v d e, ¬ sample.turn.SameCycle v d →
    ¬ sample.turn.SameCycle v e → Relation.ReflTransGen (avoiding sample v) d e
```

- `sample_spare_vertex` · line 381 · unverified · axioms unavailable

```lean
lemma sample_spare_vertex : ∀ d e, ∃ v : Fin sample.size,
    ¬ sample.turn.SameCycle v d ∧ ¬ sample.turn.SameCycle v e
```

- `sample_connected` · line 384 · unverified · axioms unavailable

```lean
lemma sample_connected : ∀ d e, Relation.ReflTransGen (adjacent sample) d e
```

- `sample_isPatch` · line 392 · unverified · axioms unavailable

```lean
lemma sample_isPatch : IsPatch (boundary 1) sample
```

- `classes_one_nonempty` · line 398 · unverified · axioms unavailable

```lean
lemma classes_one_nonempty : Nonempty (Classes (boundary 1))
```

- `mem_orbit` · line 410 · unverified · axioms unavailable

```lean
@[simp] lemma mem_orbit {k : ℕ} {r : Equiv.Perm (Fin k)} {d e : Fin k} :
    e ∈ orbit r d ↔ r.SameCycle d e
```

- `orbit_eq_iff` · line 415 · unverified · axioms unavailable

```lean
lemma orbit_eq_iff {k : ℕ} {r : Equiv.Perm (Fin k)} {d e : Fin k} :
    orbit r d = orbit r e ↔ r.SameCycle d e
```

- `orbit_mem_orbits` · line 427 · unverified · axioms unavailable

```lean
lemma orbit_mem_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
    orbit r d ∈ orbits r
```

- `sum_card_orbits` · line 433 · unverified · axioms unavailable

```lean
lemma sum_card_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) :
    ∑ S ∈ orbits r, S.card = k
```

- `isCycleOn_orbit` · line 451 · unverified · axioms unavailable

```lean
lemma isCycleOn_orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
    r.IsCycleOn (orbit r d : Set (Fin k))
```

- `count_boundaryWord` · line 458 · unverified · axioms unavailable

```lean
lemma count_boundaryWord (M : MapData) (d : Fin M.size) (hd : d ∈ outside M) :
    (boundaryWord M d).count 2 = ((outside M).filter (fun e => degree M e = 2)).card
```

- `count_degreeTwo` · line 487 · unverified · axioms unavailable

```lean
lemma count_degreeTwo (M : MapData)
    (hsimple : ∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e)
    (hboundary : ∀ d, degree M d = 2 → ∃ e ∈ outside M, M.turn.SameCycle d e) :
    ((outside M).filter (fun d => degree M d = 2)).card =
      ((orbits M.turn).filter (fun V => V.card = 2)).card
```

- `sum_card_add_filter` · line 508 · unverified · axioms unavailable

```lean
lemma sum_card_add_filter {k : ℕ} (S : Finset (Finset (Fin k))) (a : ℕ)
    (h : ∀ F ∈ S, F.card = a ∨ F.card = a + 1) :
    (∑ F ∈ S, F.card) + (S.filter (fun F => F.card = a)).card = (a + 1) * S.card
```

- `patch_boundary_count` · line 524 · unverified · axioms unavailable

```lean
lemma patch_boundary_count (word : List ℕ) (M : MapData) (h : IsPatch word M) :
    2 * word.count 2 = word.length + 3
```

- `degree_two_cycle` · line 574 · unverified · axioms unavailable

```lean
lemma degree_two_cycle {M : MapData} {d e : Fin M.size} (hd : degree M d = 2)
    (he : M.turn.SameCycle d e) : e = d ∨ e = M.turn d
```

- `degree_two_turn_twice` · line 585 · unverified · axioms unavailable

```lean
lemma degree_two_turn_twice {M : MapData} {d : Fin M.size} (hd : degree M d = 2) :
    M.turn (M.turn d) = d
```

- `degree_two_inverse` · line 591 · unverified · axioms unavailable

```lean
lemma degree_two_inverse {M : MapData} {d : Fin M.size} (hd : degree M d = 2) :
    M.turn.symm d = M.turn d
```

- `outside_apply` · line 596 · unverified · axioms unavailable

```lean
lemma outside_apply {M : MapData} {d : Fin M.size} (hd : d ∈ outside M) :
    face M d ∈ outside M
```

- `outside_symm_apply` · line 600 · unverified · axioms unavailable

```lean
lemma outside_symm_apply {M : MapData} {d : Fin M.size} (hd : d ∈ outside M) :
    (face M).symm d ∈ outside M
```

- `size_le_twice_boundary_of_degree_two` · line 604 · unverified · axioms unavailable

```lean
lemma size_le_twice_boundary_of_degree_two {word : List ℕ} {M : MapData}
    (hm : IsPatch word M) (hd : ∀ d ∈ outside M, degree M d = 2) :
    M.size ≤ 2 * (outside M).card
```

- `no_zero_patch` · line 649 · unverified · axioms unavailable

```lean
lemma no_zero_patch (M : MapData) : ¬ IsPatch (boundary 0) M
```

- `classes_zero_isEmpty` · line 669 · unverified · axioms unavailable

```lean
lemma classes_zero_isEmpty : IsEmpty (Classes (boundary 0))
```

- `map_perm_pow` · line 682 · unverified · axioms unavailable

```lean
lemma map_perm_pow {A B : Type*} (p : Equiv.Perm A) (q : Equiv.Perm B)
    (f : A → B) (h : ∀ a, f (p a) = q (f a)) (n : ℕ) (a : A) :
    f ((p^n) a) = (q^n) (f a)
```

- `map_perm_sameCycle` · line 689 · unverified · axioms unavailable

```lean
lemma map_perm_sameCycle {A B : Type*} [Finite A]
    (p : Equiv.Perm A) (q : Equiv.Perm B) (f : A → B)
    (h : ∀ a, f (p a) = q (f a)) {a b : A} (hab : p.SameCycle a b) :
    q.SameCycle (f a) (f b)
```

- `map_connected_surjective` · line 697 · unverified · axioms unavailable

```lean
lemma map_connected_surjective {M N : MapData}
    (hn : ∀ d e, Relation.ReflTransGen (adjacent N) d e)
    (f : Fin M.size → Fin N.size)
    (ht : ∀ d, f (M.turn d) = N.turn (f d))
    (hf : ∀ d, f (M.flip d) = N.flip (f d)) : Function.Surjective f
```

- `degree_sameCycle` · line 713 · unverified · axioms unavailable

```lean
lemma degree_sameCycle {M : MapData} {d e : Fin M.size}
    (h : M.turn.SameCycle d e) : degree M d = degree M e
```

- `degree_three_turn_thrice` · line 717 · unverified · axioms unavailable

```lean
lemma degree_three_turn_thrice {M : MapData} {d : Fin M.size} (hd : degree M d = 3) :
    M.turn (M.turn (M.turn d)) = d
```

- `degree_three_cycle` · line 723 · unverified · axioms unavailable

```lean
lemma degree_three_cycle {M : MapData} {d e : Fin M.size} (hd : degree M d = 3)
    (he : M.turn.SameCycle d e) : e=d ∨ e=M.turn d ∨ e=M.turn (M.turn d)
```

- `turn_ne_of_degree_gt_one` · line 735 · unverified · axioms unavailable

```lean
lemma turn_ne_of_degree_gt_one {M : MapData} {d : Fin M.size} (h : 1<degree M d) :
    M.turn d ≠ d
```

- `degree_three_inverse_ne` · line 753 · unverified · axioms unavailable

```lean
lemma degree_three_inverse_ne {M : MapData} {d : Fin M.size} (hd : degree M d=3) :
    M.turn d ≠ M.turn.symm d
```

- `pentagon_triangle_forces_three` · line 769 · unverified · axioms unavailable

```lean
lemma pentagon_triangle_forces_three {word : List ℕ} {M : MapData}
    (hM : IsPatch word M) (a b c : Fin M.size)
    (ha : degree M a=3) (hc : degree M c=3) (hab : M.turn a=b)
    (hbc : M.turn b=c ∨ M.turn (M.flip (M.turn b))=c)
    (hca : M.turn c=a ∨ M.turn (M.flip (M.turn c))=a) :
    M.turn b=c ∧ M.turn c=a
```

- `face_reverse` · line 793 · unverified · axioms unavailable

```lean
lemma face_reverse {word : List ℕ} {M : MapData} (hM : IsPatch word M) (d : Fin M.size) :
    face M (M.turn.symm d) = M.turn ((face M).symm d)
```

- `face_inner` · line 800 · unverified · axioms unavailable

```lean
lemma face_inner {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    {d : Fin M.size} (hd : degree M d=3) :
    face M (M.flip (M.turn d)) = M.turn.symm d
```

- `face_cycle_inside` · line 806 · unverified · axioms unavailable

```lean
lemma face_cycle_inside {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    {d : Fin M.size} (hd : d ∉ outside M) :
    (orbit (face M) d).card=5 ∨ (orbit (face M) d).card=6
```

- `interior_no_four_cycle` · line 815 · unverified · axioms unavailable

```lean
lemma interior_no_four_cycle {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    {d : Fin M.size} (hd : d ∉ outside M) : (face M^4) d ≠ d
```

- `turn_not_outside` · line 830 · unverified · axioms unavailable

```lean
lemma turn_not_outside {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    {d : Fin M.size} (hd : d ∈ outside M) : M.turn d ∉ outside M
```

- `inverse_turn_not_outside` · line 840 · unverified · axioms unavailable

```lean
lemma inverse_turn_not_outside {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    {d : Fin M.size} (hd : d ∈ outside M) : M.turn.symm d ∉ outside M
```

- `inward_degree_three` · line 846 · unverified · axioms unavailable

```lean
lemma inward_degree_three {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    {d : Fin M.size} (hd : d ∈ outside M) (hdeg : degree M d=3) :
    degree M (M.flip (M.turn d))=3
```

- `exists_firstFrame` · line 872 · unverified · axioms unavailable

```lean
lemma exists_firstFrame {M : MapData} (hM : IsPatch (boundary 1) M) :
    Nonempty (FirstFrame M)
```

- `corner_mem` · line 960 · unverified · axioms unavailable

```lean
lemma corner_mem (i : Fin 3) : B.corner i ∈ outside M
```

- `corner_degree` · line 961 · unverified · axioms unavailable

```lean
lemma corner_degree (i : Fin 3) : degree M (B.corner i)=3
```

- `inward_degree` · line 966 · unverified · axioms unavailable

```lean
lemma inward_degree {word : List ℕ} (hM : IsPatch word M) (i : Fin 3) :
    degree M (B.inward i)=3
```

- `previous` · line 969 · unverified · axioms unavailable

```lean
lemma previous (i : Fin 9) : (face M).symm (B.x (i+1)) = B.x i
```

- `reverse_step` · line 973 · unverified · axioms unavailable

```lean
lemma reverse_step {word : List ℕ} (hM : IsPatch word M) (i : Fin 9) :
    face M (M.turn.symm (B.x (i+1))) = M.turn (B.x i)
```

- `arc` · line 977 · unverified · axioms unavailable

```lean
lemma arc {word : List ℕ} (hM : IsPatch word M) (i : Fin 3) :
    (face M^4) (B.inward (i+1)) = M.turn (B.corner i)
```

- `power_eq` · line 1020 · unverified · axioms unavailable

```lean
lemma power_eq (k : ℕ) (hk : k<9) : (face M^k) (B.x 0)=B.x ⟨k,hk⟩
```

- `covers` · line 1030 · unverified · axioms unavailable

```lean
lemma covers (hcard : (outside M).card=9) {d : Fin M.size} (hd : d ∈ outside M) :
    ∃ i, B.x i=d
```

- `flip_boundary` · line 1038 · unverified · axioms unavailable

```lean
lemma flip_boundary (i : Fin 9) : M.flip (B.x i)=M.turn.symm (B.x (i+1))
```

- `reverse_samecycle` · line 1042 · unverified · axioms unavailable

```lean
lemma reverse_samecycle {word : List ℕ} (hM : IsPatch word M) :
    ∀ j : Fin 9, ∃ i : Fin 3,
      (face M).SameCycle (M.turn.symm (B.x j)) (M.turn (B.corner i))
```

- `rim_supplies_pentagon` · line 1090 · unverified · axioms unavailable

```lean
lemma rim_supplies_pentagon (hM : IsPatch (boundary 1) M) :
    ∃ i : Fin 3, (orbit (face M) (M.turn (B.corner i))).card=5
```

- `arc_alternatives` · line 1104 · unverified · axioms unavailable

```lean
lemma arc_alternatives {word : List ℕ} (hM : IsPatch word M) (i : Fin 3) :
    M.turn (B.inward i)=B.inward (i+1) ∨
    M.turn (M.flip (M.turn (B.inward i)))=B.inward (i+1)
```

- `arc_pentagon` · line 1125 · unverified · axioms unavailable

```lean
lemma arc_pentagon {word : List ℕ} (hM : IsPatch word M) (i : Fin 3)
    (hp : (orbit (face M) (M.turn (B.corner i))).card=5) :
    M.turn (B.inward i)=B.inward (i+1)
```

- `all_arcs_pentagonal` · line 1136 · unverified · axioms unavailable

```lean
lemma all_arcs_pentagonal {word : List ℕ} (hM : IsPatch word M)
    (hp : ∃ i : Fin 3, M.turn (B.inward i)=B.inward (i+1)) :
    ∀ i : Fin 3, M.turn (B.inward i)=B.inward (i+1)
```

- `inward_turn` · line 1187 · unverified · axioms unavailable

```lean
lemma inward_turn (hM : IsPatch (boundary 1) M) (i : Fin 3) :
    M.turn (B.inward i)=B.inward (i+1)
```

- `canonicalMap_turn` · line 1193 · unverified · axioms unavailable

```lean
lemma canonicalMap_turn (hM : IsPatch (boundary 1) M) :
    ∀ d, B.canonicalMap (CanonicalOne.map.turn d)=M.turn (B.canonicalMap d)
```

- `canonicalMap_flip` · line 1246 · unverified · axioms unavailable

```lean
lemma canonicalMap_flip (hM : IsPatch (boundary 1) M) :
    ∀ d, B.canonicalMap (CanonicalOne.map.flip d)=M.flip (B.canonicalMap d)
```

- `canonicalMap_surjective` · line 1320 · unverified · axioms unavailable

```lean
lemma canonicalMap_surjective (hM : IsPatch (boundary 1) M) : Function.Surjective B.canonicalMap
```

- `size_eq_twenty_four` · line 1324 · unverified · axioms unavailable

```lean
lemma size_eq_twenty_four (hM : IsPatch (boundary 1) M) : M.size=24
```

- `canonicalMap_bijective` · line 1330 · unverified · axioms unavailable

```lean
lemma canonicalMap_bijective (hM : IsPatch (boundary 1) M) : Function.Bijective B.canonicalMap
```

- `size_first_patch` · line 1340 · unverified · axioms unavailable

```lean
lemma size_first_patch {M : MapData} (hM : IsPatch (boundary 1) M) : M.size=24
```

- `finite_classes_one` · line 1344 · unverified · axioms unavailable

```lean
lemma finite_classes_one : Finite (Classes (boundary 1))
```

- `first_patches_isomorphic` · line 1347 · unverified · axioms unavailable

```lean
lemma first_patches_isomorphic {M N : MapData}
    (hM : IsPatch (boundary 1) M) (hN : IsPatch (boundary 1) N) : Isomorphic M N
```

- `classes_one_subsingleton` · line 1380 · unverified · axioms unavailable

```lean
lemma classes_one_subsingleton : Subsingleton (Classes (boundary 1))
```

- `card_classes_one` · line 1388 · unverified · axioms unavailable

```lean
lemma card_classes_one : Nat.card (Classes (boundary 1))=1
```

- `linearSeries_gf` · line 1407 · unverified · axioms unavailable

```lean
lemma linearSeries_gf : linearSeries * (1-X)^2 = X
```

- `cubicSeries_gf` · line 1421 · unverified · axioms unavailable

```lean
lemma cubicSeries_gf : cubicSeries * (1-X)^4 = X + 4*X^2 + X^3
```

- `epsilonSeries_gf` · line 1439 · unverified · axioms unavailable

```lean
lemma epsilonSeries_gf : epsilonSeries * (1-X^3) = X-X^2
```

- `evenSeries_gf` · line 1454 · unverified · axioms unavailable

```lean
lemma evenSeries_gf : evenSeries * (1-X^2)^2 = X^2+X^4
```

- `multiplesSeries_gf` · line 1464 · unverified · axioms unavailable

```lean
lemma multiplesSeries_gf : multiplesSeries * (1-X^3) = X^3
```

- `markedSeries_gf` · line 1478 · unverified · axioms unavailable

```lean
lemma markedSeries_gf : markedSeries * ((1-X)^4*(1+X+X^2)) =
    X*(X^4+2*X^3+6*X^2+2*X+1)
```

- `reflectionSeries_gf` · line 1498 · unverified · axioms unavailable

```lean
lemma reflectionSeries_gf : reflectionSeries * ((1-X)^2*(1+X)^2*(1+X+X^2)) =
    X*(2*X^5+3*X^4+4*X^3+4*X^2+4*X+1)
```

- `target_gf_of_explicit_fixed_counts` · line 1507 · unverified · axioms unavailable

```lean
lemma target_gf_of_explicit_fixed_counts (S : PowerSeries ℚ)
    (h : 6*S = markedSeries+3*reflectionSeries+2*linearSeries) :
    S*((1-X)^4*(1+X)^2*(1+X+X^2)) =
      (X^7+X^5+X^4+2*X^3+2*X+1)*X
```

- `coeff_markedSeries` · line 1527 · unverified · axioms unavailable

```lean
lemma coeff_markedSeries (n : ℕ) : coeff n markedSeries = (markedCount n : ℚ)
```

- `coeff_reflectionSeries` · line 1541 · unverified · axioms unavailable

```lean
lemma coeff_reflectionSeries (n : ℕ) : coeff n reflectionSeries = (reflectionCount n : ℚ)
```

- `coeff_nat_mul` · line 1549 · unverified · axioms unavailable

```lean
lemma coeff_nat_mul (c n : ℕ) (S : PowerSeries ℚ) :
    coeff n ((c:PowerSeries ℚ)*S) = (c:ℚ)*coeff n S
```

- `main_of_integer_counts` · line 1553 · unverified · axioms unavailable

```lean
lemma main_of_integer_counts
    (hc : ∀ n : ℕ, 0<n → 6*Nat.card (Classes (boundary n)) =
      markedCount n + 3*reflectionCount n + 2*n) :
    (∀ n : ℕ, 0<n → Finite (Classes (boundary n))) ∧
      series*((1-X)^4*(1+X)^2*(1+X+X^2)) =
        (X^7+X^5+X^4+2*X^3+2*X+1)*X
```

- `explicit_fixed_counts_of_target_gf` · line 1575 · unverified · axioms unavailable

```lean
lemma explicit_fixed_counts_of_target_gf (S : PowerSeries ℚ)
    (h : S*((1-X)^4*(1+X)^2*(1+X+X^2)) =
      (X^7+X^5+X^4+2*X^3+2*X+1)*X) :
    6*S = markedSeries+3*reflectionSeries+2*linearSeries
```

- `integer_counts_of_target_gf` · line 1590 · unverified · axioms unavailable

```lean
lemma integer_counts_of_target_gf
    (h : series*((1-X)^4*(1+X)^2*(1+X+X^2)) =
      (X^7+X^5+X^4+2*X^3+2*X+1)*X) :
    ∀ n : ℕ, 0<n → 6*Nat.card (Classes (boundary n)) =
      markedCount n + 3*reflectionCount n + 2*n
```

- `main_iff_integer_counts` · line 1602 · unverified · axioms unavailable

```lean
lemma main_iff_integer_counts :
    ((∀ n : ℕ, 0<n → Finite (Classes (boundary n))) ∧
      series*((1-X)^4*(1+X)^2*(1+X+X^2)) =
        (X^7+X^5+X^4+2*X^3+2*X+1)*X) ↔
    (∀ n : ℕ, 0<n → 6*Nat.card (Classes (boundary n)) =
      markedCount n + 3*reflectionCount n + 2*n)
```

- `residue_count_identity` · line 1626 · unverified · axioms unavailable

```lean
lemma residue_count_identity (r k : ℕ) (hr : r<6) :
    6*residueCount r k = markedCount (6*k+r)+3*reflectionCount (6*k+r)+2*(6*k+r)
```

- `integer_counts_iff_residue_counts` · line 1638 · unverified · axioms unavailable

```lean
lemma integer_counts_iff_residue_counts :
    (∀ n : ℕ, 0<n → 6*Nat.card (Classes (boundary n)) =
      markedCount n+3*reflectionCount n+2*n) ↔
    (∀ r k : ℕ, r<6 → 0<6*k+r →
      Nat.card (Classes (boundary (6*k+r))) = residueCount r k)
```

- `equiv_commutes_inverse` · line 1670 · unverified · axioms unavailable

```lean
lemma equiv_commutes_inverse {α β : Type*} (h : α ≃ β) (r : Equiv.Perm α)
    (s : Equiv.Perm β) (hc : ∀ d, h (r d) = s (h d)) :
    ∀ d, h (r.symm d) = s.symm (h d)
```

- `walks_transport` · line 1677 · unverified · axioms unavailable

```lean
lemma walks_transport (M N : MapData) (h : Fin M.size ≃ Fin N.size)
    (hf : ∀ d, h (M.flip d) = N.flip (h d))
    (ht : (∀ d, h (M.turn d) = N.turn (h d)) ∨
      (∀ d, h (M.turn d) = N.turn.symm (h d))) :
    ∀ n d e, walks M n d e = walks N n (h d) (h e)
```

- `isomorphic_walkTrace` · line 1695 · unverified · axioms unavailable

```lean
lemma isomorphic_walkTrace (n : ℕ) {M N : MapData} (hMN : Isomorphic M N) :
    walkTrace n M = walkTrace n N
```

- `classTrace_mk` · line 1708 · unverified · axioms unavailable

```lean
lemma classTrace_mk (word : List ℕ) (n : ℕ) (M : MapData) (h : IsPatch word M) :
    classTrace word n (Quot.mk _ ⟨M,h⟩) = walkTrace n M
```

- `sameCycle_iff_label` · line 1719 · unverified · axioms unavailable

```lean
lemma sameCycle_iff_label {k : ℕ} (f : Equiv.Perm (Fin k))
    (label : Fin k → ℕ) (representative : ℕ → Fin k) (steps : Fin k → ℕ)
    (hl : ∀ d, label (f d)=label d)
    (hp : ∀ d, (f^steps d) d=representative (label d)) (d e : Fin k) :
    f.SameCycle d e ↔ label d=label e
```

- `connected_maps_equal` · line 1747 · unverified · axioms unavailable

```lean
lemma connected_maps_equal {M N : MapData}
    (hc : ∀ d e, Relation.ReflTransGen (adjacent M) d e)
    (f g : Fin M.size → Fin N.size)
    (hft : ∀ d, f (M.turn d)=N.turn (f d))
    (hgt : ∀ d, g (M.turn d)=N.turn (g d))
    (hff : ∀ d, f (M.flip d)=N.flip (f d))
    (hgf : ∀ d, g (M.flip d)=N.flip (g d))
    (d : Fin M.size) (hd : f d=g d) : f=g
```

- `directIsomorphism_ext` · line 1770 · unverified · axioms unavailable

```lean
lemma directIsomorphism_ext {word : List ℕ} {M N : MapData} (hM : IsPatch word M)
    (f g : DirectIsomorphism M N) (d : Fin M.size) (hd : f.equiv d=g.equiv d) : f=g
```

- `finite_directIsomorphisms` · line 1780 · unverified · axioms unavailable

```lean
lemma finite_directIsomorphisms {word : List ℕ} {M N : MapData} (hM : IsPatch word M) :
    Finite (DirectIsomorphism M N)
```

- `directIsomorphism_count_le` · line 1786 · unverified · axioms unavailable

```lean
lemma directIsomorphism_count_le {word : List ℕ} {M N : MapData} (hM : IsPatch word M) :
    Nat.card (DirectIsomorphism M N) ≤ N.size
```

- `directIsomorphism_preserves_face` · line 1791 · unverified · axioms unavailable

```lean
lemma directIsomorphism_preserves_face {M N : MapData} (f : DirectIsomorphism M N)
    (d : Fin M.size) : f.equiv (face M d)=face N (f.equiv d)
```

- `directIsomorphism_preserves_degree` · line 1795 · unverified · axioms unavailable

```lean
lemma directIsomorphism_preserves_degree {M N : MapData} (f : DirectIsomorphism M N)
    (d : Fin M.size) : degree M d=degree N (f.equiv d)
```

- `boundaryWord_next` · line 1830 · unverified · axioms unavailable

```lean
lemma boundaryWord_next {M : MapData} {d : Fin M.size} (hd : d ∈ outside M) :
    boundaryWord M (face M d) = (boundaryWord M d).rotate 1
```

- `pairTwos_boundaryWord` · line 1843 · unverified · axioms unavailable

```lean
lemma pairTwos_boundaryWord {M : MapData} {d : Fin M.size} (hd : d ∈ outside M) :
    pairTwos (boundaryWord M d) = (breaks M).card
```

- `zip_count_path` · line 1882 · unverified · axioms unavailable

```lean
lemma zip_count_path (a b : ℕ) (w : List ℕ) :
    ((a::w).zip (w++[b])).count (2,2)=pathTwos a (w++[b])
```

- `pairTwos_cons` · line 1891 · unverified · axioms unavailable

```lean
lemma pairTwos_cons (a : ℕ) (w : List ℕ) :
    pairTwos (a::w)=pathTwos a (w++[a])
```

- `pathTwos_23` · line 1895 · unverified · axioms unavailable

```lean
lemma pathTwos_23 (a n : ℕ) (w : List ℕ) :
    pathTwos a ((List.replicate n [2,3]).flatten++w) =
    if n=0 then pathTwos a w else (if a=2 then 1 else 0)+pathTwos 3 w
```

- `pathTwos_32` · line 1906 · unverified · axioms unavailable

```lean
lemma pathTwos_32 (a n : ℕ) (w : List ℕ) :
    pathTwos a ((List.replicate n [3,2]).flatten++w) =
    if n=0 then pathTwos a w else pathTwos 2 w
```

- `pairTwos_boundary` · line 1917 · unverified · axioms unavailable

```lean
lemma pairTwos_boundary (n : ℕ) (hn : 0<n) : pairTwos (boundary n)=3
```

- `pairTwos_boundary_reverse` · line 1927 · unverified · axioms unavailable

```lean
lemma pairTwos_boundary_reverse (n : ℕ) (hn : 0<n) : pairTwos ((boundary n).reverse)=3
```

- `card_breaks` · line 1935 · unverified · axioms unavailable

```lean
lemma card_breaks {n : ℕ} {M : MapData} (hn : 0<n) (hM : IsPatch (boundary n) M) :
    (breaks M).card=3
```

- `maps_outside` · line 1960 · unverified · axioms unavailable

```lean
lemma maps_outside {d : Fin M.size} (hd : d ∈ outside M) : f.equiv d ∈ outside N
```

- `maps_breaks` · line 1965 · unverified · axioms unavailable

```lean
lemma maps_breaks {d : Fin M.size} (hd : d ∈ breaks M) : f.equiv d ∈ breaks N
```

- `ext` · line 1973 · unverified · axioms unavailable

```lean
lemma ext {word : List ℕ} (hM : IsPatch word M)
    (g : RimDirectIsomorphism M N) (d : Fin M.size) (hd : f.equiv d=g.equiv d) : f=g
```

- `mem_outside_iff` · line 1997 · unverified · axioms unavailable

```lean
lemma mem_outside_iff (d : Fin M.size) : f.equiv d ∈ outside N ↔ d ∈ outside M
```

- `image_orbit` · line 2003 · unverified · axioms unavailable

```lean
lemma image_orbit (d : Fin M.size) : (orbit (face M) d).image f.equiv=orbit (face N) (f.equiv d)
```

- `maps_inside` · line 2015 · unverified · axioms unavailable

```lean
lemma maps_inside {F : Finset (Fin M.size)} (hF : F ∈ inside M) : F.image f.equiv ∈ inside N
```

- `rim_direct_count_le_three` · line 2028 · unverified · axioms unavailable

```lean
lemma rim_direct_count_le_three {n : ℕ} {M N : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (hN : IsPatch (boundary n) N) :
    Nat.card (RimDirectIsomorphism M N) ≤ 3
```

- `fixedPointFree_perm_three` · line 2042 · unverified · axioms unavailable

```lean
lemma fixedPointFree_perm_three (p : Equiv.Perm (Fin 3))
    (h : ∀ a, p a≠a) : p^3=1
```

- `fixedPointFree_perm_card_three` · line 2047 · unverified · axioms unavailable

```lean
lemma fixedPointFree_perm_card_three {A : Type*} [Fintype A]
    (hc : Fintype.card A=3) (p : Equiv.Perm A) (h : ∀ a, p a≠a) : p^3=1
```

- `rim_direct_cube` · line 2063 · unverified · axioms unavailable

```lean
lemma rim_direct_cube {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimDirectIsomorphism M M) : f.equiv^3=1
```

- `rim_direct_no_fixed_dart` · line 2099 · unverified · axioms unavailable

```lean
lemma rim_direct_no_fixed_dart {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    (f : RimDirectIsomorphism M M) (hf : f.equiv≠1) (d : Fin M.size) : f.equiv d≠d
```

- `rim_direct_moves_pentagon` · line 2107 · unverified · axioms unavailable

```lean
lemma rim_direct_moves_pentagon {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimDirectIsomorphism M M) (hf : f.equiv≠1)
    (F : Finset (Fin M.size)) (hF : F.card=5) : F.image f.equiv≠F
```

- `fixedPointFree_perm_card_three_orbit` · line 2140 · unverified · axioms unavailable

```lean
lemma fixedPointFree_perm_card_three_orbit {A : Type*} [Fintype A]
    (hc : Fintype.card A=3) (p : Equiv.Perm A) (h : ∀ a, p a≠a) (a b : A) :
    ∃ j : ℕ, j<3 ∧ (p^j) a=b
```

- `maps_meetsRim` · line 2161 · unverified · axioms unavailable

```lean
lemma maps_meetsRim {M N : MapData} (f : RimDirectIsomorphism M N)
    {F : Finset (Fin M.size)} (hF : meetsRim M F) : meetsRim N (F.image f.equiv)
```

- `rotation_pentagons_on_rim` · line 2168 · unverified · axioms unavailable

```lean
lemma rotation_pentagons_on_rim {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimDirectIsomorphism M M) (hf : f.equiv≠1) :
    ∀ F ∈ inside M, F.card=5 → meetsRim M F
```

- `commuting_power_at` · line 2204 · unverified · axioms unavailable

```lean
lemma commuting_power_at {A : Type*} (p q : Equiv.Perm A)
    (hcomm : ∀ a, q (p a)=p (q a)) (d : A) (k : ℕ) (hk : q d=(p^k) d)
    (j : ℕ) : (q^j) d=(p^(j*k)) d
```

- `rim_direct_boundary_shift` · line 2215 · unverified · axioms unavailable

```lean
lemma rim_direct_boundary_shift {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimDirectIsomorphism M M)
    {d : Fin M.size} (hd : d ∈ outside M) :
    f.equiv d=d ∨ f.equiv d=(face M^(2*n+1)) d ∨ f.equiv d=(face M^(2*(2*n+1))) d
```

- `nontrivial_rim_direct_boundary_shift` · line 2245 · unverified · axioms unavailable

```lean
lemma nontrivial_rim_direct_boundary_shift {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimDirectIsomorphism M M) (hf : f.equiv≠1)
    {d : Fin M.size} (hd : d ∈ outside M) :
    f.equiv d=(face M^(2*n+1)) d ∨ f.equiv d=(face M^(2*(2*n+1))) d
```

- `orbit_card_transport` · line 2259 · unverified · axioms unavailable

```lean
lemma orbit_card_transport {a b : ℕ} (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b))
    (f : Fin a ≃ Fin b) (hf : ∀ d, f (p d)=q (f d)) (d : Fin a) :
    (orbit p d).card=(orbit q (f d)).card
```

- `orbit_inverse` · line 2281 · unverified · axioms unavailable

```lean
lemma orbit_inverse {k : ℕ} (p : Equiv.Perm (Fin k)) (d : Fin k) :
    orbit p.symm d=orbit p d
```

- `flip_inverse` · line 2287 · unverified · axioms unavailable

```lean
lemma flip_inverse {word : List ℕ} {M : MapData} (hM : IsPatch word M) : M.flip.symm=M.flip
```

- `isomorphic_pentagonEdgeCount` · line 2297 · unverified · axioms unavailable

```lean
lemma isomorphic_pentagonEdgeCount {word : List ℕ} {M N : MapData}
    (hN : IsPatch word N) (h : Isomorphic M N) : pentagonEdgeCount M=pentagonEdgeCount N
```

- `classPentagonEdgeCount_mk` · line 2335 · unverified · axioms unavailable

```lean
lemma classPentagonEdgeCount_mk (word : List ℕ) (M : MapData) (hM : IsPatch word M) :
    classPentagonEdgeCount word (Quot.mk _ ⟨M,hM⟩)=pentagonEdgeCount M
```

- `turn_label_invariant` · line 2370 · unverified · axioms unavailable

```lean
lemma turn_label_invariant : ∀ d, turnLabel (sampleTurn d)=turnLabel d
```

- `turn_paths` · line 2372 · unverified · axioms unavailable

```lean
lemma turn_paths : ∀ d, (sampleTurn^turnSteps d) d=turnRepresentative (turnLabel d)
```

- `turn_label_membership` · line 2376 · unverified · axioms unavailable

```lean
lemma turn_label_membership : ∀ d e, turnLabel d=turnLabel e ↔ e∈turnOrbitTable d
```

- `turn_orbit_table` · line 2378 · unverified · axioms unavailable

```lean
lemma turn_orbit_table (d : Fin 54) : orbit sampleTurn d=turnOrbitTable d
```

- `turn_sameCycle` · line 2382 · unverified · axioms unavailable

```lean
lemma turn_sameCycle (d e : Fin 54) : sampleTurn.SameCycle d e ↔ e∈turnOrbitTable d
```

- `turn_orbits` · line 2384 · unverified · axioms unavailable

```lean
lemma turn_orbits : orbits sampleTurn = {{0,1},{2,3},{4,5,6},{7,8},{9,10,11},{12,13},{14,15},{16,17,18},{19,20},{21,22,23},{24,25},{26,27},{28,29,30},{31,32},{33,34,35},{36,37,38},{39,40,41},{42,43,44},{45,46,47},{48,49,50},{51,52,53}}
```

- `face_label_invariant` · line 2396 · unverified · axioms unavailable

```lean
lemma face_label_invariant : ∀ d, faceLabel (((sampleTurn * sampleFlip)) d)=faceLabel d
```

- `face_paths` · line 2398 · unverified · axioms unavailable

```lean
lemma face_paths : ∀ d, (((sampleTurn * sampleFlip))^faceSteps d) d=faceRepresentative (faceLabel d)
```

- `face_label_membership` · line 2402 · unverified · axioms unavailable

```lean
lemma face_label_membership : ∀ d e, faceLabel d=faceLabel e ↔ e∈faceOrbitTable d
```

- `face_orbit_table` · line 2404 · unverified · axioms unavailable

```lean
lemma face_orbit_table (d : Fin 54) : orbit ((sampleTurn * sampleFlip)) d=faceOrbitTable d
```

- `face_sameCycle` · line 2408 · unverified · axioms unavailable

```lean
lemma face_sameCycle (d e : Fin 54) : ((sampleTurn * sampleFlip)).SameCycle d e ↔ e∈faceOrbitTable d
```

- `face_orbits` · line 2410 · unverified · axioms unavailable

```lean
lemma face_orbits : orbits ((sampleTurn * sampleFlip)) = {{0,2,4,7,9,12,14,16,19,21,24,26,28,31,33},{1,3,6,34,36},{5,8,11,37,41,43},{10,13,15,18,39,47},{17,20,23,45,50},{22,25,27,30,48,53},{29,32,35,38,42,51},{40,44,46,49,52}}
```

- `sample_outside` · line 2414 · unverified · axioms unavailable

```lean
lemma sample_outside : outside sample = faceOrbitTable 0
```

- `sample_flip` · line 2417 · unverified · axioms unavailable

```lean
lemma sample_flip : ∀ d, sample.flip (sample.flip d) = d ∧ sample.flip d ≠ d
```

- `sample_no_loop` · line 2418 · unverified · axioms unavailable

```lean
lemma sample_no_loop : ∀ d, ¬ sampleTurn.SameCycle d (sample.flip d)
```

- `sample_no_multiple` · line 2421 · unverified · axioms unavailable

```lean
lemma sample_no_multiple : ∀ d e, sampleTurn.SameCycle d e →
    sampleTurn.SameCycle (sample.flip d) (sample.flip e) → d = e
```

- `sample_vertices` · line 2425 · unverified · axioms unavailable

```lean
lemma sample_vertices : 3 ≤ (orbits sampleTurn).card
```

- `sample_euler` · line 2428 · unverified · axioms unavailable

```lean
lemma sample_euler : (orbits sampleTurn).card + (orbits ((sampleTurn * sampleFlip))).card = sample.size / 2 + 2
```

- `sample_faces_simple` · line 2431 · unverified · axioms unavailable

```lean
lemma sample_faces_simple : ∀ d e, ((sampleTurn * sampleFlip)).SameCycle d e → sampleTurn.SameCycle d e → d = e
```

- `sample_degrees` · line 2434 · unverified · axioms unavailable

```lean
lemma sample_degrees : ∀ d, degree sample d = 3 ∨ (degree sample d = 2 ∧
    ∃ e ∈ outside sample, sampleTurn.SameCycle d e)
```

- `sample_inside` · line 2438 · unverified · axioms unavailable

```lean
lemma sample_inside : inside sample = {{1,34,36,6,3},{5,37,43,41,11,8},{10,39,47,18,15,13},{17,45,50,23,20},{22,48,53,30,27,25},{29,51,42,38,35,32},{40,44,52,49,46}}
```

- `sample_face_sizes` · line 2441 · unverified · axioms unavailable

```lean
lemma sample_face_sizes : ∀ F ∈ inside sample, F.card = 5 ∨ F.card = 6
```

- `sample_pentagons` · line 2446 · unverified · axioms unavailable

```lean
lemma sample_pentagons : ((inside sample).filter (fun F => F.card = 5)).card = 3
```

- `sample_rim` · line 2449 · unverified · axioms unavailable

```lean
lemma sample_rim : ∃ d ∈ outside sample, ∃ F ∈ inside sample, F.card = 5 ∧ sample.flip d ∈ F
```

- `sample_word` · line 2451 · unverified · axioms unavailable

```lean
lemma sample_word : ∃ d ∈ outside sample, boundaryWord sample d = boundary 2 ∨
    boundaryWord sample d = (boundary 2).reverse
```

- `sample_rank_zero` · line 2463 · unverified · axioms unavailable

```lean
lemma sample_rank_zero : ∀ v d, ¬ sampleTurn.SameCycle v d →
    sampleRanks v d = 0 → d = sampleRoots v
```

- `sample_rank_step` · line 2467 · unverified · axioms unavailable

```lean
lemma sample_rank_step : ∀ v d, ¬ sampleTurn.SameCycle v d →
    sampleRanks v d ≠ 0 →
    ¬ sampleTurn.SameCycle v (sampleParents v d) ∧
    sampleRanks v (sampleParents v d) < sampleRanks v d ∧
    avoiding sample v d (sampleParents v d) ∧
    avoiding sample v (sampleParents v d) d
```

- `sample_two_connected` · line 2475 · unverified · axioms unavailable

```lean
lemma sample_two_connected : ∀ v d e, ¬ sampleTurn.SameCycle v d →
    ¬ sampleTurn.SameCycle v e → Relation.ReflTransGen (avoiding sample v) d e
```

- `sample_spare_vertex` · line 2482 · unverified · axioms unavailable

```lean
lemma sample_spare_vertex : ∀ d e, ∃ v : Fin sample.size,
    ¬ sampleTurn.SameCycle v d ∧ ¬ sampleTurn.SameCycle v e
```

- `sample_connected` · line 2486 · unverified · axioms unavailable

```lean
lemma sample_connected : ∀ d e, Relation.ReflTransGen (adjacent sample) d e
```

- `sample_isPatch` · line 2502 · unverified · axioms unavailable

```lean
lemma sample_isPatch : IsPatch (boundary 2) sample
```

- `turn_label_invariant` · line 2541 · unverified · axioms unavailable

```lean
lemma turn_label_invariant : ∀ d, turnLabel (sampleTurn d)=turnLabel d
```

- `turn_paths` · line 2543 · unverified · axioms unavailable

```lean
lemma turn_paths : ∀ d, (sampleTurn^turnSteps d) d=turnRepresentative (turnLabel d)
```

- `turn_label_membership` · line 2547 · unverified · axioms unavailable

```lean
lemma turn_label_membership : ∀ d e, turnLabel d=turnLabel e ↔ e∈turnOrbitTable d
```

- `turn_orbit_table` · line 2549 · unverified · axioms unavailable

```lean
lemma turn_orbit_table (d : Fin 48) : orbit sampleTurn d=turnOrbitTable d
```

- `turn_sameCycle` · line 2553 · unverified · axioms unavailable

```lean
lemma turn_sameCycle (d e : Fin 48) : sampleTurn.SameCycle d e ↔ e∈turnOrbitTable d
```

- `turn_orbits` · line 2555 · unverified · axioms unavailable

```lean
lemma turn_orbits : orbits sampleTurn = {{0,1},{2,3},{4,5,6},{7,8},{9,10,11},{12,13},{14,15},{16,17,18},{19,20},{21,22,23},{24,25},{26,27},{28,29,30},{31,32},{33,34,35},{36,37,38},{39,40,41},{42,43,44},{45,46,47}}
```

- `face_label_invariant` · line 2567 · unverified · axioms unavailable

```lean
lemma face_label_invariant : ∀ d, faceLabel (((sampleTurn * sampleFlip)) d)=faceLabel d
```

- `face_paths` · line 2569 · unverified · axioms unavailable

```lean
lemma face_paths : ∀ d, (((sampleTurn * sampleFlip))^faceSteps d) d=faceRepresentative (faceLabel d)
```

- `face_label_membership` · line 2573 · unverified · axioms unavailable

```lean
lemma face_label_membership : ∀ d e, faceLabel d=faceLabel e ↔ e∈faceOrbitTable d
```

- `face_orbit_table` · line 2575 · unverified · axioms unavailable

```lean
lemma face_orbit_table (d : Fin 48) : orbit ((sampleTurn * sampleFlip)) d=faceOrbitTable d
```

- `face_sameCycle` · line 2579 · unverified · axioms unavailable

```lean
lemma face_sameCycle (d e : Fin 48) : ((sampleTurn * sampleFlip)).SameCycle d e ↔ e∈faceOrbitTable d
```

- `face_orbits` · line 2581 · unverified · axioms unavailable

```lean
lemma face_orbits : orbits ((sampleTurn * sampleFlip)) = {{0,2,4,7,9,12,14,16,19,21,24,26,28,31,33},{1,3,6,34,36},{5,8,11,37,40,43},{10,13,15,18,41},{17,20,23,39,44,46},{22,25,27,30,47},{29,32,35,38,42,45}}
```

- `sample_outside` · line 2585 · unverified · axioms unavailable

```lean
lemma sample_outside : outside sample = faceOrbitTable 0
```

- `sample_flip` · line 2588 · unverified · axioms unavailable

```lean
lemma sample_flip : ∀ d, sample.flip (sample.flip d) = d ∧ sample.flip d ≠ d
```

- `sample_no_loop` · line 2589 · unverified · axioms unavailable

```lean
lemma sample_no_loop : ∀ d, ¬ sampleTurn.SameCycle d (sample.flip d)
```

- `sample_no_multiple` · line 2592 · unverified · axioms unavailable

```lean
lemma sample_no_multiple : ∀ d e, sampleTurn.SameCycle d e →
    sampleTurn.SameCycle (sample.flip d) (sample.flip e) → d = e
```

- `sample_vertices` · line 2596 · unverified · axioms unavailable

```lean
lemma sample_vertices : 3 ≤ (orbits sampleTurn).card
```

- `sample_euler` · line 2599 · unverified · axioms unavailable

```lean
lemma sample_euler : (orbits sampleTurn).card + (orbits ((sampleTurn * sampleFlip))).card = sample.size / 2 + 2
```

- `sample_faces_simple` · line 2602 · unverified · axioms unavailable

```lean
lemma sample_faces_simple : ∀ d e, ((sampleTurn * sampleFlip)).SameCycle d e → sampleTurn.SameCycle d e → d = e
```

- `sample_degrees` · line 2605 · unverified · axioms unavailable

```lean
lemma sample_degrees : ∀ d, degree sample d = 3 ∨ (degree sample d = 2 ∧
    ∃ e ∈ outside sample, sampleTurn.SameCycle d e)
```

- `sample_inside` · line 2609 · unverified · axioms unavailable

```lean
lemma sample_inside : inside sample = {{1,34,36,6,3},{5,37,43,40,11,8},{10,41,18,15,13},{17,39,44,46,23,20},{22,47,30,27,25},{29,45,42,38,35,32}}
```

- `sample_face_sizes` · line 2612 · unverified · axioms unavailable

```lean
lemma sample_face_sizes : ∀ F ∈ inside sample, F.card = 5 ∨ F.card = 6
```

- `sample_pentagons` · line 2617 · unverified · axioms unavailable

```lean
lemma sample_pentagons : ((inside sample).filter (fun F => F.card = 5)).card = 3
```

- `sample_rim` · line 2620 · unverified · axioms unavailable

```lean
lemma sample_rim : ∃ d ∈ outside sample, ∃ F ∈ inside sample, F.card = 5 ∧ sample.flip d ∈ F
```

- `sample_word` · line 2622 · unverified · axioms unavailable

```lean
lemma sample_word : ∃ d ∈ outside sample, boundaryWord sample d = boundary 2 ∨
    boundaryWord sample d = (boundary 2).reverse
```

- `sample_rank_zero` · line 2634 · unverified · axioms unavailable

```lean
lemma sample_rank_zero : ∀ v d, ¬ sampleTurn.SameCycle v d →
    sampleRanks v d = 0 → d = sampleRoots v
```

- `sample_rank_step` · line 2638 · unverified · axioms unavailable

```lean
lemma sample_rank_step : ∀ v d, ¬ sampleTurn.SameCycle v d →
    sampleRanks v d ≠ 0 →
    ¬ sampleTurn.SameCycle v (sampleParents v d) ∧
    sampleRanks v (sampleParents v d) < sampleRanks v d ∧
    avoiding sample v d (sampleParents v d) ∧
    avoiding sample v (sampleParents v d) d
```

- `sample_two_connected` · line 2646 · unverified · axioms unavailable

```lean
lemma sample_two_connected : ∀ v d e, ¬ sampleTurn.SameCycle v d →
    ¬ sampleTurn.SameCycle v e → Relation.ReflTransGen (avoiding sample v) d e
```

- `sample_spare_vertex` · line 2653 · unverified · axioms unavailable

```lean
lemma sample_spare_vertex : ∀ d e, ∃ v : Fin sample.size,
    ¬ sampleTurn.SameCycle v d ∧ ¬ sampleTurn.SameCycle v e
```

- `sample_connected` · line 2657 · unverified · axioms unavailable

```lean
lemma sample_connected : ∀ d e, Relation.ReflTransGen (adjacent sample) d e
```

- `sample_isPatch` · line 2673 · unverified · axioms unavailable

```lean
lemma sample_isPatch : IsPatch (boundary 2) sample
```

- `turn_label_invariant` · line 2712 · unverified · axioms unavailable

```lean
lemma turn_label_invariant : ∀ d, turnLabel (sampleTurn d)=turnLabel d
```

- `turn_paths` · line 2714 · unverified · axioms unavailable

```lean
lemma turn_paths : ∀ d, (sampleTurn^turnSteps d) d=turnRepresentative (turnLabel d)
```

- `turn_label_membership` · line 2718 · unverified · axioms unavailable

```lean
lemma turn_label_membership : ∀ d e, turnLabel d=turnLabel e ↔ e∈turnOrbitTable d
```

- `turn_orbit_table` · line 2720 · unverified · axioms unavailable

```lean
lemma turn_orbit_table (d : Fin 54) : orbit sampleTurn d=turnOrbitTable d
```

- `turn_sameCycle` · line 2724 · unverified · axioms unavailable

```lean
lemma turn_sameCycle (d e : Fin 54) : sampleTurn.SameCycle d e ↔ e∈turnOrbitTable d
```

- `turn_orbits` · line 2726 · unverified · axioms unavailable

```lean
lemma turn_orbits : orbits sampleTurn = {{0,1},{2,3},{4,5,6},{7,8},{9,10,11},{12,13},{14,15},{16,17,18},{19,20},{21,22,23},{24,25},{26,27},{28,29,30},{31,32},{33,34,35},{36,37,38},{39,40,41},{42,43,44},{45,46,47},{48,49,50},{51,52,53}}
```

- `face_label_invariant` · line 2738 · unverified · axioms unavailable

```lean
lemma face_label_invariant : ∀ d, faceLabel (((sampleTurn * sampleFlip)) d)=faceLabel d
```

- `face_paths` · line 2740 · unverified · axioms unavailable

```lean
lemma face_paths : ∀ d, (((sampleTurn * sampleFlip))^faceSteps d) d=faceRepresentative (faceLabel d)
```

- `face_label_membership` · line 2744 · unverified · axioms unavailable

```lean
lemma face_label_membership : ∀ d e, faceLabel d=faceLabel e ↔ e∈faceOrbitTable d
```

- `face_orbit_table` · line 2746 · unverified · axioms unavailable

```lean
lemma face_orbit_table (d : Fin 54) : orbit ((sampleTurn * sampleFlip)) d=faceOrbitTable d
```

- `face_sameCycle` · line 2750 · unverified · axioms unavailable

```lean
lemma face_sameCycle (d e : Fin 54) : ((sampleTurn * sampleFlip)).SameCycle d e ↔ e∈faceOrbitTable d
```

- `face_orbits` · line 2752 · unverified · axioms unavailable

```lean
lemma face_orbits : orbits ((sampleTurn * sampleFlip)) = {{0,2,4,7,9,12,14,16,19,21,24,26,28,31,33},{1,3,6,34,36,39},{5,8,11,37,44},{10,13,15,18,42,47},{17,20,23,45,50},{22,25,27,30,48,53},{29,32,35,41,51},{38,40,43,46,49,52}}
```

- `sample_outside` · line 2756 · unverified · axioms unavailable

```lean
lemma sample_outside : outside sample = faceOrbitTable 0
```

- `sample_flip` · line 2759 · unverified · axioms unavailable

```lean
lemma sample_flip : ∀ d, sample.flip (sample.flip d) = d ∧ sample.flip d ≠ d
```

- `sample_no_loop` · line 2760 · unverified · axioms unavailable

```lean
lemma sample_no_loop : ∀ d, ¬ sampleTurn.SameCycle d (sample.flip d)
```

- `sample_no_multiple` · line 2763 · unverified · axioms unavailable

```lean
lemma sample_no_multiple : ∀ d e, sampleTurn.SameCycle d e →
    sampleTurn.SameCycle (sample.flip d) (sample.flip e) → d = e
```

- `sample_vertices` · line 2767 · unverified · axioms unavailable

```lean
lemma sample_vertices : 3 ≤ (orbits sampleTurn).card
```

- `sample_euler` · line 2770 · unverified · axioms unavailable

```lean
lemma sample_euler : (orbits sampleTurn).card + (orbits ((sampleTurn * sampleFlip))).card = sample.size / 2 + 2
```

- `sample_faces_simple` · line 2773 · unverified · axioms unavailable

```lean
lemma sample_faces_simple : ∀ d e, ((sampleTurn * sampleFlip)).SameCycle d e → sampleTurn.SameCycle d e → d = e
```

- `sample_degrees` · line 2776 · unverified · axioms unavailable

```lean
lemma sample_degrees : ∀ d, degree sample d = 3 ∨ (degree sample d = 2 ∧
    ∃ e ∈ outside sample, sampleTurn.SameCycle d e)
```

- `sample_inside` · line 2780 · unverified · axioms unavailable

```lean
lemma sample_inside : inside sample = {{1,34,39,36,6,3},{5,37,44,11,8},{10,42,47,18,15,13},{17,45,50,23,20},{22,48,53,30,27,25},{29,51,41,35,32},{38,40,52,49,46,43}}
```

- `sample_face_sizes` · line 2783 · unverified · axioms unavailable

```lean
lemma sample_face_sizes : ∀ F ∈ inside sample, F.card = 5 ∨ F.card = 6
```

- `sample_pentagons` · line 2788 · unverified · axioms unavailable

```lean
lemma sample_pentagons : ((inside sample).filter (fun F => F.card = 5)).card = 3
```

- `sample_rim` · line 2791 · unverified · axioms unavailable

```lean
lemma sample_rim : ∃ d ∈ outside sample, ∃ F ∈ inside sample, F.card = 5 ∧ sample.flip d ∈ F
```

- `sample_word` · line 2793 · unverified · axioms unavailable

```lean
lemma sample_word : ∃ d ∈ outside sample, boundaryWord sample d = boundary 2 ∨
    boundaryWord sample d = (boundary 2).reverse
```

- `sample_rank_zero` · line 2805 · unverified · axioms unavailable

```lean
lemma sample_rank_zero : ∀ v d, ¬ sampleTurn.SameCycle v d →
    sampleRanks v d = 0 → d = sampleRoots v
```

- `sample_rank_step` · line 2809 · unverified · axioms unavailable

```lean
lemma sample_rank_step : ∀ v d, ¬ sampleTurn.SameCycle v d →
    sampleRanks v d ≠ 0 →
    ¬ sampleTurn.SameCycle v (sampleParents v d) ∧
    sampleRanks v (sampleParents v d) < sampleRanks v d ∧
    avoiding sample v d (sampleParents v d) ∧
    avoiding sample v (sampleParents v d) d
```

- `sample_two_connected` · line 2817 · unverified · axioms unavailable

```lean
lemma sample_two_connected : ∀ v d e, ¬ sampleTurn.SameCycle v d →
    ¬ sampleTurn.SameCycle v e → Relation.ReflTransGen (avoiding sample v) d e
```

- `sample_spare_vertex` · line 2824 · unverified · axioms unavailable

```lean
lemma sample_spare_vertex : ∀ d e, ∃ v : Fin sample.size,
    ¬ sampleTurn.SameCycle v d ∧ ¬ sampleTurn.SameCycle v e
```

- `sample_connected` · line 2828 · unverified · axioms unavailable

```lean
lemma sample_connected : ∀ d e, Relation.ReflTransGen (adjacent sample) d e
```

- `sample_isPatch` · line 2844 · unverified · axioms unavailable

```lean
lemma sample_isPatch : IsPatch (boundary 2) sample
```

- `two0_pentagonEdges` · line 2861 · unverified · axioms unavailable

```lean
lemma two0_pentagonEdges : pentagonEdgeCount Two0.sample=2
```

- `two2_pentagonEdges` · line 2868 · unverified · axioms unavailable

```lean
lemma two2_pentagonEdges : pentagonEdgeCount Two2.sample=0
```

- `threeTwoClasses_injective` · line 2880 · unverified · axioms unavailable

```lean
lemma threeTwoClasses_injective : Function.Injective threeTwoClasses
```

- `three_le_card_classes_two` · line 2908 · unverified · axioms unavailable

```lean
lemma three_le_card_classes_two [Finite (Classes (boundary 2))] :
    3≤Nat.card (Classes (boundary 2))
```

- `residue_three` · line 2924 · unverified · axioms unavailable

```lean
lemma residue_three (t : ℕ) : residueLine 3 t=1
```

- `residueLine_add_three` · line 2929 · unverified · axioms unavailable

```lean
lemma residueLine_add_three (n t : ℕ) : residueLine (n+3) t=residueLine n t+1
```

- `three_residueLines` · line 2935 · unverified · axioms unavailable

```lean
lemma three_residueLines (n t : ℕ) : (∑ b ∈ Finset.range 3, residueLine n (t+b))=n
```

- `residuePlane_add_three` · line 2943 · unverified · axioms unavailable

```lean
lemma residuePlane_add_three (n t : ℕ) : residuePlane (n+3) t=residuePlane n t+2*n+3
```

- `three_residuePlanes` · line 2954 · unverified · axioms unavailable

```lean
lemma three_residuePlanes (n t : ℕ) : (∑ a ∈ Finset.range 3, residuePlane n (t+a))=n^2
```

- `excludedCube_add_three` · line 2962 · unverified · axioms unavailable

```lean
lemma excludedCube_add_three (n : ℕ) :
    excludedCube (n+3)=excludedCube n+3*n^2+9*n+9
```

- `markedCount_add_three` · line 2972 · unverified · axioms unavailable

```lean
lemma markedCount_add_three (n : ℕ) :
    markedCount (n+3)=markedCount n+6*n^2+18*n+18
```

- `excludedCube_add_markedCount` · line 2980 · unverified · axioms unavailable

```lean
lemma excludedCube_add_markedCount (n : ℕ) : excludedCube n+markedCount n=n^3
```

- `card_excludedCube` · line 2996 · unverified · axioms unavailable

```lean
lemma card_excludedCube (n : ℕ) :
    ((cubeBox n).filter (fun t => (t.1+t.2.1+t.2.2)%3=1)).card=excludedCube n
```

- `card_cubeModel` · line 3005 · unverified · axioms unavailable

```lean
lemma card_cubeModel (n : ℕ) : (cubeModel n).card=markedCount n
```

- `cubeRotation_mem` · line 3016 · unverified · axioms unavailable

```lean
lemma cubeRotation_mem {n : ℕ} {t : ℕ×ℕ×ℕ} (ht : t ∈ cubeModel n) :
    cubeRotation t ∈ cubeModel n
```

- `cubeRotation_cube` · line 3024 · unverified · axioms unavailable

```lean
lemma cubeRotation_cube (t : ℕ×ℕ×ℕ) : cubeRotation (cubeRotation (cubeRotation t))=t
```

- `card_cubeRotation_fixed` · line 3028 · unverified · axioms unavailable

```lean
lemma card_cubeRotation_fixed (n : ℕ) :
    ((cubeModel n).filter (fun t => cubeRotation t=t)).card=n
```

- `cube_naive_reflection_three` · line 3052 · unverified · axioms unavailable

```lean
lemma cube_naive_reflection_three :
    ((cubeModel 3).filter (fun t => (t.1,t.2.2,t.2.1)=t)).card=6
```

- `true_reflection_formula_three` · line 3055 · unverified · axioms unavailable

```lean
lemma true_reflection_formula_three : reflectionCount 3=2
```

- `preserves_degree` · line 3074 · unverified · axioms unavailable

```lean
lemma preserves_degree (d : Fin M.size) : degree M d=degree N (f.equiv d)
```

- `conjugates_face` · line 3079 · unverified · axioms unavailable

```lean
lemma conjugates_face {word : List ℕ} (hN : IsPatch word N) (d : Fin M.size) :
    N.flip (f.equiv (face M d))=(face N).symm (N.flip (f.equiv d))
```

- `maps_outside` · line 3084 · unverified · axioms unavailable

```lean
lemma maps_outside {word : List ℕ} (hN : IsPatch word N)
    {d : Fin M.size} (hd : d ∈ outside M) : N.flip (f.equiv d) ∈ outside N
```

- `maps_breaks` · line 3092 · unverified · axioms unavailable

```lean
lemma maps_breaks {word : List ℕ} (hN : IsPatch word N)
    {d : Fin M.size} (hd : d ∈ breaks M) : N.flip (f.equiv d) ∈ breaks N
```

- `ext` · line 3110 · unverified · axioms unavailable

```lean
lemma ext {word : List ℕ} (hM : IsPatch word M)
    (g : RimReverseIsomorphism M N) (d : Fin M.size) (hd : f.equiv d=g.equiv d) : f=g
```

- `rim_reverse_count_le_three` · line 3123 · unverified · axioms unavailable

```lean
lemma rim_reverse_count_le_three {n : ℕ} {M N : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (hN : IsPatch (boundary n) N) :
    Nat.card (RimReverseIsomorphism M N) ≤ 3
```

- `finite_rim_direct` · line 3137 · unverified · axioms unavailable

```lean
lemma finite_rim_direct {word : List ℕ} {M N : MapData} (hM : IsPatch word M) :
    Finite (RimDirectIsomorphism M N)
```

- `finite_rim_reverse` · line 3143 · unverified · axioms unavailable

```lean
lemma finite_rim_reverse {word : List ℕ} {M N : MapData} (hM : IsPatch word M) :
    Finite (RimReverseIsomorphism M N)
```

- `signed_isomorphism_count_le_six` · line 3149 · unverified · axioms unavailable

```lean
lemma signed_isomorphism_count_le_six {n : ℕ} {M N : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (hN : IsPatch (boundary n) N) :
    Nat.card (RimDirectIsomorphism M N ⊕ RimReverseIsomorphism M N) ≤ 6
```

- `isomorphic_iff_signed` · line 3159 · unverified · axioms unavailable

```lean
lemma isomorphic_iff_signed {M N : MapData} :
    Isomorphic M N ↔ Nonempty (RimDirectIsomorphism M N ⊕ RimReverseIsomorphism M N)
```

- `reversing_square_at` · line 3177 · unverified · axioms unavailable

```lean
lemma reversing_square_at {A : Type*} [Finite A] (p : Equiv.Perm A) (f : A → A)
    (h : ∀ a, f (p a)=p.symm (f a)) {a : A} (ha : p.SameCycle a (f a)) :
    f (f a)=a
```

- `rim_reverse_square` · line 3187 · unverified · axioms unavailable

```lean
lemma rim_reverse_square {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    (f : RimReverseIsomorphism M M) (d : Fin M.size) : f.equiv (f.equiv d)=d
```

- `exists_degree_three` · line 3204 · unverified · axioms unavailable

```lean
lemma exists_degree_three {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) : ∃ d : Fin M.size, degree M d=3
```

- `rim_reverse_not_direct` · line 3218 · unverified · axioms unavailable

```lean
lemma rim_reverse_not_direct {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimReverseIsomorphism M M) :
    ¬ (∀ d, f.equiv (M.turn d)=M.turn (f.equiv d))
```

- `involutive_card_three_fixed` · line 3235 · unverified · axioms unavailable

```lean
lemma involutive_card_three_fixed {A : Type*} [Fintype A] (hc : Fintype.card A=3)
    (p : Equiv.Perm A) (hi : Function.Involutive p) : ∃ a, p a=a
```

- `onFaces_involutive` · line 3255 · unverified · axioms unavailable

```lean
lemma onFaces_involutive : Function.Involutive f.onFaces
```

- `onFaces_image_orbit` · line 3260 · unverified · axioms unavailable

```lean
lemma onFaces_image_orbit (d : Fin M.size) :
    (orbit (face M) d).image f.onFaces=orbit (face M) (f.onFaces d)
```

- `onFaces_maps_inside` · line 3276 · unverified · axioms unavailable

```lean
lemma onFaces_maps_inside {F : Finset (Fin M.size)} (hF : F ∈ inside M) :
    F.image f.onFaces ∈ inside M
```

- `reflection_fixed_pentagon` · line 3292 · unverified · axioms unavailable

```lean
lemma reflection_fixed_pentagon {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    (f : RimReverseIsomorphism M M) :
    ∃ F ∈ inside M, F.card=5 ∧ F.image f.onFaces=F
```

- `reversing_boundary_fixed_unique` · line 3326 · unverified · axioms unavailable

```lean
lemma reversing_boundary_fixed_unique {n : ℕ} {M : MapData}
    (hM : IsPatch (boundary n) M) (f : RimReverseIsomorphism M M)
    {a b : Fin M.size} (ha : a ∈ outside M) (hb : b ∈ outside M)
    (hfa : f.onFaces a=a) (hfb : f.onFaces b=b) : a=b
```

- `reflection_unique_axis` · line 3354 · unverified · axioms unavailable

```lean
lemma reflection_unique_axis {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimReverseIsomorphism M M) :
    ∃! d : {d // d ∈ breaks M}, f.onFaces d.val=d.val
```

- `boundary_vertices_card` · line 3387 · unverified · axioms unavailable

```lean
lemma boundary_vertices_card {word : List ℕ} {M : MapData} (hM : IsPatch word M) :
    (boundaryVertices M).card=(outside M).card
```

- `boundary_vertices_subset` · line 3395 · unverified · axioms unavailable

```lean
lemma boundary_vertices_subset (M : MapData) : boundaryVertices M ⊆ orbits M.turn
```

- `boundary_le_vertices` · line 3400 · unverified · axioms unavailable

```lean
lemma boundary_le_vertices {word : List ℕ} {M : MapData} (hM : IsPatch word M) :
    (outside M).card ≤ (orbits M.turn).card
```

- `hexagon_lower_bound` · line 3405 · unverified · axioms unavailable

```lean
lemma hexagon_lower_bound {n : ℕ} {M : MapData} (hM : IsPatch (boundary n) M) :
    3*n ≤ 2*((inside M).filter (fun F => F.card=6)).card+4
```

- `interior_vertices_count` · line 3411 · unverified · axioms unavailable

```lean
lemma interior_vertices_count {n : ℕ} {M : MapData} (hM : IsPatch (boundary n) M) :
    (interiorVertices M).card+3*n=2*((inside M).filter (fun F => F.card=6)).card+4
```

- `zero_hexagons_iff_first` · line 3418 · unverified · axioms unavailable

```lean
lemma zero_hexagons_iff_first {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) :
    ((inside M).filter (fun F => F.card=6)).card=0 ↔ n=1
```

- `reflectionPairs_early` · line 3444 · unverified · axioms unavailable

```lean
lemma reflectionPairs_early {n h : ℕ} (hh : h<n) (he : 3*h<n) :
    (reflectionPairs n h).card=2*h+1
```

- `reflectionPairs_late` · line 3452 · unverified · axioms unavailable

```lean
lemma reflectionPairs_late {n h : ℕ} (hh : h<n) (he : n≤3*h) :
    (reflectionPairs n h).card=n-h-(if (n+h)%2=0 then 1 else 0)
```

- `firstReflectionCount_early` · line 3466 · unverified · axioms unavailable

```lean
lemma firstReflectionCount_early {n h : ℕ} (hh : h<n) (he : 3*h<n) :
    firstReflectionCount n h=2*h+1+(if (n+h)%2=0 then n+h else 0)
```

- `firstReflectionCount_late` · line 3472 · unverified · axioms unavailable

```lean
lemma firstReflectionCount_late {n h : ℕ} (hh : h<n) (he : n≤3*h) :
    firstReflectionCount n h=n-h+(if (n+h)%2=0 then 2*(n-h-1) else 0)
```

- `sum_odds_range` · line 3480 · unverified · axioms unavailable

```lean
lemma sum_odds_range (k : ℕ) : (∑ h ∈ Finset.range k, (2*h+1))=k^2
```

- `even_prefix_sum` · line 3485 · unverified · axioms unavailable

```lean
lemma even_prefix_sum (m : ℕ) :
    (∑ i ∈ Finset.range m, if i%2=0 then i else 0)=((m-1)/2)*((m-1)/2+1)
```

- `descending_sum` · line 3503 · unverified · axioms unavailable

```lean
lemma descending_sum (m : ℕ) : 2*(∑ h ∈ Finset.range m, (m-h))=m*(m+1)
```

- `even_descending_sum` · line 3516 · unverified · axioms unavailable

```lean
lemma even_descending_sum (m : ℕ) :
    (∑ h ∈ Finset.range m, if (m-h)%2=0 then 2*(m-h-1) else 0)=2*(m/2)^2
```

- `allReflectionStrips_sum` · line 3541 · unverified · axioms unavailable

```lean
lemma allReflectionStrips_sum {n : ℕ} (hn : 0<n) :
    let k
```

- `allReflectionStrips_closed` · line 3583 · unverified · axioms unavailable

```lean
lemma allReflectionStrips_closed (n : ℕ) :
    2*allReflectionStrips n+2*(n/3)=n*(n+1)+2*(n/2)^2
```

- `allReflectionStrips_step` · line 3643 · unverified · axioms unavailable

```lean
lemma allReflectionStrips_step (n : ℕ) :
    allReflectionStrips (n+1)=allReflectionStrips n+reflectionCount (n+1)
```

- `reflectionCount_from_strip_rules` · line 3664 · unverified · axioms unavailable

```lean
lemma reflectionCount_from_strip_rules {n : ℕ} (hn : 0<n) :
    allReflectionStrips n-allReflectionStrips (n-1)=reflectionCount n
```

- `triangularCount_step` · line 3685 · unverified · axioms unavailable

```lean
lemma triangularCount_step (n : ℕ) : triangularCount (n+1)=triangularCount n+n+1
```

- `compositionCount_step` · line 3689 · unverified · axioms unavailable

```lean
lemma compositionCount_step (n : ℕ) :
    compositionCount (n+1)=compositionCount n+2*triangularCount (n+1)
```

- `tailTriangleCount_step` · line 3695 · unverified · axioms unavailable

```lean
lemma tailTriangleCount_step (n : ℕ) :
    tailTriangleCount (n+3)=tailTriangleCount n+triangularCount (n+3)
```

- `triangularSeries_step` · line 3710 · unverified · axioms unavailable

```lean
lemma triangularSeries_step : triangularSeries*(1-X)=linearSeries
```

- `triangularSeries_gf` · line 3724 · unverified · axioms unavailable

```lean
lemma triangularSeries_gf : triangularSeries*(1-X)^3=X
```

- `compositionSeries_step` · line 3729 · unverified · axioms unavailable

```lean
lemma compositionSeries_step : compositionSeries*(1-X)=2*triangularSeries
```

- `compositionSeries_gf` · line 3745 · unverified · axioms unavailable

```lean
lemma compositionSeries_gf : compositionSeries*(1-X)^4=2*X
```

- `tailTriangleSeries_step` · line 3750 · unverified · axioms unavailable

```lean
lemma tailTriangleSeries_step : tailTriangleSeries*(1-X^3)=triangularSeries
```

- `tailTriangleSeries_gf` · line 3762 · unverified · axioms unavailable

```lean
lemma tailTriangleSeries_gf : tailTriangleSeries*((1-X)^4*(1+X+X^2))=X
```

- `markedSeries_from_strip_sums` · line 3768 · unverified · axioms unavailable

```lean
lemma markedSeries_from_strip_sums :
    markedSeries+(1+2*X+2*X^3+X^4)*tailTriangleSeries=
      (1+X+X^2)*compositionSeries
```

- `coeff_tailTriangle_shift` · line 3788 · unverified · axioms unavailable

```lean
lemma coeff_tailTriangle_shift (n k : ℕ) :
    coeff n (tailTriangleSeries*X^k)=(tailTriangleCount (n-k) : ℚ)
```

- `coeff_composition_shift` · line 3796 · unverified · axioms unavailable

```lean
lemma coeff_composition_shift (n k : ℕ) :
    coeff n (compositionSeries*X^k)=(compositionCount (n-k) : ℚ)
```

- `markedCount_from_strip_sums` · line 3804 · unverified · axioms unavailable

```lean
lemma markedCount_from_strip_sums (n : ℕ) :
    markedCount n+tailTriangleCount n+2*tailTriangleCount (n-1)+
        2*tailTriangleCount (n-3)+tailTriangleCount (n-4)=
      compositionCount n+compositionCount (n-1)+compositionCount (n-2)
```

- `weighted_pair_line_count` · line 3819 · unverified · axioms unavailable

```lean
lemma weighted_pair_line_count (m : ℕ) :
    ((Finset.range (m+1)).filter (fun k => 0<k ∧ 2*k≤ m)).card+
      ((Finset.range (m+1)).filter (fun k => 2*k< m)).card=m
```

- `rectangle_coordinates` · line 3833 · unverified · axioms unavailable

```lean
lemma rectangle_coordinates (N A B k l : ℕ) (hAB : A+B=3*N) :
    (2*k+l≤A ∧ k+2*l≤B ∧ (2*k+l)%3=A%3) ↔
      ∃! t : ℕ×ℕ, k+l+t.1+t.2=N ∧ 2*k+l+3*t.1=A
```

- `reverse_turn_inverse` · line 3855 · unverified · axioms unavailable

```lean
lemma reverse_turn_inverse {M N : MapData} (e : Fin M.size ≃ Fin N.size)
    (ht : ∀ d, e (M.turn d)=N.turn.symm (e d)) (d : Fin M.size) :
    e (M.turn.symm d)=N.turn (e d)
```

- `reverse_face_map` · line 3862 · unverified · axioms unavailable

```lean
lemma reverse_face_map {M N : MapData} {word : List ℕ} (hN : IsPatch word N)
    (e : Fin M.size ≃ Fin N.size)
    (hf : ∀ d, e (M.flip d)=N.flip (e d))
    (ht : ∀ d, e (M.turn d)=N.turn.symm (e d)) (d : Fin M.size) :
    N.flip (e (face M d))=(face N).symm (N.flip (e d))
```

- `isomorphic_refl` · line 3898 · unverified · axioms unavailable

```lean
lemma isomorphic_refl (M : MapData) : Isomorphic M M
```

- `isomorphic_symm` · line 3901 · unverified · axioms unavailable

```lean
lemma isomorphic_symm {word : List ℕ} {M N : MapData} (hM : IsPatch word M)
    (h : Isomorphic M N) : Isomorphic N M
```

- `isomorphic_trans` · line 3907 · unverified · axioms unavailable

```lean
lemma isomorphic_trans {word : List ℕ} {M N P : MapData}
    (hP : IsPatch word P) (hMN : Isomorphic M N) (hNP : Isomorphic N P) :
    Isomorphic M P
```

- `patch_isomorphic_equivalence` · line 3945 · unverified · axioms unavailable

```lean
lemma patch_isomorphic_equivalence (word : List ℕ) :
    Equivalence (fun M N : {M // IsPatch word M} => Isomorphic M.val N.val)
```

- `class_eq_iff_isomorphic` · line 3950 · unverified · axioms unavailable

```lean
lemma class_eq_iff_isomorphic {word : List ℕ} (M N : {M // IsPatch word M}) :
    (Quot.mk _ M : Classes word)=Quot.mk _ N ↔ Isomorphic M.val N.val
```

- `direct_aut_count_one_or_three` · line 4013 · unverified · axioms unavailable

```lean
lemma direct_aut_count_one_or_three {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) :
    Nat.card (RimDirectIsomorphism M M)=1 ∨ Nat.card (RimDirectIsomorphism M M)=3
```

- `reverse_aut_count_if_nonempty` · line 4074 · unverified · axioms unavailable

```lean
lemma reverse_aut_count_if_nonempty {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    (f : RimReverseIsomorphism M M) :
    Nat.card (RimReverseIsomorphism M M)=Nat.card (RimDirectIsomorphism M M)
```

- `signed_aut_count_cases` · line 4091 · unverified · axioms unavailable

```lean
lemma signed_aut_count_cases {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) :
    let c
```

- `automorphism_profile_cases` · line 4109 · unverified · axioms unavailable

```lean
lemma automorphism_profile_cases {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) :
    let d
```

- `automorphism_weight_balance` · line 4125 · unverified · axioms unavailable

```lean
lemma automorphism_weight_balance {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) :
    let d
```

- `class_weight_balance` · line 4170 · unverified · axioms unavailable

```lean
lemma class_weight_balance {n : ℕ} (hn : 0<n) (c : Classes (boundary n)) :
    markedWeight n c+3*reflectionWeight n c+2*rotationWeight n c=6
```

- `weighted_class_count` · line 4174 · unverified · axioms unavailable

```lean
lemma weighted_class_count {n : ℕ} (hn : 0<n) [Finite (Classes (boundary n))] :
    6*Nat.card (Classes (boundary n))=
      weightedMarkedTotal n+3*weightedReflectionTotal n+2*weightedRotationTotal n
```

- `main_of_symmetry_sums` · line 4185 · unverified · axioms unavailable

```lean
lemma main_of_symmetry_sums
    (hfinite : ∀ n : ℕ, 0<n → Finite (Classes (boundary n)))
    (hm : ∀ n (hn : 0<n), letI := hfinite n hn; weightedMarkedTotal n=markedCount n)
    (hr : ∀ n (hn : 0<n), letI := hfinite n hn; weightedReflectionTotal n=reflectionCount n)
    (hz : ∀ n (hn : 0<n), letI := hfinite n hn; weightedRotationTotal n=n) :
    (∀ n : ℕ, 0<n → Finite (Classes (boundary n))) ∧
    series * ((1-PowerSeries.X)^4 * (1+PowerSeries.X)^2 * (1+PowerSeries.X+PowerSeries.X^2)) =
      (PowerSeries.X^7+PowerSeries.X^5+PowerSeries.X^4+2*PowerSeries.X^3+2*PowerSeries.X+1)*PowerSeries.X
```

- `boundary_curvature` · line 4210 · unverified · axioms unavailable

```lean
lemma boundary_curvature (p : ℕ) (word : List ℕ) (M : MapData)
    (hflip : ∀ d, M.flip (M.flip d)=d ∧ M.flip d≠d)
    (heuler : (orbits M.turn).card+(orbits (face M)).card=M.size/2+2)
    (hsimple : ∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d=e)
    (hdegree : ∀ d, degree M d=3 ∨ (degree M d=2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e))
    (hfaces : ∀ F ∈ inside M, F.card=5 ∨ F.card=6)
    (hpent : ((inside M).filter (fun F => F.card=5)).card=p)
    (d : Fin M.size) (hd : d ∈ outside M)
    (hword : boundaryWord M d=word ∨ boundaryWord M d=word.reverse) :
    2*word.count 2+p=word.length+6
```

- `side_degree_excess` · line 4258 · unverified · axioms unavailable

```lean
lemma side_degree_excess (s : ℕ) : 2*(side s).count 2=(side s).length+1
```

- `sides_degree_excess` · line 4262 · unverified · axioms unavailable

```lean
lemma sides_degree_excess (ss : List ℕ) :
    2*(ss.flatMap side).count 2=(ss.flatMap side).length+ss.length
```

- `pentagons_plus_sides` · line 4271 · unverified · axioms unavailable

```lean
lemma pentagons_plus_sides (p : ℕ) (ss : List ℕ)
    (h : 2*(ss.flatMap side).count 2+p=(ss.flatMap side).length+6) :
    p+ss.length=6
```

- `involutive_odd_fixed` · line 4285 · unverified · axioms unavailable

```lean
lemma involutive_odd_fixed {A : Type*} [Fintype A] (p : Equiv.Perm A)
    (hi : Function.Involutive p) (hc : Odd (Fintype.card A)) : ∃ a, p a=a
```

- `reversing_odd_cycle_fixed_unique` · line 4295 · unverified · axioms unavailable

```lean
lemma reversing_odd_cycle_fixed_unique {A : Type*} [Fintype A] [DecidableEq A]
    (p q : Equiv.Perm A) (S : Finset A)
    (hp : p.IsCycleOn (S:Set A)) (hq : Function.Involutive q)
    (hcomm : ∀ a, q (p a)=p.symm (q a))
    (hmap : ∀ a ∈ S, q a ∈ S) (hodd : Odd S.card) :
    ∃! a : {a // a ∈ S}, q a.val=a.val
```

- `reflection_pentagon_unique_axis_dart` · line 4330 · unverified · axioms unavailable

```lean
lemma reflection_pentagon_unique_axis_dart {word : List ℕ} {M : MapData}
    (hM : IsPatch word M) (f : RimReverseIsomorphism M M)
    {F : Finset (Fin M.size)} (hF : F ∈ inside M) (h5 : F.card=5)
    (hfix : F.image f.onFaces=F) :
    ∃! d : {d // d ∈ F}, f.onFaces d.val=d.val
```
