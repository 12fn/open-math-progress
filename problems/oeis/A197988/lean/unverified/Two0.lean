import Two0Data
namespace OMA.S_oeis_a197988.Two0
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
lemma sample_isPatch : IsPatch (boundary 2) sample := by
  exact ⟨sample_flip, sample_no_loop, sample_no_multiple, sample_connected,
    sample_vertices, sample_two_connected, sample_euler,
    sample_faces_simple, sample_degrees, sample_face_sizes, sample_pentagons,
    sample_rim, sample_word⟩


end OMA.S_oeis_a197988.Two0
