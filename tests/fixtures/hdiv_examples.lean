/-! Appended to the verifier-owned flux_assembly_examples.lean fixture, with
its import changed to GeoLean.FEM.MeshInteriorBump. -/
namespace GeoLean.FluxAssemblyExamples
open GeoLean.FEM.SimplexIntegration MeasureTheory Set
open scoped ContDiff ENNReal
noncomputable section

def upperBoundaryRat (face : Fin 3) (outside : face ≠ 2) :
    RationalFacetExclusion upperVertices lowerVertices face where
  separation := separation
  strict_vertex := by revert face;decide +kernel

def lowerBoundaryRat (face : Fin 3) (outside : face ≠ 2) :
    RationalFacetExclusion lowerVertices upperVertices face where
  separation := separation.symm
  strict_vertex := by revert face;decide +kernel

def boundary : MeshBoundary pairing where
  exclusion slot fixed j different := Classical.choice (by
    rcases slot with ⟨i,face⟩
    fin_cases i <;> fin_cases j
    · exact (different rfl).elim
    · have outside : face ≠ 2 := by
        intro equal
        subst face
        exact (by decide +kernel : pairing.mate ((0,2) : FacetSlot 1 2) ≠ (0,2)) fixed
      exact ⟨(upperBoundaryRat face outside).toReal upper_nd lower_nd⟩
    · have outside : face ≠ 2 := by
        intro equal
        subst face
        exact (by decide +kernel : pairing.mate ((1,2) : FacetSlot 1 2) ≠ (1,2)) fixed
      exact ⟨(lowerBoundaryRat face outside).toReal lower_nd upper_nd⟩
    · exact (different rfl).elim)

theorem outer_edge_frontier {x : Coordinates 1} (inside : x ∈ reference 1) :
    upper.facetMap 0 x ∈ frontier mesh.domain :=
  boundary.facet_mem_frontier (0,0) outer_facet_retained inside

theorem endpoint_frontier : upper.facetMap 0 (0 : Coordinates 1) ∈ frontier mesh.domain :=
  outer_edge_frontier (by simp [reference])

theorem compact_test_trace (f : Coordinates 2 → ℝ) (supported : tsupport f ⊆ interior mesh.domain)
    (slot : FacetSlot 1 2) (fixed : pairing.mate slot=slot) {x : Coordinates 1} (inside : x ∈ reference 1) :
    f ((mesh.cell slot.1).facetMap slot.2 x)=0 :=
  boundary.zero_trace f ((subset_tsupport f).trans supported) slot fixed inside

theorem triangle_hdiv : InHdivOn (interior mesh.domain) (mesh.flux (rationalRT0Family constant drift))
    (mesh.fluxDivergence (rationalRT0Family constant drift)) :=
  boundary.rational_rt0_hdiv constant drift trace_checks

theorem triangle_source_hdiv : InHdivOn (interior mesh.domain) (mesh.flux (rationalRT0Family constant drift))
    (fun y => -mesh.field (fun i _ => (source i : ℝ)) y) :=
  boundary.rational_rt0_source_hdiv constant drift source trace_checks source_checks

theorem triangle_compact_balance {f : Coordinates 2 → ℝ} (smooth : ContDiff ℝ ∞ f)
    (compact : HasCompactSupport f) (supported : tsupport f ⊆ interior mesh.domain) :
    (∫ y in interior mesh.domain,fderiv ℝ f y (mesh.flux (rationalRT0Family constant drift) y)-
      mesh.field (fun i _ => (source i : ℝ)) y*f y)=0 := by
  have balance := triangle_source_hdiv.2.2 f smooth compact supported
  simpa only [neg_mul,sub_eq_add_neg] using balance

theorem triangle_nonzero_test : ∃ f : Coordinates 2 → ℝ,ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    tsupport f ⊆ interior mesh.domain ∧ ∃ y,0<f y := mesh.nonzero_compact_smooth_test 0

theorem bump_test_balance :
    (∫ y in interior mesh.domain,fderiv ℝ upper.interiorBump y (mesh.flux (rationalRT0Family constant drift) y)-
      mesh.field (fun i _ => (source i : ℝ)) y*upper.interiorBump y)=0 :=
  triangle_compact_balance upper.interiorBump_smooth upper.interiorBump_compact (mesh.interiorBump_inside 0)

theorem bump_center_positive : 0<upper.interiorBump (upper.map (barycenter 2)) := upper.interiorBump_center_positive

theorem center_interior : upper.map (barycenter 2) ∈ interior mesh.domain :=
  interior_mono (subset_iUnion (fun j : Fin 2 => (mesh.cell j).domain) 0)
    (upper.strict_map_interior (by intro k;rw [barycentric_barycenter];norm_num))

theorem upper_physical_divergence : upper.pushDivergence (rationalRT0Family constant drift 0)
    (upper.map (barycenter 2))=3 := by
  unfold Cell.pushDivergence rationalRT0Family
  rw [rt0Flux_divergence,upper_jacobian]
  norm_num [drift]

theorem triangle_flux_l2 : MemLp (mesh.flux (rationalRT0Family constant drift)) 2 volume :=
  mesh.flux_memLp (fun _i => (rt0Flux_c1 _ _).continuous) 2

def topBoundaryRat (face : Fin 4) (outside : face ≠ 3) :
    RationalFacetExclusion topVertices bottomVertices face where
  separation := separation3
  strict_vertex := by revert face;decide +kernel

def bottomBoundaryRat (face : Fin 4) (outside : face ≠ 3) :
    RationalFacetExclusion bottomVertices topVertices face where
  separation := separation3.symm
  strict_vertex := by revert face;decide +kernel

def boundary3 : MeshBoundary pairing3 where
  exclusion slot fixed j different := Classical.choice (by
    rcases slot with ⟨i,face⟩
    fin_cases i <;> fin_cases j
    · exact (different rfl).elim
    · have outside : face ≠ 3 := by
        intro equal
        subst face
        exact (by decide +kernel : pairing3.mate ((0,3) : FacetSlot 2 2) ≠ (0,3)) fixed
      exact ⟨(topBoundaryRat face outside).toReal top_nd bottom_nd⟩
    · have outside : face ≠ 3 := by
        intro equal
        subst face
        exact (by decide +kernel : pairing3.mate ((1,3) : FacetSlot 2 2) ≠ (1,3)) fixed
      exact ⟨(bottomBoundaryRat face outside).toReal bottom_nd top_nd⟩
    · exact (different rfl).elim)

theorem tetrahedra_source_hdiv : InHdivOn (interior mesh3.domain) (mesh3.flux (rationalRT0Family constant3 drift3))
    (fun y => -mesh3.field (fun i _ => (source3 i : ℝ)) y) :=
  boundary3.rational_rt0_source_hdiv constant3 drift3 source3 trace_checks3 source_checks3

theorem tetrahedra_nonzero_test : ∃ f : Coordinates 3 → ℝ,ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    tsupport f ⊆ interior mesh3.domain ∧ ∃ y,0<f y := mesh3.nonzero_compact_smooth_test 0

theorem tetrahedra_bump_balance :
    (∫ y in interior mesh3.domain,fderiv ℝ top.interiorBump y (mesh3.flux (rationalRT0Family constant3 drift3) y)-
      mesh3.field (fun i _ => (source3 i : ℝ)) y*top.interiorBump y)=0 := by
  have balance := tetrahedra_source_hdiv.2.2 top.interiorBump top.interiorBump_smooth top.interiorBump_compact
    (mesh3.interiorBump_inside 0)
  simpa only [neg_mul,sub_eq_add_neg] using balance

theorem shared_face_cannot_be_excluded : ¬Nonempty (FacetExclusion upper 2 lower) := edgeMatch.not_excluded

#print axioms boundary
#print axioms outer_edge_frontier
#print axioms endpoint_frontier
#print axioms compact_test_trace
#print axioms triangle_hdiv
#print axioms triangle_source_hdiv
#print axioms triangle_compact_balance
#print axioms triangle_nonzero_test
#print axioms bump_test_balance
#print axioms bump_center_positive
#print axioms center_interior
#print axioms upper_physical_divergence
#print axioms triangle_flux_l2
#print axioms boundary3
#print axioms tetrahedra_source_hdiv
#print axioms tetrahedra_nonzero_test
#print axioms tetrahedra_bump_balance
#print axioms shared_face_cannot_be_excluded
end
end GeoLean.FluxAssemblyExamples
