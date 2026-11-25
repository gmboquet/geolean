import GeoLean.FEM.ConservativeCellTransfer

namespace GeoLean.SelectedConservativeCellScope

open GeoLean.FEM.ConservativeCellTransfer MeasureTheory

/-- A selected static remap derives each receiver integral from the exact
  overlapped donor field and binds the actual per-cell projection. -/
theorem checked_receiver_projection {selected submitted : Selection}
    (checked : CheckedTransfer selected submitted) :
    submitted = selected ∧
      (∀ reported, checked.matchesReceiver reported = true ↔ reported = List.ofFn checked.remap) ∧
      (∀ receiver : Fin selected.receiver.cells.length,
        (∫ point in (selected.receiver.cell receiver).domain,
          selected.donor.piecewiseConstant (fun cell => (checked.donorValue cell : ℝ)) point) =
        volume.real (selected.receiver.cell receiver).domain * (checked.remap receiver : ℝ)) :=
  ⟨checked.original, checked.matchesReceiver_exact, checked.receiver_integrates_donor⟩

#print axioms checked_receiver_projection

end GeoLean.SelectedConservativeCellScope
