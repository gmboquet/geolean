import GeoLean.OneStrata.R02.ReworkingDecision

/-! A finite reworking comparison on two exact fit-only points in the same
chronology cell. Each pair uses the independently selected coordinate. -/
namespace GeoLean.OneStrataR02FitLossFixture

open GeoLean.OneStrata.R02.ReworkingDecision

def first : Point := ⟨"gradual", 3, 10, 25⟩
def second : Point := ⟨"gradual", 3, 10, 30⟩
def selected : List Point := [first, second]
def criteria : Criteria := ⟨3 / 4, 1 / 4⟩

def firstRow : PairedLoss :=
  ⟨first, ⟨first, ⟨1 / 4, 1 / 4⟩⟩, ⟨first, ⟨1 / 2, 1 / 2⟩⟩⟩

def secondRow : PairedLoss :=
  ⟨second, ⟨second, ⟨3 / 5, 5 / 8⟩⟩, ⟨second, ⟨15 / 16, 1⟩⟩⟩

def rows : List PairedLoss := [firstRow, secondRow]

def summary : Summary :=
  ⟨⟨1 / 4, 5 / 8⟩, ⟨1 / 2, 1⟩, ⟨-3 / 20, -5 / 64⟩⟩

def expected : Report :=
  ⟨[⟨first, ⟨1 / 4, 1 / 4⟩, ⟨1 / 2, 1 / 2⟩, ⟨-1 / 8, -1 / 8⟩⟩,
    ⟨second, ⟨3 / 5, 5 / 8⟩, ⟨15 / 16, 1⟩, ⟨-3 / 20, -5 / 64⟩⟩],
    some summary, .within, .within, .within⟩

theorem exact_joint_margin_retained :
    compare criteria selected rows = some expected := by decide +kernel

def marginalMargin : Band := margin criteria.minimumImprovement summary.candidate summary.reference

/-- Subtracting unpaired marginal hulls would erase the conclusion on the
original fit witnesses. -/
theorem marginal_hulls_lose_pairing :
    marginalMargin = ⟨-1 / 2, 1 / 4⟩ ∧
      relativeDecision {summary with margin := marginalMargin} = .unresolved := by decide +kernel

theorem zero_reference_stays_open :
    relativeDecision ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ = .unresolved := by decide +kernel

#print axioms exact_joint_margin_retained
#print axioms marginal_hulls_lose_pairing
#print axioms zero_reference_stays_open

end GeoLean.OneStrataR02FitLossFixture
