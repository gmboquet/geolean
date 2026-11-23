import GeoLean.Validation.AssemblageObservationCoarsening

namespace GeoLean.AssemblageObservationCoarseningFixture

open GeoLean.General.AssemblageLikelihoodSource
open GeoLean.Validation.AssemblageObservation

private def paths : List TaphonomicPath := [
  ⟨1, 1, [.positive, .negative], 1 / 2, 1 / 4⟩,
  ⟨1, 1, [.negative, .negative], 1 / 4, 1 / 2⟩,
  ⟨1, 0, [.unreported, .negative], 1 / 4, 1 / 4⟩,
]

private def response : Assemblage := ⟨1, paths⟩

#guard decide (assemblageLikelihood response [.positive, .negative] (1 / 2) = 3 / 8)
#guard decide (assemblageLikelihood response [.negative, .negative] (1 / 2) = 3 / 8)
#guard decide (assemblageLikelihood response [.unreported, .negative] (1 / 2) = 1 / 4)
#guard decide (assemblageLikelihood response [.unknown, .negative] (1 / 2) = 1)
#guard decide (assemblageLikelihood response [.unknown, .unknown] (1 / 2) = 1)
#guard decide (assemblageLikelihood response [.unknown, .unreported] (1 / 2) = 0)
#guard decide (assemblageLikelihood response [.unknown] (1 / 2) = 0)
#guard decide (compatiblePaths paths [.unknown, .negative] = paths)
#guard !callsMatch [.unreported, .negative] [.negative, .negative]

#print axioms callsMatch_exact
#print axioms observed_unreported
#print axioms observed_negative
#print axioms observed_unknown
#print axioms compatiblePaths_exact
#print axioms assemblageLikelihood_compatible_sum

end GeoLean.AssemblageObservationCoarseningFixture
