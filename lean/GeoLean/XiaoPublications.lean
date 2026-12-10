import GeoLean.Geochemistry.GasIsotopeSupplement
import GeoLean.Geochemistry.InjectedCarbonMeshBudget
import GeoLean.Geochemistry.MethaneCalibrationTable
import GeoLean.Geochemistry.MolecularKinetics
import GeoLean.Geochemistry.MtSimonCarbonBudget
import GeoLean.Geochemistry.ReactiveReservoirBalance
import GeoLean.Geochemistry.StableIsotopeFractionation
import GeoLean.Geochemistry.SulfurOxidationInversion
import GeoLean.Geochemistry.SulfurOxidationMixing
import GeoLean.Geochemistry.XiaoCarbonateDomains
import GeoLean.Geochemistry.XiaoHeavyOilHeat
import GeoLean.Geochemistry.XiaoMolecularChecks
import GeoLean.Geochemistry.XiaoMolecularDerivations
import GeoLean.Geochemistry.XiaoReservoirInitialData
import GeoLean.Geochemistry.XiaoTransportChapters
import GeoLean.Geochemistry.XiaoTransportChecks
import GeoLean.Statistics.ProductionForecastConstraints
import GeoLean.Statistics.XiaoLearningChecks
import GeoLean.Statistics.XiaoLearningDerivations

/-!
# Xiao publication derivations

Entry point for the molecular, reactive-transport and learning results.
The companion SciCert publication register links the theorems to the cited
equations, source editions, scientific assumptions and remaining empirical
and numerical obligations. Importing this collection does not assert the
correctness of all claims in a publication.
-/
