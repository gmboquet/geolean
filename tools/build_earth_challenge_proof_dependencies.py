#!/usr/bin/env python3
"""Build a source-indexed, explicitly provisional proof dependency graph.

The external Earth Challenge register is read-only. This tool stores only
source IDs, routing evidence, and reusable dependency types in GeoLean.
"""

import argparse
import collections
import gzip
import hashlib
import io
import json
import functools
import re
from pathlib import Path
from zipfile import ZipFile

from check_earth_challenge_complete_theories import verified_completions
from trace_earth_challenge_physics import DependencyGraph, register_summary
from index_earth_challenge_cross_doi_titles import assets_for_source, file_sha, title_key

REPO = Path(__file__).resolve().parents[1]
OUT = REPO / 'provenance/earth-challenge'
DEFAULT_CORPUS = Path('/Volumes/KINGSTON/earth_challenge_experiments')
EARTH_PROJECT_CATALOG = Path('/Users/grantboquet/git/earth_challenge/challenges/catalog.json')

# Pin complete source reviews here only after reviewing the whole theory
# against original pages. An external corpus status bit cannot register one.
COMPLETE_THEORY_REVIEWS = {
    'OA-GEO-W2954648193': {
        'path': 'references/OA-GEO-W2954648193/complete_mathematical_theory_review.json',
        'sha256': '510f382b7fe2314c272b9c0306311bf1c26ce8d832b00d5639bb2a39529e8725',
    },
    'OA-GEO-W4321170165': {
        'path': 'references/OA-GEO-W4321170165/complete_mathematical_theory_review.json',
        'sha256': '54eb5676b4e5c094b73e60be28b6a2db2ac3ee5d213c52e5b5ef7bf0fd0aa0da',
    },
}


def node(kind, requires=(), modules=(), status=None):
    if status is None:
        status = {
            'paper_assumption': 'SOURCE_BINDING_REQUIRED',
            'paper_route': 'SOURCE_ROUTE_REVIEW_REQUIRED',
        }.get(kind, 'UNIMPLEMENTED')
    return {'kind': kind, 'requires': list(requires),
            'lean_modules': list(modules), 'formalization_status': status}


# Edges express proof obligations, never a claim that the edge is established.
NODES = {
    'ROOT_QUANTUM': node('fundamental_law', modules=[
        'GeoLean.Physics.TwoStateSchrodinger'], status='SCOPED_LEAN_SUBCLAIM'),
    'ROOT_MAXWELL': node('fundamental_law', modules=[
        'GeoLean.Physics.MaxwellCellCharge',
        'GeoLean.Physics.MaxwellChargeContinuity',
        'GeoLean.Physics.MaxwellContinuumCharge',
        'GeoLean.Physics.MagnetostaticLaplace'], status='SCOPED_LEAN_SUBCLAIM'),
    'ROOT_THERMODYNAMICS': node('fundamental_law', modules=[
        'GeoLean.Physics.ThermodynamicPair',
        'GeoLean.Continuum.SpatialEntropyBalance',
        'GeoLean.Physics.FourierEntropy'], status='SCOPED_LEAN_SUBCLAIM'),
    'ROOT_RELATIVITY': node('fundamental_law', modules=[
        'GeoLean.Physics.LorentzInterval'], status='SCOPED_LEAN_SUBCLAIM'),
    'ROOT_STANDARD_MODEL': node('fundamental_law'),
    'ROOT_LOCAL_MASS_CONSERVATION': node('fundamental_law',
        status='STARTING_PHYSICS_LAW_ASSUMED'),
    'ROOT_LOCAL_LINEAR_MOMENTUM_CONSERVATION': node('fundamental_law', modules=['GeoLean.Physics.NewtonianMomentum'],
        status='STARTING_PHYSICS_LAW_ASSUMED'),
    'ROOT_LOCAL_ANGULAR_MOMENTUM_CONSERVATION': node('fundamental_law',
        status='STARTING_PHYSICS_LAW_ASSUMED'),
    'ROOT_LOCAL_ENERGY_CONSERVATION': node('fundamental_law',
        status='STARTING_PHYSICS_LAW_ASSUMED'),
    'ROOT_LOCAL_ELEMENTAL_CONSERVATION': node('fundamental_law',
        status='STARTING_PHYSICS_LAW_ASSUMED'),
    'LIMIT_CLASSICAL_CONTINUUM': node('classical_limit',
        ['ROOT_QUANTUM', 'ROOT_RELATIVITY', 'ROOT_STANDARD_MODEL']),
    'INPUT_DOMAIN_GEOMETRY': node('paper_assumption'),
    'INPUT_COMPOSITION': node('paper_assumption'),
    'INPUT_CONSTITUTIVE_LAW': node('paper_assumption'),
    'INPUT_INITIAL_CONDITION': node('paper_assumption'),
    'INPUT_BOUNDARY_CONDITION': node('paper_assumption'),
    'INPUT_COUPLING': node('paper_assumption'),
    'INPUT_REGIME_SCALE': node('paper_assumption'),
    'INPUT_OBSERVATION_OPERATOR': node('paper_assumption'),
    'INPUT_SAMPLING_DEPENDENCE': node('paper_assumption'),
    'INPUT_BIOLOGICAL_MECHANISM': node('paper_assumption'),
    'BRIDGE_LOCAL_CONSERVATION_TO_1D_CELL': node('mathematical_bridge',
        modules=['GeoLean.Continuum.LocalFieldToCellBalance'],
        status='SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_LOCAL_CONSERVATION_TO_BOX': node('mathematical_bridge',
        modules=['GeoLean.Continuum.LocalFieldToBoxBalance'],
        status='SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_MOVING_UPPER_LIMIT': node('mathematical_bridge',
        modules=['GeoLean.Continuum.MovingUpperLimit'],
        status='SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_TIME_DERIVATIVE_TO_INVENTORY': node('mathematical_bridge',
        ['BRIDGE_LOCAL_CONSERVATION_TO_BOX'],
        ['GeoLean.Continuum.TimeDependentBoxBalance'],
        'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_EXACT_BALANCE_TO_NUMERICAL_RESIDUAL': node('mathematical_bridge',
        ['BRIDGE_LOCAL_CONSERVATION_TO_BOX'],
        ['GeoLean.Numerics.ContinuousToNumericalResidual'],
        'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_TIME_FIELD_TO_NUMERICAL_RESIDUAL': node('mathematical_bridge',
        ['BRIDGE_TIME_DERIVATIVE_TO_INVENTORY',
         'BRIDGE_EXACT_BALANCE_TO_NUMERICAL_RESIDUAL'],
        ['GeoLean.Numerics.TimeDependentBoxResidual'],
        'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_FINITE_TIME_INVENTORY': node('mathematical_bridge',
        ['BRIDGE_TIME_DERIVATIVE_TO_INVENTORY'],
        ['GeoLean.Continuum.TimeIntegratedInventoryBalance'],
        'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_FINITE_TIME_TO_NUMERICAL_RESIDUAL': node('mathematical_bridge',
        ['BRIDGE_FINITE_TIME_INVENTORY',
         'BRIDGE_EXACT_BALANCE_TO_NUMERICAL_RESIDUAL'],
        ['GeoLean.Numerics.TimeIntegratedInventoryResidual',
         'GeoLean.Numerics.TimeIntegratedBoxResidual',
         'GeoLean.Numerics.TrapezoidalPolynomialError',
         'GeoLean.Numerics.TrapezoidalError',
         'GeoLean.Numerics.SimpsonPolynomialError',
         'GeoLean.Numerics.SimpsonError',
         'GeoLean.Numerics.CompositeSimpsonError',
         'GeoLean.Numerics.CompositeSimpsonPolynomialError',
         'GeoLean.Numerics.CompositeSimpsonConvergence',
         'GeoLean.Numerics.CompositeTrapezoidalPolynomialError',
         'GeoLean.Numerics.CompositeTrapezoidalConvergence',
         'GeoLean.Numerics.CompositeTrapezoidalError'],
        'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_COLUMN_DEPTH_AVERAGE': node('mathematical_bridge',
        ['INPUT_DOMAIN_GEOMETRY'],
        ['GeoLean.Continuum.DepthAverage'], 'SHARED_BRIDGE_PARTIAL'),
    'BALANCE_CLASSICAL_MASS': node('continuum_balance',
        ['ROOT_LOCAL_MASS_CONSERVATION', 'INPUT_COMPOSITION',
         'BRIDGE_LOCAL_CONSERVATION_TO_BOX'],
        ['GeoLean.Continuum.LocalFieldToBoxBalance',
         'GeoLean.Continuum.OrientedMeshConservation',
         'GeoLean.Dynamics.UaMassContinuity'], 'SHARED_BRIDGE_PARTIAL'),
    'BALANCE_TIME_DEPENDENT_MASS_INVENTORY': node('continuum_balance',
        ['ROOT_LOCAL_MASS_CONSERVATION', 'INPUT_COMPOSITION',
         'INPUT_DOMAIN_GEOMETRY',
         'BRIDGE_TIME_DERIVATIVE_TO_INVENTORY'],
        ['GeoLean.Continuum.MassContinuityBox'],
        'SHARED_BRIDGE_PARTIAL'),
    'BALANCE_LINEAR_MOMENTUM': node('continuum_balance',
        ['ROOT_LOCAL_LINEAR_MOMENTUM_CONSERVATION',
         'INPUT_DOMAIN_GEOMETRY',
         'BRIDGE_LOCAL_CONSERVATION_TO_BOX'],
        ['GeoLean.Continuum.LocalFieldToBoxBalance',
         'GeoLean.Dynamics.UaSSAScaling',
         'GeoLean.Dynamics.OpenSWPCFieldToBox',
         'GeoLean.Physics.NewtonianMomentum'], 'SHARED_BRIDGE_PARTIAL'),
    'BALANCE_OPEN_SYSTEM_RECOIL': node('continuum_balance',
        ['ROOT_LOCAL_MASS_CONSERVATION', 'ROOT_LOCAL_LINEAR_MOMENTUM_CONSERVATION',
         'INPUT_BOUNDARY_CONDITION'],
        ['GeoLean.Continuum.OpenSystemMomentum'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_POSITIVE_CUBIC_RESPONSE': node('mathematical_bridge',
        modules=['GeoLean.Inference.CubicResponse'], status='SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_STEADY_CHANNEL_STRESS': node('mathematical_bridge',
        ['ROOT_LOCAL_LINEAR_MOMENTUM_CONSERVATION', 'INPUT_DOMAIN_GEOMETRY',
         'INPUT_BOUNDARY_CONDITION'],
        ['GeoLean.Continuum.SteadyUniformChannelStress'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_ORIGIN_LINEAR_FIT': node('numerical_method',
        ['INPUT_OBSERVATION_OPERATOR'],
        ['GeoLean.Statistics.OriginLinearFit'], 'SHARED_BRIDGE_PARTIAL'),
    'BALANCE_ANGULAR_MOMENTUM': node('continuum_balance',
        ['ROOT_LOCAL_ANGULAR_MOMENTUM_CONSERVATION',
         'INPUT_DOMAIN_GEOMETRY',
         'BRIDGE_LOCAL_CONSERVATION_TO_BOX'],
        ['GeoLean.Continuum.LocalFieldToBoxBalance',
         'GeoLean.Physics.CauchyAngularMomentum'],
        'SHARED_BRIDGE_PARTIAL'),
    'BALANCE_ENERGY_ENTROPY': node('continuum_balance',
        ['ROOT_THERMODYNAMICS', 'ROOT_LOCAL_ENERGY_CONSERVATION',
         'BRIDGE_LOCAL_CONSERVATION_TO_BOX'],
        ['GeoLean.Continuum.LocalFieldToBoxBalance',
         'GeoLean.Continuum.CoupledEnergy',
         'GeoLean.Continuum.SpatialEntropyBalance',
         'GeoLean.Physics.ConstitutiveFluxDerivatives',
         'GeoLean.Physics.FourierEntropy'], 'SHARED_BRIDGE_PARTIAL'),
    'BALANCE_CHARGE': node('continuum_balance',
        ['ROOT_MAXWELL', 'BRIDGE_LOCAL_CONSERVATION_TO_BOX'],
        ['GeoLean.Continuum.LocalFieldToBoxBalance',
         'GeoLean.Physics.MaxwellChargeContinuity',
         'GeoLean.Physics.MaxwellContinuumCharge',
         'GeoLean.Physics.MaxwellCellCharge'], 'SHARED_BRIDGE_PARTIAL'),
    'BALANCE_CHEMICAL_SPECIES': node('continuum_balance',
        ['BALANCE_CLASSICAL_MASS', 'ROOT_LOCAL_ELEMENTAL_CONSERVATION',
         'INPUT_COMPOSITION', 'BRIDGE_LOCAL_CONSERVATION_TO_BOX'],
        ['GeoLean.Continuum.LocalFieldToBoxBalance',
         'GeoLean.Continuum.SpeciesReactionInvariant',
         'GeoLean.Coupling.ReactionConstitutiveBalance',
         'GeoLean.Physics.ConstitutiveFluxDerivatives'],
        'SHARED_BRIDGE_PARTIAL'),
    'APPROX_NEWTONIAN_GRAVITY': node('approximation',
        ['ROOT_RELATIVITY',
         'INPUT_DOMAIN_GEOMETRY', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Physics.NewtonianColumnGravity'], 'SHARED_BRIDGE_PARTIAL'),
    'APPROX_RADIATIVE_TRANSFER': node('approximation',
        ['ROOT_MAXWELL', 'BALANCE_ENERGY_ENTROPY',
         'INPUT_COMPOSITION', 'INPUT_CONSTITUTIVE_LAW',
         'INPUT_REGIME_SCALE']),
    'APPROX_SHALLOW_ICE_SHELF': node('approximation',
        ['BALANCE_CLASSICAL_MASS', 'BALANCE_LINEAR_MOMENTUM',
         'BALANCE_ANGULAR_MOMENTUM', 'APPROX_NEWTONIAN_GRAVITY',
         'BRIDGE_LOCAL_CONSERVATION_TO_1D_CELL',
         'INPUT_DOMAIN_GEOMETRY', 'INPUT_CONSTITUTIVE_LAW',
         'INPUT_INITIAL_CONDITION', 'INPUT_BOUNDARY_CONDITION',
         'INPUT_REGIME_SCALE'],
        ['GeoLean.Dynamics.UaMassContinuity', 'GeoLean.Dynamics.UaSSAScaling'],
        'SHARED_BRIDGE_PARTIAL'),
    'APPROX_ELASTIC_WAVES': node('approximation',
        ['BALANCE_LINEAR_MOMENTUM', 'BALANCE_ANGULAR_MOMENTUM',
         'BALANCE_ENERGY_ENTROPY',
         'INPUT_CONSTITUTIVE_LAW', 'INPUT_INITIAL_CONDITION',
         'INPUT_BOUNDARY_CONDITION'],
        ['GeoLean.Physics.LinearElasticWave',
         'GeoLean.Physics.IsotropicElasticDisplacement',
         'GeoLean.Physics.IsotropicElasticWaves',
         'GeoLean.Physics.CauchyAngularMomentum'], 'SHARED_BRIDGE_PARTIAL'),
    'APPROX_QUASISTATIC_EM': node('approximation',
        ['ROOT_MAXWELL', 'BALANCE_CHARGE', 'INPUT_CONSTITUTIVE_LAW',
         'INPUT_REGIME_SCALE', 'INPUT_BOUNDARY_CONDITION'],
        ['GeoLean.Physics.SimPEGMaxwellElimination',
         'GeoLean.Physics.SimPEGMaxwellEnergy',
         'GeoLean.Physics.DiagonalMassPositivity',
         'GeoLean.Physics.SimPEGDiagonalUniqueness',
         'GeoLean.Physics.QuasistaticDisplacementCurrent'], 'SHARED_BRIDGE_PARTIAL'),
    'APPROX_FLUID_HYDROSTATIC': node('approximation',
        ['BALANCE_CLASSICAL_MASS', 'BALANCE_LINEAR_MOMENTUM',
         'BALANCE_ENERGY_ENTROPY', 'APPROX_NEWTONIAN_GRAVITY',
         'BRIDGE_LOCAL_CONSERVATION_TO_1D_CELL',
         'INPUT_REGIME_SCALE',
         'INPUT_DOMAIN_GEOMETRY', 'INPUT_BOUNDARY_CONDITION'],
        ['GeoLean.Dynamics.ThetisHydrostaticPressure',
         'GeoLean.Continuum.HydrostaticColumnError',
         'GeoLean.Physics.NewtonianColumnGravity',
         'GeoLean.SeaIce.LayerMomentumThickness'], 'SHARED_BRIDGE_PARTIAL'),
    'APPROX_POROUS_FLOW': node('approximation',
        ['BALANCE_CLASSICAL_MASS', 'INPUT_CONSTITUTIVE_LAW',
         'INPUT_DOMAIN_GEOMETRY', 'INPUT_BOUNDARY_CONDITION'],
        ['GeoLean.Hydrogeology.DarcyTravel',
         'GeoLean.Hydrogeology.DarcyLayerBalance'], 'SHARED_BRIDGE_PARTIAL'),
    'APPROX_REACTIVE_TRANSPORT': node('approximation',
        ['BALANCE_CHEMICAL_SPECIES', 'BALANCE_ENERGY_ENTROPY',
         'INPUT_CONSTITUTIVE_LAW', 'INPUT_COUPLING'],
        ['GeoLean.Coupling.ReactionConstitutiveBalance'], 'SHARED_BRIDGE_PARTIAL'),
    'APPROX_SEDIMENT_TRANSPORT': node('approximation',
        ['BALANCE_CLASSICAL_MASS', 'BALANCE_LINEAR_MOMENTUM',
         'INPUT_CONSTITUTIVE_LAW', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Geophysics.GrainShapeTransport'], 'SHARED_BRIDGE_PARTIAL'),
    'APPROX_ECOLOGICAL_PROCESS': node('approximation',
        ['BALANCE_CLASSICAL_MASS', 'BALANCE_ENERGY_ENTROPY',
         'INPUT_CONSTITUTIVE_LAW', 'INPUT_BIOLOGICAL_MECHANISM',
         'INPUT_COUPLING'],
        status='UNIMPLEMENTED'),
    'APPROX_GEOCHRONOLOGY': node('approximation',
        ['ROOT_STANDARD_MODEL', 'INPUT_COMPOSITION',
         'INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Geochemistry.RadiometricIsochron'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_FINITE_VOLUME': node('numerical_method',
        ['BALANCE_CLASSICAL_MASS', 'INPUT_DOMAIN_GEOMETRY',
         'BRIDGE_EXACT_BALANCE_TO_NUMERICAL_RESIDUAL'],
        ['GeoLean.Continuum.LocalFieldToBoxBalance',
         'GeoLean.Continuum.OrientedMeshConservation',
         'GeoLean.Numerics.ContinuousToNumericalResidual'],
        'SHARED_BRIDGE_PARTIAL'),
    'METHOD_FINITE_ELEMENT': node('numerical_method',
        ['INPUT_DOMAIN_GEOMETRY', 'INPUT_BOUNDARY_CONDITION'],
        ['GeoLean.FEM.WeakSolution', 'GeoLean.FEM.Reliability'],
        'SHARED_BRIDGE_PARTIAL'),
    'METHOD_TIME_EVOLUTION': node('numerical_method',
        ['INPUT_INITIAL_CONDITION', 'INPUT_REGIME_SCALE',
         'BRIDGE_FINITE_TIME_TO_NUMERICAL_RESIDUAL'],
        ['GeoLean.Dynamics.ValidatedEvolution',
         'GeoLean.Numerics.TimeIntegratedInventoryResidual',
         'GeoLean.Numerics.ExplicitEulerResidual',
         'GeoLean.Numerics.ExplicitEulerAccumulation',
         'GeoLean.Numerics.ExplicitEulerConvergence',
         'GeoLean.Numerics.ExplicitEulerLimit',
         'GeoLean.Numerics.VectorExplicitEulerResidual',
         'GeoLean.Numerics.VectorExplicitEulerAccumulation',
         'GeoLean.Numerics.VectorExplicitEulerConvergence',
         'GeoLean.Numerics.VectorExplicitEulerLimit',
         'GeoLean.Numerics.VectorNonuniformExplicitEulerAccumulation',
         'GeoLean.Numerics.VectorNonuniformExplicitEulerLimit',
         'GeoLean.Numerics.VectorImplicitEulerResidual',
         'GeoLean.Numerics.VectorImplicitEulerAccumulation',
         'GeoLean.Numerics.VectorNonuniformImplicitEulerAccumulation',
         'GeoLean.Numerics.VectorNonuniformImplicitEulerLowerBound'],
        'SHARED_BRIDGE_PARTIAL'),
    'METHOD_INTEGER_SUBCYCLING': node('numerical_method',
        ['INPUT_REGIME_SCALE'], ['GeoLean.Numerics.IntegerSubcycling'],
        'SHARED_BRIDGE_PARTIAL'),
    'METHOD_ALE_AFFINE_COLUMN': node('numerical_method',
        ['INPUT_DOMAIN_GEOMETRY', 'INPUT_BOUNDARY_CONDITION',
         'INPUT_REGIME_SCALE', 'INPUT_COUPLING'],
        ['GeoLean.Dynamics.ThetisALEColumn'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_AFFINE_ERROR_MOMENTS': node('mathematical_bridge',
        ['INPUT_SAMPLING_DEPENDENCE', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.AffineErrorMoments'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_CONDITIONAL_ERROR_LIKELIHOOD': node('mathematical_bridge',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_SAMPLING_DEPENDENCE', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.ProductErrorLikelihood'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_INDEPENDENT_RESIDUAL_LAWS': node('mathematical_bridge',
        ['BRIDGE_GAMMA_EXPONENTIAL_MOMENT', 'BRIDGE_CONDITIONAL_ERROR_LIKELIHOOD',
         'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.IndependentResidualLaws'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_GAUSSIAN_MEDIAN_DEVIATION': node('mathematical_bridge',
        ['BRIDGE_REAL_LAW_QUANTILE', 'BRIDGE_TRUNCATED_GAUSSIAN_LAW', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.GaussianMedianDeviation'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_FLAT_PRIOR_RANKING': node('mathematical_bridge',
        modules=['GeoLean.Statistics.PosteriorRanking'], status='SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_POSITIVE_LOG_RESIDUAL': node('mathematical_bridge',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.LogRatioResidual'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_PAIRED_AFFINE_EFFICIENCY': node('mathematical_bridge',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.AffineForecastScores', 'GeoLean.Statistics.PairedAffineInvariance'],
        'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_REFERENCED_BOX_COX': node('mathematical_bridge',
        ['INPUT_REGIME_SCALE'], ['GeoLean.Statistics.ReferencedBoxCox'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_GR4J_CATCHMENT_REPLAY': node('numerical_method',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE', 'INPUT_SAMPLING_DEPENDENCE']),
    'METHOD_PAIRED_FORECAST_EFFICIENCY': node('numerical_method',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.ForecastEfficiency', 'GeoLean.Numerics.ForecastEfficiencyError',
         'GeoLean.Statistics.AffineForecastScores', 'GeoLean.Statistics.ScoreBenchmarkContours',
         'GeoLean.Statistics.ExactForecastEfficiency'],
        'SHARED_BRIDGE_PARTIAL'),
    'METHOD_FINITE_PAIRED_RMSE': node('numerical_method',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.ForecastEfficiency', 'GeoLean.Statistics.FiniteRMSE'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_FINITE_ERROR_MAGNITUDE_MOMENTS': node('mathematical_bridge',
        ['METHOD_FINITE_PAIRED_RMSE', 'BRIDGE_FINITE_VARIABILITY', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.FiniteErrorMagnitude'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_CITED_PRECIPITATION_PAIRED_COMPARISONS': node('numerical_method',
        ['BRIDGE_FINITE_ERROR_MAGNITUDE_MOMENTS', 'INPUT_OBSERVATION_OPERATOR',
         'INPUT_DOMAIN_GEOMETRY', 'INPUT_SAMPLING_DEPENDENCE']),
    'METHOD_PAIRED_SCORE_OPTIMIZATION': node('numerical_method',
        ['METHOD_PAIRED_FORECAST_EFFICIENCY', 'METHOD_PAIRED_LEAST_SQUARES'],
        ['GeoLean.Statistics.EfficiencyOptimization'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_BINARY_FORECAST_VERIFICATION': node('numerical_method',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_SAMPLING_DEPENDENCE', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.BinaryForecastTable', 'GeoLean.Statistics.BinaryForecastScores'],
        'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_ODDS_RATIO_ROC': node('mathematical_bridge',
        ['METHOD_BINARY_FORECAST_VERIFICATION'],
        ['GeoLean.Statistics.OddsRatioRoc'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_BINARY_FORECAST_UNCERTAINTY': node('mathematical_bridge',
        ['METHOD_BINARY_FORECAST_VERIFICATION', 'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.BinaryForecastUncertainty'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_PROPER_SCORE_COMPOSITION': node('numerical_method',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.ProperScoreComposition'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_SQUARED_FEATURE_SCORE': node('mathematical_bridge',
        ['METHOD_PROPER_SCORE_COMPOSITION', 'BRIDGE_AFFINE_ERROR_MOMENTS'],
        ['GeoLean.Statistics.SquaredFeatureScore'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_VARIOGRAM_SCORE': node('numerical_method',
        ['BRIDGE_SQUARED_FEATURE_SCORE', 'INPUT_DOMAIN_GEOMETRY', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.VariogramScore'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_FINITE_ENSEMBLE_RISK': node('mathematical_bridge',
        ['BRIDGE_SQUARED_FEATURE_SCORE', 'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.FiniteEnsembleRisk'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_IID_FEATURE_MEAN': node('mathematical_bridge',
        ['BRIDGE_FINITE_ENSEMBLE_RISK', 'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.IIDFeatureMean'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_GAUSSIAN_RMSE_TABLE_REPLAY': node('numerical_method',
        ['BRIDGE_IID_FEATURE_MEAN', 'BRIDGE_FINITE_ERROR_MAGNITUDE_MOMENTS',
         'BRIDGE_GAUSSIAN_ABSOLUTE_MOMENTS']),
    'METHOD_ENSEMBLE_RANK_COUPLING': node('numerical_method',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.EnsembleRankCoupling'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_COMPOUND_POISSON_MOMENTS': node('mathematical_bridge',
        ['BRIDGE_AFFINE_ERROR_MOMENTS', 'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.PoissonCompoundMoments'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_GAUSSIAN_ABSOLUTE_MOMENTS': node('mathematical_bridge',
        ['INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.GaussianAbsoluteMoments'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_GAUSSIAN_DIFFERENCE_MOMENTS': node('mathematical_bridge',
        ['BRIDGE_GAUSSIAN_ABSOLUTE_MOMENTS', 'BRIDGE_AFFINE_ERROR_MOMENTS',
         'INPUT_DOMAIN_GEOMETRY', 'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.GaussianDifferenceMoments'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_GAUSSIAN_SHIFTED_ABSOLUTE_MOMENTS': node('mathematical_bridge',
        ['BRIDGE_GAUSSIAN_ABSOLUTE_MOMENTS'],
        ['GeoLean.Statistics.GaussianShiftedAbsoluteMoments'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_GAUSSIAN_SHIFTED_DIFFERENCE_MOMENTS': node('mathematical_bridge',
        ['BRIDGE_GAUSSIAN_SHIFTED_ABSOLUTE_MOMENTS', 'BRIDGE_GAUSSIAN_DIFFERENCE_MOMENTS',
         'METHOD_VARIOGRAM_SCORE'],
        ['GeoLean.Statistics.GaussianShiftedDifferenceMoments'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_GEOMETRIC_SERIES_REMAINDER': node('numerical_method', [],
        ['GeoLean.Numerics.GeometricSeriesRemainder'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_GAUSSIAN_SHIFTED_MOMENT_TRUNCATION': node('numerical_method',
        ['BRIDGE_GAUSSIAN_SHIFTED_ABSOLUTE_MOMENTS', 'METHOD_GEOMETRIC_SERIES_REMAINDER'],
        ['GeoLean.Statistics.GaussianShiftedMomentTruncation'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_VARIOGRAM_MOMENT_ERROR': node('numerical_method',
        ['METHOD_VARIOGRAM_SCORE', 'BRIDGE_SQUARED_FEATURE_SCORE', 'BRIDGE_FINITE_ENSEMBLE_RISK'],
        ['GeoLean.Statistics.VariogramMomentError'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_VARIOGRAM_PAIR_WEIGHTS': node('mathematical_bridge',
        ['METHOD_VARIOGRAM_SCORE'],
        ['GeoLean.Statistics.VariogramPairWeights'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_AUTOREGRESSIVE_MOMENTS': node('mathematical_bridge',
        ['BRIDGE_AFFINE_ERROR_MOMENTS', 'INPUT_INITIAL_CONDITION', 'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.AutoregressiveMoments'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_AUTOREGRESSIVE_COVARIANCE': node('mathematical_bridge',
        ['INPUT_DOMAIN_GEOMETRY', 'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.AutoregressiveCovariance'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_LAG_CORRELATION_KERNELS': node('mathematical_bridge',
        ['BRIDGE_AUTOREGRESSIVE_COVARIANCE', 'INPUT_DOMAIN_GEOMETRY', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.LagCorrelationKernels'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_GAUSSIAN_MATRIX_LAW': node('mathematical_bridge',
        ['BRIDGE_AFFINE_ERROR_MOMENTS', 'INPUT_DOMAIN_GEOMETRY', 'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.GaussianMatrixLaw'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_QUADRATIC_PULSE_OVERLAP': node('mathematical_bridge',
        ['INPUT_DOMAIN_GEOMETRY', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.QuadraticPulseOverlap'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_KERNEL_FEATURE_SCORE': node('mathematical_bridge',
        ['METHOD_PROPER_SCORE_COMPOSITION', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.KernelFeatureScore'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_DAWID_SEBASTIANI_SCORE': node('numerical_method',
        ['METHOD_PROPER_SCORE_COMPOSITION', 'BRIDGE_AFFINE_ERROR_MOMENTS',
         'INPUT_DOMAIN_GEOMETRY'],
        ['GeoLean.Statistics.DawidSebastianiScore'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_LAPLACE_POWER': node('mathematical_bridge',
        ['INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.LaplacePower'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_GAUSSIAN_KERNEL_DISTANCE': node('mathematical_bridge',
        ['INPUT_DOMAIN_GEOMETRY', 'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.GaussianKernelDistance'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_ENERGY_SCORE': node('numerical_method',
        ['BRIDGE_KERNEL_FEATURE_SCORE', 'BRIDGE_SQUARED_FEATURE_SCORE',
         'INPUT_DOMAIN_GEOMETRY', 'INPUT_SAMPLING_DEPENDENCE',
         'BRIDGE_LAPLACE_POWER', 'BRIDGE_GAUSSIAN_KERNEL_DISTANCE'],
        ['GeoLean.Statistics.EnergyScore', 'GeoLean.Statistics.StrictEnergyScore'],
        'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_FINITE_DISTANCE_ENSEMBLE': node('mathematical_bridge',
        ['BRIDGE_SQUARED_FEATURE_SCORE', 'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.EnergyScore'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_CONTINUOUS_RANKED_PROBABILITY_SCORE': node('numerical_method',
        ['BRIDGE_FINITE_DISTANCE_ENSEMBLE', 'INPUT_DOMAIN_GEOMETRY', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.ContinuousRankedProbabilityScore'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_PROBABILITY_WEIGHTED_CRPS': node('mathematical_bridge',
        ['METHOD_CONTINUOUS_RANKED_PROBABILITY_SCORE'],
        ['GeoLean.Statistics.ProbabilityWeightedCRPS'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_REAL_LAW_QUANTILE': node('mathematical_bridge',
        ['INPUT_DOMAIN_GEOMETRY'],
        ['GeoLean.Statistics.RealLawQuantile'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_MIDPOINT_QUANTILE_CRPS': node('numerical_method',
        ['BRIDGE_REAL_LAW_QUANTILE', 'METHOD_CONTINUOUS_RANKED_PROBABILITY_SCORE'],
        ['GeoLean.Statistics.QuantileEnsembleCRPS'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_POLYNOMIAL_SIMPSON_QUADRATURE': node('numerical_method', [],
        ['GeoLean.Numerics.SimpsonPolynomialError'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_LINEAR_CDF_INTERPOLATION': node('numerical_method',
        ['METHOD_CONTINUOUS_RANKED_PROBABILITY_SCORE', 'METHOD_POLYNOMIAL_SIMPSON_QUADRATURE'],
        ['GeoLean.Statistics.LinearCDFInterpolation'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_PIECEWISE_LINEAR_CDF_LAW': node('mathematical_bridge',
        ['METHOD_LINEAR_CDF_INTERPOLATION', 'BRIDGE_REAL_LAW_QUANTILE'],
        ['GeoLean.Statistics.PiecewiseLinearCDF'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_QUANTILE_KNOT_SELECTION': node('mathematical_bridge',
        ['BRIDGE_PIECEWISE_LINEAR_CDF_LAW', 'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.QuantileKnotSelection'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_COMPACT_CDF_SCORE_ERROR': node('numerical_method',
        ['METHOD_MIDPOINT_QUANTILE_CRPS', 'METHOD_CONTINUOUS_RANKED_PROBABILITY_SCORE'],
        ['GeoLean.Statistics.CompactCDFScoreError'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_GAUSSIAN_CRPS_REFERENCE': node('numerical_method',
        ['METHOD_CONTINUOUS_RANKED_PROBABILITY_SCORE', 'METHOD_GAUSSIAN_SHIFTED_MOMENT_TRUNCATION'],
        ['GeoLean.Statistics.GaussianCRPS'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_FINITE_MEASURE_MIXTURE': node('mathematical_bridge', [],
        ['GeoLean.Statistics.FiniteMeasureMixture'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_GAUSSIAN_TRUNCATED_FIRST_MOMENT': node('mathematical_bridge',
        ['BRIDGE_GAUSSIAN_SHIFTED_ABSOLUTE_MOMENTS', 'METHOD_CONTINUOUS_RANKED_PROBABILITY_SCORE'],
        ['GeoLean.Statistics.GaussianTruncatedMoments'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_GAUSSIAN_MIXTURE_CRPS_REFERENCE': node('numerical_method',
        ['BRIDGE_FINITE_MEASURE_MIXTURE', 'BRIDGE_GAUSSIAN_TRUNCATED_FIRST_MOMENT',
         'METHOD_GAUSSIAN_CRPS_REFERENCE'],
        ['GeoLean.Statistics.GaussianMixtureCRPS'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_GAUSSIAN_EXPONENTIAL_TILT': node('mathematical_bridge', [],
        ['GeoLean.Statistics.GaussianExponentialTilt'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_GAUSSIAN_ORDERING_PROBABILITY': node('mathematical_bridge',
        ['METHOD_GAUSSIAN_MIXTURE_CRPS_REFERENCE'],
        ['GeoLean.Statistics.GaussianOrderingProbability'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_SCALAR_CRPS_TRUNCATED_MOMENTS': node('mathematical_bridge',
        ['BRIDGE_PROBABILITY_WEIGHTED_CRPS', 'METHOD_CONTINUOUS_RANKED_PROBABILITY_SCORE'],
        ['GeoLean.Statistics.ScalarCRPSTruncatedMoments'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_LOGNORMAL_LAW': node('mathematical_bridge',
        ['BRIDGE_GAUSSIAN_EXPONENTIAL_TILT', 'METHOD_CONTINUOUS_RANKED_PROBABILITY_SCORE'],
        ['GeoLean.Statistics.LognormalLaw'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_LOGNORMAL_CRPS_REFERENCE': node('numerical_method',
        ['BRIDGE_LOGNORMAL_LAW', 'BRIDGE_SCALAR_CRPS_TRUNCATED_MOMENTS',
         'BRIDGE_GAUSSIAN_ORDERING_PROBABILITY'],
        ['GeoLean.Statistics.LognormalCRPS', 'GeoLean.Statistics.LognormalDegenerateCRPS'],
        'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_UPPER_TAIL_CONDITIONAL_LAW': node('mathematical_bridge',
        ['METHOD_CONTINUOUS_RANKED_PROBABILITY_SCORE'],
        ['GeoLean.Statistics.UpperTailConditionalLaw'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_SCALAR_CDF_WEIGHTED_INTEGRAL': node('mathematical_bridge',
        ['BRIDGE_SCALAR_CRPS_TRUNCATED_MOMENTS'],
        ['GeoLean.Statistics.ScalarCDFWeightedIntegral'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_TRUNCATED_GAUSSIAN_LAW': node('mathematical_bridge',
        ['BRIDGE_UPPER_TAIL_CONDITIONAL_LAW', 'BRIDGE_GAUSSIAN_TRUNCATED_FIRST_MOMENT'],
        ['GeoLean.Statistics.TruncatedGaussianLaw'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_GAUSSIAN_DENSITY_SQUARE': node('mathematical_bridge',
        ['BRIDGE_TRUNCATED_GAUSSIAN_LAW'],
        ['GeoLean.Statistics.GaussianDensitySquare'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_TRUNCATED_NORMAL_CRPS_REFERENCE': node('numerical_method',
        ['BRIDGE_TRUNCATED_GAUSSIAN_LAW', 'BRIDGE_GAUSSIAN_DENSITY_SQUARE',
         'BRIDGE_SCALAR_CDF_WEIGHTED_INTEGRAL'],
        ['GeoLean.Statistics.TruncatedGaussianCRPS'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_GAUSSIAN_UPPER_SECOND_MOMENT': node('mathematical_bridge',
        ['BRIDGE_TRUNCATED_GAUSSIAN_LAW'],
        ['GeoLean.Statistics.GaussianUpperSecondMoment'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_SQUARED_TRUNCATED_GAUSSIAN_LAW': node('mathematical_bridge',
        ['BRIDGE_GAUSSIAN_UPPER_SECOND_MOMENT'],
        ['GeoLean.Statistics.SquaredTruncatedGaussianLaw'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_SQUARED_TRUNCATED_NORMAL_CRPS_REFERENCE': node('numerical_method',
        ['BRIDGE_SQUARED_TRUNCATED_GAUSSIAN_LAW', 'BRIDGE_GAUSSIAN_DENSITY_SQUARE',
         'BRIDGE_SCALAR_CDF_WEIGHTED_INTEGRAL', 'METHOD_TRUNCATED_NORMAL_CRPS_REFERENCE'],
        ['GeoLean.Statistics.SquaredTruncatedGaussianCRPS'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_SCALAR_CRPS_SURVIVAL': node('mathematical_bridge',
        ['BRIDGE_SCALAR_CDF_WEIGHTED_INTEGRAL'],
        ['GeoLean.Statistics.ScalarCRPSSurvival'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_GENERALIZED_PARETO_LAW': node('mathematical_bridge',
        ['METHOD_CONTINUOUS_RANKED_PROBABILITY_SCORE'],
        ['GeoLean.Statistics.GeneralizedParetoLaw'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_GENERALIZED_PARETO_CRPS_REFERENCE': node('numerical_method',
        ['BRIDGE_GENERALIZED_PARETO_LAW', 'BRIDGE_SCALAR_CRPS_SURVIVAL'],
        ['GeoLean.Statistics.GeneralizedParetoCRPS'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_BETA_LAW': node('mathematical_bridge',
        ['METHOD_CONTINUOUS_RANKED_PROBABILITY_SCORE'],
        ['GeoLean.Statistics.BetaLaw'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_BETA_CRPS_REFERENCE': node('numerical_method',
        ['BRIDGE_BETA_LAW', 'BRIDGE_SCALAR_CDF_WEIGHTED_INTEGRAL'],
        ['GeoLean.Statistics.BetaCRPS'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_GAMMA_LAW': node('mathematical_bridge',
        ['METHOD_CONTINUOUS_RANKED_PROBABILITY_SCORE'],
        ['GeoLean.Statistics.GammaLaw'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_GAMMA_EXPONENTIAL_MOMENT': node('mathematical_bridge',
        ['BRIDGE_GAMMA_LAW', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.GammaExponentialMoment'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_EXPONENTIAL_MIDPOINT_BINS': node('numerical_method',
        ['INPUT_REGIME_SCALE'],
        ['GeoLean.Numerics.ExponentialMidpointBins'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_GENERALIZED_EXTREME_VALUE_LAW': node('mathematical_bridge',
        ['BRIDGE_GAMMA_LAW', 'BRIDGE_PROBABILITY_WEIGHTED_CRPS', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.GeneralizedExtremeValueLaw'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_GENERALIZED_EXTREME_VALUE_CRPS': node('mathematical_bridge',
        ['BRIDGE_GENERALIZED_EXTREME_VALUE_LAW', 'BRIDGE_SCALAR_CRPS_TRUNCATED_MOMENTS',
         'BRIDGE_PROBABILITY_WEIGHTED_CRPS'],
        ['GeoLean.Statistics.GeneralizedExtremeValueCRPS'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_GEV_RETURN_LEVEL': node('mathematical_bridge',
        ['BRIDGE_GENERALIZED_EXTREME_VALUE_LAW', 'BRIDGE_REAL_LAW_QUANTILE'],
        ['GeoLean.Statistics.GEVReturnLevel'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_GEV_VARIANCE': node('mathematical_bridge',
        ['BRIDGE_GENERALIZED_EXTREME_VALUE_LAW', 'BRIDGE_GAMMA_LAW'],
        ['GeoLean.Statistics.GEVVariance'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_CRPS_SECOND_MOMENT_TAIL': node('numerical_method',
        ['BRIDGE_SCALAR_CRPS_SURVIVAL'],
        ['GeoLean.Statistics.ScalarCRPSMomentTail'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_GAMMA_CRPS_REFERENCE': node('numerical_method',
        ['BRIDGE_SCALAR_CDF_WEIGHTED_INTEGRAL', 'BRIDGE_GAMMA_LAW'],
        ['GeoLean.Statistics.GammaCRPS', 'GeoLean.Statistics.ScheuererMoellerGammaReference'],
        'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_LEFT_CENSORED_REAL_LAW': node('mathematical_bridge',
        ['METHOD_CONTINUOUS_RANKED_PROBABILITY_SCORE'],
        ['GeoLean.Statistics.LeftCensoredRealLaw'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_CDF_DENSITY_CALCULUS': node('mathematical_bridge',
        ['METHOD_CONTINUOUS_RANKED_PROBABILITY_SCORE'],
        ['GeoLean.Statistics.ScalarCDFDensity'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_GAMMA_SQUARE_CDF_INTEGRAL': node('mathematical_bridge',
        ['BRIDGE_CDF_DENSITY_CALCULUS', 'METHOD_GAMMA_CRPS_REFERENCE'],
        ['GeoLean.Statistics.GammaLowerSquareCDF'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_EMPIRICAL_CRPS_FITTING': node('mathematical_bridge',
        ['METHOD_CONTINUOUS_RANKED_PROBABILITY_SCORE', 'INPUT_OBSERVATION_OPERATOR'],
        ['GeoLean.Statistics.EmpiricalCRPSFitting'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_CENSORED_SHIFTED_GAMMA_CRPS': node('numerical_method',
        ['BRIDGE_LEFT_CENSORED_REAL_LAW', 'METHOD_GAMMA_CRPS_REFERENCE',
         'METHOD_CRPS_SECOND_MOMENT_TAIL', 'BRIDGE_GAMMA_SQUARE_CDF_INTEGRAL',
         'BRIDGE_EMPIRICAL_CRPS_FITTING'],
        ['GeoLean.Statistics.ScheuererHamill2015CensoredGamma',
         'GeoLean.Statistics.ScheuererHamill2015CensoredGammaCRPS'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_WEIGHTED_FINITE_LAW': node('mathematical_bridge',
        ['METHOD_CONTINUOUS_RANKED_PROBABILITY_SCORE'],
        ['GeoLean.Statistics.WeightedFiniteLaw'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_NEIGHBORHOOD_TAPER': node('mathematical_bridge',
        ['INPUT_DOMAIN_GEOMETRY'],
        ['GeoLean.Statistics.NeighborhoodTaper'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_NORMALIZED_LOG_LINK': node('mathematical_bridge',
        ['INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.NormalizedLogLink'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_EMPIRICAL_QUANTILE_MAPPING': node('mathematical_bridge',
        ['BRIDGE_WEIGHTED_FINITE_LAW', 'BRIDGE_WEIGHTED_EMPIRICAL_QUANTILE', 'BRIDGE_REAL_LAW_QUANTILE'],
        ['GeoLean.Statistics.EmpiricalQuantileMapping'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_QUANTILE_DELTA_MAPPING': node('mathematical_bridge',
        ['BRIDGE_EMPIRICAL_QUANTILE', 'BRIDGE_REAL_LAW_QUANTILE', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.QuantileDeltaMapping'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_EMPIRICAL_ORDINAL_REORDERING': node('mathematical_bridge',
        ['METHOD_ENSEMBLE_RANK_COUPLING', 'BRIDGE_WEIGHTED_FINITE_LAW', 'BRIDGE_REAL_LAW_QUANTILE'],
        ['GeoLean.Statistics.EmpiricalRankReordering'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_CANNON_PRECIPITATION_QDM': node('numerical_method',
        ['BRIDGE_QUANTILE_DELTA_MAPPING', 'BRIDGE_EMPIRICAL_QUANTILE_MAPPING',
         'INPUT_DOMAIN_GEOMETRY', 'INPUT_OBSERVATION_OPERATOR', 'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.Cannon2015QuantileDeltaMapping'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_GEV_RETURN_LEVEL_REPLAY': node('numerical_method',
        ['BRIDGE_GEV_RETURN_LEVEL', 'BRIDGE_GEV_VARIANCE', 'BRIDGE_BETA_LAW',
         'INPUT_OBSERVATION_OPERATOR', 'INPUT_SAMPLING_DEPENDENCE', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.Cannon2015GEVReturnLevels'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_CANNON_CMIP5_EXTREMES_REPLAY': node('numerical_method',
        ['METHOD_CANNON_PRECIPITATION_QDM', 'METHOD_GEV_RETURN_LEVEL_REPLAY']),
    'METHOD_ROTATED_MULTIVARIATE_QDM': node('numerical_method',
        ['BRIDGE_QUANTILE_DELTA_MAPPING', 'BRIDGE_EMPIRICAL_ORDINAL_REORDERING',
         'METHOD_ENERGY_SCORE', 'INPUT_DOMAIN_GEOMETRY', 'INPUT_OBSERVATION_OPERATOR',
         'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.Cannon2018MBCn'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_NPDFT_RANDOM_ROTATION_CONVERGENCE': node('numerical_method',
        ['INPUT_DOMAIN_GEOMETRY', 'INPUT_SAMPLING_DEPENDENCE', 'BRIDGE_REAL_LAW_QUANTILE']),
    'METHOD_MBCN_CLIMATE_VALIDATION_REPLAY': node('numerical_method',
        ['METHOD_ROTATED_MULTIVARIATE_QDM', 'METHOD_NPDFT_RANDOM_ROTATION_CONVERGENCE']),
    'BRIDGE_EXTREMA_RANGE': node('mathematical_bridge',
        ['INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.ExtremaRange'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_SEASONAL_TRAINING_WINDOW': node('mathematical_bridge',
        ['BRIDGE_EMPIRICAL_QUANTILE_MAPPING', 'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.SeasonalTrainingWindow'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_TEMPERATURE_RANGE_QUANTILE_CORRECTION': node('numerical_method',
        ['BRIDGE_EXTREMA_RANGE', 'BRIDGE_SEASONAL_TRAINING_WINDOW', 'METHOD_FINITE_PAIRED_RMSE',
         'INPUT_DOMAIN_GEOMETRY', 'INPUT_OBSERVATION_OPERATOR'],
        ['GeoLean.Statistics.Thrasher2012DailyTemperature'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_CMIP3_TEMPERATURE_VALIDATION_REPLAY': node('numerical_method',
        ['METHOD_TEMPERATURE_RANGE_QUANTILE_CORRECTION', 'INPUT_SAMPLING_DEPENDENCE']),
    'METHOD_PRECIPITATION_QUANTILE_ADJUSTMENT': node('numerical_method',
        ['BRIDGE_EMPIRICAL_QUANTILE_MAPPING', 'INPUT_OBSERVATION_OPERATOR',
         'INPUT_SAMPLING_DEPENDENCE', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.ScheuererHamill2015Preprocessing'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_PRECIPITATION_NEIGHBORHOOD_PREDICTORS': node('numerical_method',
        ['BRIDGE_WEIGHTED_FINITE_LAW', 'BRIDGE_NEIGHBORHOOD_TAPER',
         'METHOD_PRECIPITATION_QUANTILE_ADJUSTMENT', 'INPUT_OBSERVATION_OPERATOR',
         'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.ScheuererHamill2015Neighborhood'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_PRECIPITATION_CSGD_REGRESSION': node('numerical_method',
        ['METHOD_CENSORED_SHIFTED_GAMMA_CRPS', 'METHOD_PRECIPITATION_NEIGHBORHOOD_PREDICTORS',
         'BRIDGE_NORMALIZED_LOG_LINK'],
        ['GeoLean.Statistics.ScheuererHamill2015Regression'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_PRECIPITATION_CSGD_PREPROCESSED_SCORE': node('numerical_method',
        ['METHOD_PRECIPITATION_QUANTILE_ADJUSTMENT', 'METHOD_PRECIPITATION_CSGD_REGRESSION'],
        ['GeoLean.Statistics.ScheuererHamill2015PreprocessedScore'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_PRECIPITATION_CSGD_FIGURE_CONFIGURATION': node('numerical_method',
        ['METHOD_PRECIPITATION_CSGD_REGRESSION', 'BRIDGE_FINITE_DISTANCE_ENSEMBLE'],
        ['GeoLean.Statistics.ScheuererHamill2015FigureConfiguration'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_GEV_CRPS_REFERENCE': node('numerical_method',
        ['BRIDGE_GENERALIZED_EXTREME_VALUE_CRPS', 'METHOD_CONTINUOUS_RANKED_PROBABILITY_SCORE',
         'BRIDGE_REAL_LAW_QUANTILE'],
        ['GeoLean.Statistics.ZamoNaveauGeneralizedExtremeValueReference',
         'GeoLean.Statistics.GumbelExponentialIntegral',
         'GeoLean.Statistics.GumbelCRPS',
         'GeoLean.Statistics.ZamoNaveauGumbelReference'],
        'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_LOGISTIC_LAW': node('mathematical_bridge',
        ['METHOD_CONTINUOUS_RANKED_PROBABILITY_SCORE'],
        ['GeoLean.Statistics.LogisticLaw'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_LOGISTIC_CRPS_REFERENCES': node('numerical_method',
        ['BRIDGE_LOGISTIC_LAW', 'BRIDGE_SCALAR_CRPS_SURVIVAL'],
        ['GeoLean.Statistics.LogisticCRPS',
         'GeoLean.Statistics.Taillardat2016PointMassLogisticCRPS',
         'GeoLean.Statistics.TruncatedLogisticLaw',
         'GeoLean.Statistics.TruncatedLogisticCRPS',
         'GeoLean.Statistics.Taillardat2016TruncatedLogisticCRPS',
         'GeoLean.Statistics.Taillardat2016SquareRootPointMassLogisticTail',
         'GeoLean.Statistics.LogLogisticAnalyticBridges',
         'GeoLean.Statistics.LogLogisticHypergeometricBridge'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_CIRCULAR_ANGULAR_DISTANCE': node('mathematical_bridge',
        ['INPUT_DOMAIN_GEOMETRY', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.CircularCRPS'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_CIRCULAR_CONTINUOUS_RANKED_PROBABILITY_SCORE': node('numerical_method',
        ['BRIDGE_CIRCULAR_ANGULAR_DISTANCE', 'METHOD_PROBABILISTIC_ENSEMBLE_REPLAY'],
        ['GeoLean.Statistics.CircularCRPS'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_CIRCULAR_UNIFORM_HAAR_SCORE': node('mathematical_bridge',
        ['METHOD_CIRCULAR_CONTINUOUS_RANKED_PROBABILITY_SCORE',
         'INPUT_OBSERVATION_OPERATOR', 'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.CircularUniformCRPS'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_CIRCULAR_CRPS_REFERENCE': node('numerical_method',
        ['METHOD_CIRCULAR_CONTINUOUS_RANKED_PROBABILITY_SCORE',
         'BRIDGE_CIRCULAR_UNIFORM_HAAR_SCORE'],
        ['GeoLean.Statistics.CircularCRPS', 'GeoLean.Statistics.CircularUniformCRPS'],
        'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_EMPIRICAL_FOREST_CDF': node('mathematical_bridge',
        ['BRIDGE_WEIGHTED_EMPIRICAL_QUANTILE', 'INPUT_OBSERVATION_OPERATOR'],
        ['GeoLean.Statistics.EmpiricalForestCDF'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_QUANTILE_REGRESSION_FOREST_TRAINING': node('numerical_method',
        ['BRIDGE_EMPIRICAL_FOREST_CDF', 'INPUT_SAMPLING_DEPENDENCE', 'INPUT_REGIME_SCALE']),
    'METHOD_ENSEMBLE_MODEL_OUTPUT_STATISTICS': node('numerical_method',
        ['METHOD_GAUSSIAN_CRPS_REFERENCE', 'METHOD_SQUARED_TRUNCATED_NORMAL_CRPS_REFERENCE',
         'INPUT_OBSERVATION_OPERATOR', 'INPUT_SAMPLING_DEPENDENCE', 'INPUT_REGIME_SCALE']),
    'METHOD_RANK_HISTOGRAM_DIAGNOSTICS': node('numerical_method',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_SAMPLING_DEPENDENCE', 'BRIDGE_REAL_LAW_QUANTILE'],
        ['GeoLean.Statistics.FiniteRankDiagnostics'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_ORDERED_ENSEMBLE_MOMENTS': node('mathematical_bridge',
        ['BRIDGE_VARIOGRAM_PAIR_WEIGHTS'],
        ['GeoLean.Statistics.OrderedEnsembleMoments'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_ENSEMBLE_COVARIANCE_RANK': node('mathematical_bridge',
        ['INPUT_DOMAIN_GEOMETRY', 'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.EnsembleCovarianceRank'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_PROBABILISTIC_ENSEMBLE_REPLAY': node('numerical_method',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_SAMPLING_DEPENDENCE', 'INPUT_DOMAIN_GEOMETRY',
         'INPUT_REGIME_SCALE']),
    'BRIDGE_SEASONAL_MEAN_BENCHMARK': node('mathematical_bridge',
        ['METHOD_PAIRED_FORECAST_EFFICIENCY', 'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.SeasonalBenchmark'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_AFFINE_CALIBRATION_SKILL': node('mathematical_bridge',
        ['METHOD_PAIRED_SCORE_OPTIMIZATION'],
        ['GeoLean.Statistics.AffineCalibrationSkill'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_ABSOLUTE_POWER_HYDROGRAPH_SCORE': node('numerical_method',
        ['METHOD_PAIRED_SCORE_OPTIMIZATION', 'BRIDGE_POSITIVE_LOG_RESIDUAL'],
        ['GeoLean.Statistics.HydrographScore'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_CITATION_HISTORY_REPLAY': node('numerical_method',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_SAMPLING_DEPENDENCE']),
    'BRIDGE_GAUSSIAN_CONDITIONAL_REGRESSION': node('mathematical_bridge',
        ['INPUT_SAMPLING_DEPENDENCE', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.GaussianConditionalRegression'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_HBV_DISTRIBUTED_CALIBRATION': node('numerical_method',
        ['BALANCE_CLASSICAL_MASS', 'BRIDGE_LOCAL_CONSERVATION_TO_BOX',
         'INPUT_DOMAIN_GEOMETRY', 'INPUT_COMPOSITION', 'INPUT_CONSTITUTIVE_LAW',
         'INPUT_INITIAL_CONDITION', 'INPUT_BOUNDARY_CONDITION', 'INPUT_COUPLING',
         'INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE', 'INPUT_SAMPLING_DEPENDENCE']),
    'METHOD_HYMOD_RUNOFF_REPLAY': node('numerical_method',
        ['BALANCE_CLASSICAL_MASS', 'BRIDGE_LOCAL_CONSERVATION_TO_BOX',
         'INPUT_DOMAIN_GEOMETRY', 'INPUT_CONSTITUTIVE_LAW', 'INPUT_INITIAL_CONDITION',
         'INPUT_BOUNDARY_CONDITION', 'INPUT_COUPLING', 'INPUT_OBSERVATION_OPERATOR',
         'INPUT_REGIME_SCALE', 'INPUT_SAMPLING_DEPENDENCE']),
    'BRIDGE_TWO_LAYER_SOIL_WATER_BALANCE': node('mathematical_bridge',
        ['BALANCE_CLASSICAL_MASS', 'BRIDGE_LOCAL_CONSERVATION_TO_BOX',
         'INPUT_DOMAIN_GEOMETRY', 'INPUT_COMPOSITION', 'INPUT_COUPLING'],
        ['GeoLean.Hydrology.TwoLayerWaterBalance'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_QQE_ACCOUNTING_ALGEBRA': node('mathematical_bridge',
        ['INPUT_CONSTITUTIVE_LAW', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Hydrology.QQEAlgebra'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_QQE_WATER_SCARCITY_CHECKS': node('numerical_method',
        ['BRIDGE_QQE_ACCOUNTING_ALGEBRA', 'INPUT_OBSERVATION_OPERATOR'],
        ['GeoLean.Hydrology.Liu2016WaterScarcity'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_MORPHOMETRIC_RATIOS': node('mathematical_bridge',
        ['INPUT_DOMAIN_GEOMETRY', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Hydrology.MorphometricRatios'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_GILGEL_ABAY_MORPHOMETRY': node('numerical_method',
        ['BRIDGE_MORPHOMETRIC_RATIOS', 'INPUT_OBSERVATION_OPERATOR',
         'INPUT_SAMPLING_DEPENDENCE', 'METHOD_UNCERTAINTY_OBSERVATION'],
        ['GeoLean.Hydrology.GilgelAbayMorphometry'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_PERCENTAGE_DISCORDANCE': node('mathematical_bridge',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Geochronology.PercentageDiscordance'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_YARRABUBBA_DISCORDANCE': node('numerical_method',
        ['BRIDGE_PERCENTAGE_DISCORDANCE', 'INPUT_OBSERVATION_OPERATOR',
         'INPUT_SAMPLING_DEPENDENCE', 'METHOD_UNCERTAINTY_OBSERVATION'],
        ['GeoLean.Geochronology.YarrabubbaDiscordance'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_MICROTREMOR_HVSR': node('mathematical_bridge',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE',
         'METHOD_UNCERTAINTY_OBSERVATION'],
        ['GeoLean.ComputationalGeoscience.MicrotremorHVSR'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_SUSILO2024_MICROTREMOR': node('numerical_method',
        ['BRIDGE_MICROTREMOR_HVSR', 'INPUT_OBSERVATION_OPERATOR',
         'INPUT_REGIME_SCALE'],
        ['GeoLean.ComputationalGeoscience.Susilo2024Microtremor'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_OCCUPANCY_DURATIONS': node('mathematical_bridge', [],
        ['GeoLean.ComputationalGeoscience.OccupancyDurations'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_GEHRUNG_OCCUPANCY_DURATIONS': node('numerical_method',
        ['BRIDGE_OCCUPANCY_DURATIONS', 'INPUT_CONSTITUTIVE_LAW',
         'INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE',
         'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.ComputationalGeoscience.Gehrung2017OccupancyDurations'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_WEIGHTED_NEXUS_ALGEBRA': node('mathematical_bridge',
        ['INPUT_REGIME_SCALE', 'INPUT_OBSERVATION_OPERATOR',
         'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.WeightedArithmeticIndex',
         'GeoLean.Statistics.WeightedArithmeticIndexError'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_EL_GAFY2017_INDICATOR_AND_FOOTPRINT_ALGEBRA': node('numerical_method',
        ['BRIDGE_WEIGHTED_NEXUS_ALGEBRA', 'INPUT_DOMAIN_GEOMETRY',
         'INPUT_CONSTITUTIVE_LAW', 'METHOD_UNCERTAINTY_OBSERVATION'],
        ['GeoLean.Hydrology.ElGafy2017NexusIndicators',
         'GeoLean.Hydrology.ElGafy2017FootprintAccounting'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_FINITE_FOURIER_2D': node('mathematical_bridge',
        ['INPUT_REGIME_SCALE'], ['GeoLean.Numerics.FiniteFourier2D'],
        'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_AVAILABLE_STATION_COMPOSITION': node('mathematical_bridge',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_COUPLING', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Geophysics.AvailableStationComposition'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_ANNUAL_ABSOLUTE_INDEX_AGGREGATION': node('numerical_method',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE',
         'METHOD_UNCERTAINTY_OBSERVATION']),
    'METHOD_KARINEN_MURSULA_2005_FOURIER': node('numerical_method',
        ['BRIDGE_FINITE_FOURIER_2D', 'INPUT_OBSERVATION_OPERATOR',
         'INPUT_REGIME_SCALE'],
        ['GeoLean.Geophysics.KarinenMursula2005Fourier'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_KARINEN_MURSULA_2005_STATION_COMPOSITION': node('numerical_method',
        ['BRIDGE_AVAILABLE_STATION_COMPOSITION', 'INPUT_OBSERVATION_OPERATOR',
         'INPUT_COUPLING', 'INPUT_REGIME_SCALE', 'METHOD_UNCERTAINTY_OBSERVATION'],
        ['GeoLean.Geophysics.KarinenMursula2005StationComposition'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_KARINEN_MURSULA_2005_AP_LAWS': node('numerical_method',
        ['METHOD_ANNUAL_ABSOLUTE_INDEX_AGGREGATION', 'INPUT_OBSERVATION_OPERATOR',
         'INPUT_REGIME_SCALE', 'METHOD_UNCERTAINTY_OBSERVATION'],
        ['GeoLean.Geophysics.KarinenMursula2005ApLaws'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_ELMAN_RECURRENT_FORECAST': node('mathematical_bridge', [],
        ['GeoLean.Numerics.ElmanForecast'], 'SHARED_BRIDGE_PARTIAL'),
    'INPUT_NORMALIZATION_CONSTANTS': node('paper_assumption'),
    'INPUT_INITIAL_CONTEXT_AND_WARMUP': node('paper_assumption'),
    'INPUT_FORECAST_TIME_CONVENTION': node('paper_assumption'),
    'INPUT_EVALUATION_PARTITION': node('paper_assumption'),
    'METHOD_TRAINING_TARGET_NORMALIZATION': node('numerical_method', [],
        ['GeoLean.Geophysics.Pallocchia2006EDDA'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_ERROR_SIGN_CONVENTION': node('numerical_method', [],
        ['GeoLean.Geophysics.Pallocchia2006EDDA'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_VARIANCE_CONVENTION': node('numerical_method', [],
        ['GeoLean.Geophysics.Pallocchia2006EDDA'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_OPTIMIZATION_REPRODUCIBILITY': node('numerical_method',
        ['METHOD_TRAINING_TARGET_NORMALIZATION']),
    'METHOD_NETWORK_RECURRENCE': node('numerical_method',
        ['BRIDGE_ELMAN_RECURRENT_FORECAST', 'INPUT_OBSERVATION_OPERATOR',
         'INPUT_NORMALIZATION_CONSTANTS', 'INPUT_INITIAL_CONTEXT_AND_WARMUP',
         'INPUT_FORECAST_TIME_CONVENTION', 'INPUT_EVALUATION_PARTITION',
         'INPUT_REGIME_SCALE', 'METHOD_TRAINING_TARGET_NORMALIZATION',
         'METHOD_ERROR_SIGN_CONVENTION', 'METHOD_VARIANCE_CONVENTION',
         'METHOD_OPTIMIZATION_REPRODUCIBILITY'],
        ['GeoLean.Geophysics.Pallocchia2006EDDA'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_CUMULATIVE_DELAY_ROUTING': node('mathematical_bridge',
        ['INPUT_INITIAL_CONDITION', 'INPUT_BOUNDARY_CONDITION', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Dynamics.CausalDiscreteConvolution', 'GeoLean.Dynamics.CumulativeDelayRouting'],
        'SHARED_BRIDGE_PARTIAL'),
    'METHOD_FUSE_GAMMA_ROUTING': node('numerical_method',
        ['BRIDGE_CUMULATIVE_DELAY_ROUTING', 'BRIDGE_GAMMA_LAW', 'BRIDGE_TWO_LAYER_SOIL_WATER_BALANCE',
         'INPUT_CONSTITUTIVE_LAW'],
        ['GeoLean.Hydrology.FUSEGammaRouting'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_FUSE_TOPOGRAPHIC_RUNOFF': node('numerical_method',
        ['BRIDGE_GAMMA_EXPONENTIAL_MOMENT', 'METHOD_EXPONENTIAL_MIDPOINT_BINS',
         'INPUT_DOMAIN_GEOMETRY', 'INPUT_CONSTITUTIVE_LAW', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Hydrology.FUSETopographicRunoff'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_FUSE_DAILY_RUNOFF': node('numerical_method',
        ['BRIDGE_TWO_LAYER_SOIL_WATER_BALANCE', 'METHOD_FUSE_GAMMA_ROUTING', 'METHOD_FUSE_TOPOGRAPHIC_RUNOFF',
         'INPUT_CONSTITUTIVE_LAW',
         'INPUT_INITIAL_CONDITION', 'INPUT_BOUNDARY_CONDITION', 'INPUT_REGIME_SCALE',
         'INPUT_OBSERVATION_OPERATOR'],
        ['GeoLean.Hydrology.Clark2008FUSE'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_WEIGHTED_EMPIRICAL_QUANTILE': node('mathematical_bridge',
        ['INPUT_SAMPLING_DEPENDENCE', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.WeightedEmpiricalQuantile'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_UNCERTAINTY_INTERVAL_AGREEMENT': node('mathematical_bridge',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.IntervalAgreement'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_UNCERTAINTY_OBSERVATION': node('numerical_method',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE',
         'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.JointRisk'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_MULTIPLE_WAVELET_COHERENCE': node('numerical_method',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE',
         'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.MultipleWaveletCoherence'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_THRESHOLD_EVENTS': node('numerical_method',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.ThresholdRuns'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_EMPIRICAL_QUANTILE': node('mathematical_bridge',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.EmpiricalQuantile'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_FINITE_VARIABILITY': node('mathematical_bridge',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.FiniteVariability'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_WEIGHTED_CATEGORY_AREA': node('numerical_method',
        ['INPUT_DOMAIN_GEOMETRY', 'INPUT_OBSERVATION_OPERATOR'],
        ['GeoLean.Statistics.WeightedCategoryArea'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_CENTERED_LINEAR_TREND': node('numerical_method',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.CenteredLinearTrend'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_PAIRED_LEAST_SQUARES': node('numerical_method',
        ['METHOD_CENTERED_LINEAR_TREND'],
        ['GeoLean.Statistics.PairedLeastSquares'], 'SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_ABSOLUTE_ERROR_ALLOCATION': node('mathematical_bridge',
        modules=['GeoLean.Statistics.AbsoluteErrorAllocation'], status='SHARED_BRIDGE_PARTIAL'),
    'BRIDGE_NORMALIZED_DEPARTURE': node('mathematical_bridge',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.NormalizedDeparture'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_WEIGHTED_ARITHMETIC_WATER_QUALITY': node('numerical_method',
        ['BRIDGE_NORMALIZED_DEPARTURE', 'INPUT_OBSERVATION_OPERATOR',
         'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.WeightedArithmeticIndex',
         'GeoLean.Statistics.WeightedArithmeticIndexError',
         'GeoLean.Statistics.WeightedArithmeticIndexWeightError',
         'GeoLean.Statistics.WeightedArithmeticIndexCombinedError'], 'SHARED_BRIDGE_PARTIAL'),
    'ROUTE_WEIGHTED_ARITHMETIC_WATER_QUALITY': node('paper_route',
        ['METHOD_WEIGHTED_ARITHMETIC_WATER_QUALITY'],
        ['GeoLean.Hydrology.Patel2023WaterQuality']),
    'ROUTE_DETRITAL_WASSERSTEIN': node('paper_route',
        ['BRIDGE_WEIGHTED_EMPIRICAL_QUANTILE', 'INPUT_OBSERVATION_OPERATOR',
         'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.DetritalWasserstein']),
    'BRIDGE_EVENT_PREFIX_CUMULATIVE': node('mathematical_bridge',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Statistics.PrefixCumulative'], 'SHARED_BRIDGE_PARTIAL'),
    'ROUTE_OBSERVED_THRESHOLD_EVENTS': node('paper_route',
        ['METHOD_THRESHOLD_EVENTS', 'INPUT_DOMAIN_GEOMETRY']),
    'ROUTE_HEATWAVE_SOFTWARE': node('paper_route',
        ['METHOD_THRESHOLD_EVENTS', 'BRIDGE_EMPIRICAL_QUANTILE', 'BRIDGE_FINITE_VARIABILITY',
         'BRIDGE_NORMALIZED_DEPARTURE', 'BRIDGE_EVENT_PREFIX_CUMULATIVE',
         'INPUT_SAMPLING_DEPENDENCE'], ['GeoLean.Climate.HeatwaveR2018Release']),
    'ROUTE_ICE': node('paper_route',
        ['BALANCE_CLASSICAL_MASS', 'BALANCE_LINEAR_MOMENTUM',
         'INPUT_CONSTITUTIVE_LAW', 'INPUT_DOMAIN_GEOMETRY']),
    'ROUTE_SEISMIC': node('paper_route',
        ['BALANCE_LINEAR_MOMENTUM', 'INPUT_CONSTITUTIVE_LAW',
         'INPUT_DOMAIN_GEOMETRY']),
    'ROUTE_EM': node('paper_route',
        ['ROOT_MAXWELL', 'INPUT_COMPOSITION', 'INPUT_DOMAIN_GEOMETRY']),
    'ROUTE_OCEAN': node('paper_route',
        ['BALANCE_CLASSICAL_MASS', 'BALANCE_ENERGY_ENTROPY',
         'INPUT_DOMAIN_GEOMETRY']),
    'ROUTE_ATMOSPHERE': node('paper_route',
        ['BALANCE_CLASSICAL_MASS', 'BALANCE_ENERGY_ENTROPY',
         'INPUT_COMPOSITION']),
    'ROUTE_HYDROLOGY': node('paper_route',
        ['BALANCE_CLASSICAL_MASS', 'INPUT_DOMAIN_GEOMETRY',
         'INPUT_BOUNDARY_CONDITION']),
    'ROUTE_SEDIMENT': node('paper_route',
        ['BALANCE_CLASSICAL_MASS', 'BALANCE_LINEAR_MOMENTUM',
         'INPUT_CONSTITUTIVE_LAW', 'INPUT_REGIME_SCALE']),
    'ROUTE_GEOCHEMISTRY': node('paper_route',
        ['BALANCE_CHEMICAL_SPECIES', 'BALANCE_ENERGY_ENTROPY',
         'INPUT_COMPOSITION']),
    'ROUTE_SOIL': node('paper_route',
        ['BALANCE_CLASSICAL_MASS', 'INPUT_COMPOSITION',
         'INPUT_DOMAIN_GEOMETRY']),
    'ROUTE_ECOLOGY': node('paper_route',
        ['INPUT_BIOLOGICAL_MECHANISM']),
    'ROUTE_CLIMATE': node('paper_route',
        ['BALANCE_ENERGY_ENTROPY', 'INPUT_COUPLING',
         'INPUT_REGIME_SCALE']),
    'ROUTE_GEOLOGY': node('paper_route',
        ['INPUT_DOMAIN_GEOMETRY', 'INPUT_COMPOSITION']),
    'ROUTE_GILGEL_ABAY_MORPHOMETRY': node('paper_route',
        ['METHOD_GILGEL_ABAY_MORPHOMETRY'],
        ['GeoLean.Hydrology.GilgelAbayMorphometry']),
    'ROUTE_YARRABUBBA_DISCORDANCE': node('paper_route',
        ['METHOD_YARRABUBBA_DISCORDANCE'],
        ['GeoLean.Geochronology.YarrabubbaDiscordance']),
    'ROUTE_SUSILO2024_MICROTREMOR': node('paper_route',
        ['METHOD_SUSILO2024_MICROTREMOR'],
        ['GeoLean.ComputationalGeoscience.Susilo2024Microtremor']),
    'ROUTE_GEHRUNG_OCCUPANCY_DURATIONS': node('paper_route',
        ['METHOD_GEHRUNG_OCCUPANCY_DURATIONS'],
        ['GeoLean.ComputationalGeoscience.Gehrung2017OccupancyDurations']),
    'ROUTE_WFE_INDICATOR_ALGEBRA_AND_FOOTPRINT_AGGREGATION': node('paper_route',
        ['METHOD_EL_GAFY2017_INDICATOR_AND_FOOTPRINT_ALGEBRA'],
        ['GeoLean.Hydrology.ElGafy2017NexusIndicators',
         'GeoLean.Hydrology.ElGafy2017FootprintAccounting']),
    'ROUTE_PLANETARY': node('paper_route',
        ['INPUT_DOMAIN_GEOMETRY', 'INPUT_COMPOSITION']),
    'ROUTE_OUTGASSING_RECOIL_INFERENCE': node('paper_route',
        ['BALANCE_OPEN_SYSTEM_RECOIL', 'BRIDGE_POSITIVE_CUBIC_RESPONSE',
         'INPUT_DOMAIN_GEOMETRY', 'INPUT_COMPOSITION', 'INPUT_CONSTITUTIVE_LAW',
         'INPUT_COUPLING', 'INPUT_REGIME_SCALE', 'INPUT_OBSERVATION_OPERATOR',
         'METHOD_UNCERTAINTY_OBSERVATION']),
    'ROUTE_POLLUTION': node('paper_route',
        ['BALANCE_CHEMICAL_SPECIES', 'INPUT_COMPOSITION',
         'INPUT_COUPLING']),
    'ROUTE_PALEONTOLOGY': node('paper_route',
        ['INPUT_DOMAIN_GEOMETRY', 'INPUT_OBSERVATION_OPERATOR']),
    'ROUTE_ASTROPARTICLE': node('paper_route',
        ['ROOT_QUANTUM', 'ROOT_RELATIVITY', 'ROOT_STANDARD_MODEL',
         'INPUT_DOMAIN_GEOMETRY', 'INPUT_OBSERVATION_OPERATOR']),
    'ROUTE_QQE_WATER_SCARCITY': node('paper_route',
        ['METHOD_QQE_WATER_SCARCITY_CHECKS'],
        ['GeoLean.Hydrology.Liu2016WaterScarcity']),
    'ROUTE_MODEL_EVALUATION': node('paper_route',
        ['METHOD_PAIRED_FORECAST_EFFICIENCY']),
    'ROUTE_AFFINE_NOISE_EFFICIENCY': node('paper_route',
        ['METHOD_PAIRED_FORECAST_EFFICIENCY', 'BRIDGE_AFFINE_ERROR_MOMENTS',
         'BRIDGE_GAUSSIAN_CONDITIONAL_REGRESSION'],
        ['GeoLean.Hydrology.DucSawada2023Efficiency', 'GeoLean.Hydrology.DucSawadaGaussianTheory']),
    'ROUTE_RUNOFF_EFFICIENCY_DECOMPOSITION': node('paper_route',
        ['METHOD_PAIRED_SCORE_OPTIMIZATION', 'BRIDGE_GAUSSIAN_CONDITIONAL_REGRESSION'],
        ['GeoLean.Hydrology.Gupta2009Efficiency', 'GeoLean.Hydrology.Gupta2009GaussianRegression']),
    'ROUTE_BINARY_FORECAST_SKILL': node('paper_route',
        ['METHOD_BINARY_FORECAST_VERIFICATION', 'BRIDGE_ODDS_RATIO_ROC',
         'BRIDGE_BINARY_FORECAST_UNCERTAINTY'],
        ['GeoLean.Statistics.Stephenson2000ForecastSkill']),
    'ROUTE_CRPS_ENSEMBLE_ESTIMATION': node('paper_route',
        ['METHOD_CONTINUOUS_RANKED_PROBABILITY_SCORE', 'BRIDGE_ORDERED_ENSEMBLE_MOMENTS',
         'METHOD_PROBABILISTIC_ENSEMBLE_REPLAY', 'BRIDGE_PROBABILITY_WEIGHTED_CRPS',
         'METHOD_MIDPOINT_QUANTILE_CRPS', 'METHOD_LINEAR_CDF_INTERPOLATION',
         'METHOD_GAUSSIAN_CRPS_REFERENCE', 'BRIDGE_QUANTILE_KNOT_SELECTION',
         'METHOD_COMPACT_CDF_SCORE_ERROR', 'METHOD_GAUSSIAN_MIXTURE_CRPS_REFERENCE',
         'METHOD_LOGNORMAL_CRPS_REFERENCE', 'METHOD_TRUNCATED_NORMAL_CRPS_REFERENCE',
         'METHOD_SQUARED_TRUNCATED_NORMAL_CRPS_REFERENCE', 'METHOD_GENERALIZED_PARETO_CRPS_REFERENCE',
         'METHOD_BETA_CRPS_REFERENCE', 'METHOD_GAMMA_CRPS_REFERENCE', 'METHOD_GEV_CRPS_REFERENCE',
         'METHOD_QUANTILE_REGRESSION_FOREST_TRAINING', 'METHOD_CRPS_SECOND_MOMENT_TAIL'],
        ['GeoLean.Statistics.ZamoNaveau2018CRPS',
         'GeoLean.Statistics.ZamoNaveauCRPSQuantileTheory',
         'GeoLean.Statistics.ZamoNaveauCRPSNormalReference',
         'GeoLean.Statistics.ZamoNaveauCRPSRegularTail',
         'GeoLean.Statistics.ZamoNaveauTiedQuantileProtocol',
         'GeoLean.Statistics.ZamoNaveauGaussianMixtureReference',
         'GeoLean.Statistics.ZamoNaveauLognormalReference',
         'GeoLean.Statistics.ZamoNaveauTruncatedNormalReference',
         'GeoLean.Statistics.ZamoNaveauSquaredTruncatedNormalReference',
         'GeoLean.Statistics.ZamoNaveauGeneralizedParetoReference',
         'GeoLean.Statistics.ZamoNaveauBetaReference',
         'GeoLean.Statistics.ZamoNaveauGammaReference',
         'GeoLean.Statistics.ZamoNaveauGeneralizedExtremeValueReference']),
    'ROUTE_ENSEMBLE_FORECAST_POSTPROCESSING': node('paper_route',
        ['METHOD_QUANTILE_REGRESSION_FOREST_TRAINING', 'METHOD_ENSEMBLE_MODEL_OUTPUT_STATISTICS',
         'METHOD_RANK_HISTOGRAM_DIAGNOSTICS', 'METHOD_PROBABILISTIC_ENSEMBLE_REPLAY',
         'BRIDGE_FINITE_DISTANCE_ENSEMBLE', 'METHOD_LOGNORMAL_CRPS_REFERENCE',
         'METHOD_TRUNCATED_NORMAL_CRPS_REFERENCE', 'METHOD_GAMMA_CRPS_REFERENCE',
         'METHOD_BETA_CRPS_REFERENCE', 'METHOD_LOGISTIC_CRPS_REFERENCES',
         'METHOD_GENERALIZED_PARETO_CRPS_REFERENCE', 'METHOD_GEV_CRPS_REFERENCE',
         'METHOD_CIRCULAR_CRPS_REFERENCE', 'BRIDGE_ORDERED_ENSEMBLE_MOMENTS',
         'METHOD_CONTINUOUS_RANKED_PROBABILITY_SCORE'],
        ['GeoLean.Statistics.Taillardat2016Forest', 'GeoLean.Statistics.Taillardat2016BetaCRPS',
         'GeoLean.Statistics.Taillardat2016GammaCRPS', 'GeoLean.Statistics.Taillardat2016FairCRPS',
         'GeoLean.Statistics.Taillardat2016RankDiagnostics',
         'GeoLean.Statistics.Taillardat2016LogisticCRPS']),
    'ROUTE_PRECIPITATION_QUANTILE_DELTA_MAPPING': node('paper_route',
        ['METHOD_CANNON_CMIP5_EXTREMES_REPLAY'],
        ['GeoLean.Statistics.Cannon2015QuantileDeltaMapping',
         'GeoLean.Statistics.Cannon2015GEVReturnLevels']),
    'ROUTE_MULTIVARIATE_CLIMATE_QUANTILE_MAPPING': node('paper_route',
        ['METHOD_MBCN_CLIMATE_VALIDATION_REPLAY'],
        ['GeoLean.Statistics.Cannon2018MBCn']),
    'ROUTE_DAILY_TEMPERATURE_RANGE_BIAS_CORRECTION': node('paper_route',
        ['METHOD_CMIP3_TEMPERATURE_VALIDATION_REPLAY'],
        ['GeoLean.Statistics.Thrasher2012DailyTemperature']),
    'ROUTE_CSGD_PRECIPITATION_POSTPROCESSING': node('paper_route',
        ['METHOD_PRECIPITATION_CSGD_PREPROCESSED_SCORE', 'METHOD_PRECIPITATION_CSGD_FIGURE_CONFIGURATION',
         'METHOD_PROBABILISTIC_ENSEMBLE_REPLAY'],
        ['GeoLean.Statistics.ScheuererHamill2015CensoredGamma',
         'GeoLean.Statistics.ScheuererHamill2015CensoredGammaCRPS',
         'GeoLean.Statistics.ScheuererHamill2015Neighborhood',
         'GeoLean.Statistics.ScheuererHamill2015Regression',
         'GeoLean.Statistics.ScheuererHamill2015Preprocessing',
         'GeoLean.Statistics.ScheuererHamill2015PreprocessedScore',
         'GeoLean.Statistics.ScheuererHamill2015FigureConfiguration']),
    'ROUTE_VARIOGRAM_FORECAST_VERIFICATION': node('paper_route',
        ['METHOD_VARIOGRAM_SCORE', 'METHOD_PROBABILISTIC_ENSEMBLE_REPLAY',
         'BRIDGE_FINITE_ENSEMBLE_RISK', 'METHOD_ENSEMBLE_RANK_COUPLING',
         'BRIDGE_COMPOUND_POISSON_MOMENTS', 'BRIDGE_QUADRATIC_PULSE_OVERLAP',
         'METHOD_DAWID_SEBASTIANI_SCORE', 'METHOD_ENERGY_SCORE',
         'BRIDGE_ENSEMBLE_COVARIANCE_RANK', 'BRIDGE_GAUSSIAN_DIFFERENCE_MOMENTS',
         'BRIDGE_AUTOREGRESSIVE_MOMENTS', 'BRIDGE_LAG_CORRELATION_KERNELS',
         'BRIDGE_GAUSSIAN_MATRIX_LAW', 'BRIDGE_GAUSSIAN_SHIFTED_DIFFERENCE_MOMENTS',
         'BRIDGE_VARIOGRAM_PAIR_WEIGHTS', 'METHOD_GAUSSIAN_SHIFTED_MOMENT_TRUNCATION',
         'METHOD_VARIOGRAM_MOMENT_ERROR'],
        ['GeoLean.Statistics.ScheuererHamill2015Variogram',
         'GeoLean.Statistics.ScheuererHamillEnsemble',
         'GeoLean.Statistics.ScheuererHamillShotNoise',
         'GeoLean.Statistics.ScheuererHamillComparisonScores',
         'GeoLean.Statistics.ScheuererHamillEnergyPropriety',
         'GeoLean.Statistics.ScheuererHamillGaussianVariogram',
         'GeoLean.Statistics.ScheuererHamillBiasedVariogram',
         'GeoLean.Statistics.ScheuererHamillVariogramTruncation']),
    'ROUTE_MULTIVARIATE_PROPER_SCORING': node('paper_route',
        ['METHOD_PROPER_SCORE_COMPOSITION', 'METHOD_VARIOGRAM_SCORE',
         'BRIDGE_KERNEL_FEATURE_SCORE', 'METHOD_PROBABILISTIC_ENSEMBLE_REPLAY',
         'METHOD_ENSEMBLE_RANK_COUPLING', 'METHOD_DAWID_SEBASTIANI_SCORE', 'METHOD_ENERGY_SCORE'],
        ['GeoLean.Statistics.Pic2025ScoringRules', 'GeoLean.Statistics.Pic2025PatchGaussian',
         'GeoLean.Statistics.Pic2025ComparisonScores',
         'GeoLean.Statistics.Pic2025EnergyPropriety']),
    'ROUTE_HISTORICAL_RUNOFF_SCORE_COMPARISON': node('paper_route',
        ['BRIDGE_SEASONAL_MEAN_BENCHMARK', 'BRIDGE_AFFINE_CALIBRATION_SKILL',
         'BRIDGE_PAIRED_AFFINE_EFFICIENCY', 'METHOD_ABSOLUTE_POWER_HYDROGRAPH_SCORE'],
        ['GeoLean.Hydrology.Melsen2025Efficiency']),
    'ROUTE_HYDROGRAPH_SCORE_SENSITIVITY': node('paper_route',
        ['METHOD_ABSOLUTE_POWER_HYDROGRAPH_SCORE', 'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Hydrology.Krause2005Efficiency']),
    'ROUTE_FUSE_SOIL_MODEL': node('paper_route',
        ['METHOD_FUSE_DAILY_RUNOFF', 'METHOD_PAIRED_SCORE_OPTIMIZATION']),
    'ROUTE_FUSE_DAILY_PEAK_BENCHMARK': node('paper_route',
        ['METHOD_FUSE_DAILY_RUNOFF', 'METHOD_PAIRED_SCORE_OPTIMIZATION',
         'BRIDGE_WEIGHTED_EMPIRICAL_QUANTILE', 'BRIDGE_UNCERTAINTY_INTERVAL_AGREEMENT'],
        ['GeoLean.Hydrology.Lane2019Benchmark']),
    'ROUTE_PAIRED_ERROR_ATTRIBUTION': node('paper_route',
        ['METHOD_PAIRED_LEAST_SQUARES', 'BRIDGE_ABSOLUTE_ERROR_ALLOCATION']),
    'ROUTE_PAIRED_ERROR_MAGNITUDE_COMPARISON': node('paper_route',
        ['BRIDGE_FINITE_ERROR_MAGNITUDE_MOMENTS', 'METHOD_CITED_PRECIPITATION_PAIRED_COMPARISONS'],
        ['GeoLean.Hydrology.WillmottMatsuura2005Errors']),
    'ROUTE_PAIRED_ERROR_NORM_AND_GAUSSIAN_SAMPLING': node('paper_route',
        ['BRIDGE_FINITE_ERROR_MAGNITUDE_MOMENTS', 'BRIDGE_GAUSSIAN_ABSOLUTE_MOMENTS',
         'BRIDGE_IID_FEATURE_MEAN', 'METHOD_GAUSSIAN_RMSE_TABLE_REPLAY'],
        ['GeoLean.Hydrology.ChaiDraxler2014Errors']),
    'ROUTE_ERROR_LIKELIHOOD_RANKING': node('paper_route',
        ['BRIDGE_CONDITIONAL_ERROR_LIKELIHOOD', 'BRIDGE_FLAT_PRIOR_RANKING',
         'BRIDGE_POSITIVE_LOG_RESIDUAL', 'BRIDGE_INDEPENDENT_RESIDUAL_LAWS', 'BRIDGE_GAUSSIAN_MEDIAN_DEVIATION',
         'BRIDGE_EMPIRICAL_QUANTILE'],
        ['GeoLean.Hydrology.Hodson2022ErrorLikelihood', 'GeoLean.Hydrology.Hodson2022ResidualScale']),
    'ROUTE_TRANSFORMED_DISCHARGE_EFFICIENCY': node('paper_route',
        ['BRIDGE_POSITIVE_LOG_RESIDUAL', 'BRIDGE_PAIRED_AFFINE_EFFICIENCY',
         'BRIDGE_REFERENCED_BOX_COX'], ['GeoLean.Hydrology.Santos2018TransformedEfficiency']),
    'ROUTE_INVERSE_METHOD': node('paper_route',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE']),
}

# This is an open-proof register, not evidence that the listed modules prove
# their entire node. Every shared type retains its next missing dependency.
OPEN_OBLIGATIONS = {
    'ROOT_QUANTUM': 'Formalize the applicable many-body or field model and its scale limit; current two-state norm lemma is scoped.',
    'ROOT_MAXWELL': 'Bind the differential Ampere-Maxwell and Gauss premises to actual fields with justified temporal/spatial derivative interchange; extend the charge theorem to weak fields and material interfaces.',
    'ROOT_THERMODYNAMICS': 'Bind the material state and applicable energy, heat and entropy laws. The Fourier conduction subcase assumes a rigid medium, positive absolute temperature and local equilibrium. Supply work, phase and composition terms where present.',
    'ROOT_RELATIVITY': 'Formalize the field equations and controlled weak-field limit where a paper invokes gravity.',
    'ROOT_STANDARD_MODEL': 'No Standard Model field theory or controlled coarse-graining proof is formalized.',
    'ROOT_LOCAL_MASS_CONSERVATION': 'Bind the paper material species, transport frame and local continuity equation to a source anchor.',
    'ROOT_LOCAL_LINEAR_MOMENTUM_CONSERVATION': 'The finite-particle result follows from Newton’s second and third laws in an inertial frame. A continuum application still needs its force density, stress tensor, frame and local momentum equation.',
    'ROOT_LOCAL_ANGULAR_MOMENTUM_CONSERVATION': 'Bind the source angular momentum law and identify any intrinsic spin, body couples or couple tractions before using Cauchy stress symmetry.',
    'ROOT_LOCAL_ENERGY_CONSERVATION': 'Bind the energy definition, heat/work fluxes, source terms and reference frame.',
    'ROOT_LOCAL_ELEMENTAL_CONSERVATION': 'Bind the conserved elements, stoichiometry, species fluxes and reaction sources.',
    'LIMIT_CLASSICAL_CONTINUUM': 'Prove a controlled coarse-grained limit for the selected species, frame and scale; no universal limit is available.',
    'BRIDGE_LOCAL_CONSERVATION_TO_1D_CELL': 'Extend the fixed-interval result to moving boundaries and justify time differentiation under the integral.',
    'BRIDGE_LOCAL_CONSERVATION_TO_BOX': 'Extend the rectangular smooth-field divergence result to curved/moving domains and material interfaces.',
    'BRIDGE_MOVING_UPPER_LIMIT': 'Bind paper regularity witnesses; extend the proved dominated one- and two-moving-boundary results to curved domains, interfaces and weak fields.',
    'BRIDGE_TIME_DERIVATIVE_TO_INVENTORY': 'Extend the fixed-box dominated derivative result to moving domains, weak solutions and paper-specific regularity.',
    'BRIDGE_EXACT_BALANCE_TO_NUMERICAL_RESIDUAL': 'Derive paper-specific storage, flux and source error budgets from the adopted discretization and solver.',
    'BRIDGE_TIME_FIELD_TO_NUMERICAL_RESIDUAL': 'Bind a source-specific field law and prove numerical rate, flux and source error bounds for the actual solver.',
    'BRIDGE_FINITE_TIME_INVENTORY': 'Bind finite-time integrability and derivative witnesses for source-specific moving domains, weak solutions and interfaces.',
    'BRIDGE_FINITE_TIME_TO_NUMERICAL_RESIDUAL': 'General one-panel and composite trapezoidal second-derivative bounds and uniform-refinement limits, plus general one-panel and composite Simpson fourth-derivative identities, bounds and uniform-refinement limits, are proved under explicit derivative, integrability, mesh and envelope hypotheses. Bind those hypotheses and derive the three finite-time storage, integrated-flux and integrated-source tolerances for the actual time integrator, quadrature and solver; source-specific rounding, stability and solver correspondence remain open.',
    'BRIDGE_COLUMN_DEPTH_AVERAGE': 'Bind the wet column, profile and quadrature to the source. Derive error estimates for the actual discrete depth-average operator.',
    'BALANCE_CLASSICAL_MASS': 'Bind a typed density, flux, source and geometry; distinguish steady, transient, weak and moving-domain regimes.',
    'BALANCE_TIME_DEPENDENT_MASS_INVENTORY': 'Bind source-specific density, velocity, mass source and dominated regularity; extend to moving domains and interfaces.',
    'BALANCE_LINEAR_MOMENTUM': 'Connect the stress-divergence and body-force field law to multidimensional traction fluxes.',
    'BALANCE_OPEN_SYSTEM_RECOIL': 'Bind the mass inventory, outflow partition, applied forces and inertial frame. Derive the moving-surface flux model where the source resolves surface fields.',
    'BRIDGE_POSITIVE_CUBIC_RESPONSE': 'Bind the source size geometry, positive response coefficient, one-sided observations and their numerical tolerances.',
    'BRIDGE_STEADY_CHANNEL_STRESS': 'Bind end forces, sustained uniformity and measured cross-section. Obtain bed and wall tractions separately where the source uses bed stress rather than wetted-perimeter stress.',
    'METHOD_ORIGIN_LINEAR_FIT': 'Bind the original samples, fixed predictor, fit window and the choice to constrain the intercept. Derive a predictor error model when predictor values are measured.',
    'BALANCE_ANGULAR_MOMENTUM': 'Bind the local linear and angular momentum laws for the chosen stress and frame. The smooth Cartesian Cauchy result assumes ordinary contact traction and no independent spin or couples. Supply torque and traction jump conditions where interfaces occur.',
    'BALANCE_ENERGY_ENTROPY': 'Bind energy storage, work, heat sources and boundary fluxes to the source. For one-dimensional Fourier conduction, justify local equilibrium, positive temperature, nonnegative conductivity and the regularity needed for the interval inequality. Supply other production or interface laws when present.',
    'BALANCE_CHARGE': 'Bind the proved 3-D box charge balance to source-specific current, charge, boundary/interface laws and any material or numerical approximation.',
    'BALANCE_CHEMICAL_SPECIES': 'Bind species, stoichiometry and transport fluxes to the source. For smooth one-dimensional Fick diffusion identify the diffusivity and its spatial derivative. Supply reaction sources, interface fluxes and elemental invariants where applicable.',
    'APPROX_NEWTONIAN_GRAVITY': 'The radial pressure bound starts from the inverse-square force law. Derive the weak-field, low-speed limit and bound omitted relativistic terms when the source requires it.',
    'APPROX_RADIATIVE_TRANSFER': 'Derive absorption, emission and scattering transfer under stated electromagnetic/material regimes.',
    'APPROX_SHALLOW_ICE_SHELF': 'Prove depth integration, stress scaling, Glen/Weertman closure, moving boundary and grounding-line conditions.',
    'APPROX_ELASTIC_WAVES': 'For the homogeneous isotropic displacement equation bind the Hooke law, displacement derivatives, commuting mixed partials and linear momentum. Supply heterogeneous coefficients, interfaces, anisotropy or attenuation when required by the source.',
    'APPROX_QUASISTATIC_EM': 'Justify the displacement-current bound from the operating frequency and material response, and bind permeability and boundary data. For the discrete residual bind the mass and curl operators. A field-error claim also requires stability.',
    'APPROX_FLUID_HYDROSTATIC': 'The shared column defect is controlled by the vertical force residual at fixed density and surface pressure. Bind the source regime, derive its residual budget and bound the horizontal pressure-gradient error.',
    'APPROX_POROUS_FLOW': 'For the steady saturated series model bind layer lengths, conductivities and boundary heads, and justify steady source-free volume balance, constant cross section and hydraulic contact. Bind effective porosities for transit times. Supply other closures or interface laws when used by the source.',
    'APPROX_REACTIVE_TRANSPORT': 'Bind reaction kinetics/equilibrium and prove positivity and mass preservation for coupled transport.',
    'APPROX_SEDIMENT_TRANSPORT': 'Bind entrainment/deposition thresholds, grain mixture law and moving-bed regime.',
    'APPROX_ECOLOGICAL_PROCESS': 'No source-specific biological mechanism, state variables or closure has a reusable proof interface.',
    'APPROX_GEOCHRONOLOGY': 'Bind the decay rate, closed-system retention, isotope observations and initial daughter information. The exact isochron uses coeval samples and stationary survival; microscopic decay rates and measurement errors are open.',
    'METHOD_FINITE_VOLUME': 'Prove paper flux consistency, stability, convergence, mesh geometry and each numerical error budget.',
    'METHOD_FINITE_ELEMENT': 'Bind weak form, element spaces, quadrature, solver and a posteriori reliability to the paper PDE.',
    'METHOD_TIME_EVOLUTION': 'Bind time integrator and step regime; prove stability and accumulated temporal error. Vector implicit-Euler finite-step accumulation is proved for supplied iterates under source regularity, actual residual bounds and per-step small-step conditions, including nonuniform meshes; fixed-point existence, Newton convergence, adaptive step selection, a continuous-time or mesh limit and paper-specific solver correspondence remain open.',
    'METHOD_INTEGER_SUBCYCLING': 'The strict integer step selector is proved. Bind the actual code and stability ceiling, and prove temporal errors and rounding behavior.',
    'METHOD_ALE_AFFINE_COLUMN': 'Bind the surface projection and exact Jacobian to the moving DG geometry, tracer fluxes, quadrature and temporal update, and bound projection, conservation and solver errors.',
    'BRIDGE_AFFINE_ERROR_MOMENTS': 'Bind the source error model, centered uncorrelated residual, square integrability and nondegenerate gain. Prove a conditional distribution when a source invokes it.',
    'BRIDGE_CONDITIONAL_ERROR_LIKELIHOOD': 'Bind observations to predictions at the same indices and establish their conditional density product and positive scale for each application. A varying scale requires the full density factors and brings a separate optimization problem.',
    'BRIDGE_INDEPENDENT_RESIDUAL_LAWS': 'Independent Gaussian marginals give a Gaussian difference. Independent exponential marginals give a centered Laplace law at equal positive rates and an explicit asymmetric law at unequal rates. Bind within-pair independence separately from across-sample conditional factorization.',
    'BRIDGE_GAUSSIAN_MEDIAN_DEVIATION': 'The normal population median absolute deviation about its own center equals the standard deviation times the standard normal 75th percentile. Bind positive variance and center, and select a source-compatible finite median convention when evaluating observations.',
    'BRIDGE_FLAT_PRIOR_RANKING': 'Bind Bayes evidence and verify a constant positive prior on the comparison domain. A prior density also needs a source-justified normalization or posterior propriety argument.',
    'BRIDGE_POSITIVE_LOG_RESIDUAL': 'Bind strictly positive paired observations and predictions in common units. Any zeros, detection limits, or offsets need their own source-specific treatment.',
    'BRIDGE_PAIRED_AFFINE_EFFICIENCY': 'Bind paired records, the common gain and shift, and the source standard-deviation and mean denominator guards. The common-scale score identities do not supply a result for changing pairs or observation error.',
    'BRIDGE_REFERENCED_BOX_COX': 'Bind a nonzero exponent, nonnegative inputs and the source reference in the same units. The zero-exponent logarithm limit is a separate proof.',
    'METHOD_GR4J_CATCHMENT_REPLAY': 'Santos et al. (2018), pp. 4585 and 4589, use 240 catchments and the authors’ restricted SAFRAN inputs. The original aligned inputs, initial states, calibrated parameter sets and exact model run are not bound. An open-data substitution would be an independent experiment.',
    'METHOD_PAIRED_FORECAST_EFFICIENCY': 'Bind paired time windows, units, normalization and denominator guards. The shared perturbation bound holds with fixed observations; bind numerical and observation errors for an application.',
    'METHOD_FINITE_PAIRED_RMSE': 'Paired mean squared errors of sums and differences retain the signed finite cross term. Bind a common validation record and weights. The RMSE sum bound needs no independence assumption.',
    'BRIDGE_FINITE_ERROR_MAGNITUDE_MOMENTS': 'Bind a nonempty paired record with common units and the source weight convention. The sharp count-based bounds require equal weights; the weighted upper bound uses a positive lower bound on weights. A probabilistic sample-size claim requires a specified sampling law.',
    'METHOD_CITED_PRECIPITATION_PAIRED_COMPARISONS': 'Obtain Fekete et al. (2004) Table 2 and bind the exact ten product comparisons, input grids, common mask, weights and rounding. Willmott and Matsuura (2005) Fig. 1 supplies approximate plotted values.',
    'METHOD_PAIRED_SCORE_OPTIMIZATION': 'The fixed-correlation score bounds, component attribution and slopes are proved. Establish feasibility of the optimizing ratios inside any claimed constrained parameter family. Gupta et al. (2009) Fig. 1 explicitly qualifies this reachability.',
    'METHOD_BINARY_FORECAST_VERIFICATION': 'Check the event/forecast labeling, count mask and denominator conditions. Keep the fixed-margin exact null and any rounded comparison separate. Bind the observation record before using the verification table to infer physical prediction skill.',
    'BRIDGE_ODDS_RATIO_ROC': 'Under positive margins, verify that the claimed operation is row/column scaling or the separate uniform-hedging transformation. Stephenson (2000), pp. 230–231 has a counterexample to uniqueness from ORSS, Peirce and bias. The verified inverse identifies the rates up to complementation away from zero Peirce skill.',
    'BRIDGE_BINARY_FORECAST_UNCERTAINTY': 'The Wilson formula and first-order variance algebra are proved. For population inference, bind the sampling independence, positive cell frequencies and actual event dependence. Rare or sparse tables need separate coverage or exact tests.',
    'METHOD_PROPER_SCORE_COMPOSITION': 'The finite-expectation preservation and equality conditions are proved. Bind the forecast family, transforms, integrability, weights and the identifiable pushforward. Extended-valued expectations or data-dependent weights require separate justification.',
    'BRIDGE_SQUARED_FEATURE_SCORE': 'The exact expected risk and finite-ensemble mean are proved. Bind the probability law and second moments of every selected feature. An empirical ensemble score still has sampling error relative to the population forecast.',
    'METHOD_VARIOGRAM_SCORE': 'The population risk, moments and the empirical ensemble formula are proved. Bind mutually comparable units, admissible moments, site pairing, fixed weights and ensemble regime. Identical shifts cancel in every pair.',
    'BRIDGE_FINITE_ENSEMBLE_RISK': 'The variance of a finite mean is a sum of all ordered-pair covariances. The exact independent-sampling excess risk requires a positive ensemble size, a fixed law, square-integrable features and independent members. Use the covariance form when the members are coupled.',
    'BRIDGE_IID_FEATURE_MEAN': 'The finite product law gives exact first and second moments of the feature mean and a Chebyshev bound. Bind the feature, law, sample count and independence; the theorem gives no guarantee of the same finite-sample accuracy for an unspecified or dependent ensemble.',
    'METHOD_GAUSSIAN_RMSE_TABLE_REPLAY': 'Obtain the Chai and Draxler (2014) Table 1 generator, seeds and raw residual pairs. The size-four row in both publication versions cannot satisfy the bounds even after decimal rounding and any re-pairing; a source correction or reconciliation is needed.',
    'METHOD_ENSEMBLE_RANK_COUPLING': 'Permutation of marginal quantiles preserves the marginal ensemble. Preservation of strict ranks needs a strict quantile map at the selected levels and an exact template permutation. Bind input ranks, ties and fitted quantiles to the executable.',
    'BRIDGE_COMPOUND_POISSON_MOMENTS': 'The first two Poisson factorial moments and IID conditional-sum identities are proved. Bind the Poisson rate, conditional mark law, conditional independence, coordinates and finite joint second moments.',
    'BRIDGE_GAUSSIAN_ABSOLUTE_MOMENTS': 'The Gamma formula and the variance of a positive powered absolute centered real Gaussian are proved, including the zero-variance point mass. Bind order, variance and centering. A nonzero mean requires a separate absolute moment formula.',
    'BRIDGE_GAUSSIAN_DIFFERENCE_MOMENTS': 'A jointly Gaussian pair has a Gaussian difference with the covariance-adjusted variance. Bind the joint field, coordinate units and covariance. The centered absolute power formula requires matching coordinate means.',
    'BRIDGE_GAUSSIAN_SHIFTED_ABSOLUTE_MOMENTS': 'A convergent nonnegative Gamma-moment series gives positive absolute powers and their variance under a shifted real Gaussian. Bind the mean, variance and order. The separate truncation node treats finite sums and records the rounding obligation.',
    'BRIDGE_GAUSSIAN_SHIFTED_DIFFERENCE_MOMENTS': 'The Gaussian contrast law gives both powered moments for arbitrary coordinate means and the exact Gaussian population variogram loss. Bind the joint law, mean differences, covariance and compatible units.',
    'METHOD_GEOMETRIC_SERIES_REMAINDER': 'The first omitted term bounds the tail of a nonnegative summable series under a verified eventual ratio less than one. Bind the coefficient bound and cutoff.',
    'METHOD_GAUSSIAN_SHIFTED_MOMENT_TRUNCATION': 'The Gamma and factorial recurrences give the positive-term ratio and exact-real truncation intervals. The uniform bound applies to order at most four, variance at most two and shift exponent at most one half. Bind the implementation of the special functions, finite recurrence and summation for rounding bounds.',
    'METHOD_VARIOGRAM_MOMENT_ERROR': 'Bounds on the first and second powered moments propagate through the population score and the expected finite-ensemble variance contribution. Bind moment enclosures, weights and ensemble size.',
    'BRIDGE_VARIOGRAM_PAIR_WEIGHTS': 'A positive-order score with symmetric weights counts each distinct pair twice in the ordered sum. Bind the source weights and their scale. A printed score magnitude cannot distinguish one count per pair from half-weights on ordered pairs.',
    'BRIDGE_AUTOREGRESSIVE_MOMENTS': 'The AR(1) recurrence preserves the prescribed variance when the initial variance and innovation variance satisfy the ledger. Bind the initial law, coefficient, step, innovation variance and orthogonality with the initial state and preceding innovations.',
    'BRIDGE_AUTOREGRESSIVE_COVARIANCE': 'The finite integer lag matrix has the triangular innovation Gram factorization and is positive definite when the squared autoregressive coefficient is below one. Bind the integer time index and regime.',
    'BRIDGE_LAG_CORRELATION_KERNELS': 'The exponential, reciprocal and damped-cosine lag kernels are positive definite at the proved parameter signs. Bind the spacing and the actual decay and oscillation conventions. The proofs cover these integer-grid models.',
    'BRIDGE_GAUSSIAN_MATRIX_LAW': 'Independent real Gaussian coordinates and a matrix square-root factor supply a Gaussian law with the prescribed mean and positive definite covariance. Bind the actual generator and numerical treatment of the factor for simulation replay.',
    'BRIDGE_QUADRATIC_PULSE_OVERLAP': 'The compact quadratic pulse integral and its nonnegative-lag overlap are proved. Bind the center interval, support radius and amplitude. Interior support is required for the untruncated formula.',
    'BRIDGE_KERNEL_FEATURE_SCORE': 'The feature integral, kernel expectation and Hilbert-basis series are proved. Bind the feature map, Bochner integrability and the basis. A sequential coordinate series requires countability, and Pic et al. (2025), p. 50 has an inconsistent factor of one half in the prose rewrite.',
    'METHOD_DAWID_SEBASTIANI_SCORE': 'The expected trace formula and equality at matching means and covariances are proved for finite second moments and positive definite forecast and truth covariances. Bind the actual covariance estimation, units and numerical conditioning. A singular covariance requires a separately defined score convention.',
    'BRIDGE_LAPLACE_POWER': 'The positive Laplace integral represents x^q for x≥0 and 0<q<1. Bind the exponent and the nonnegative argument before use.',
    'BRIDGE_GAUSSIAN_KERNEL_DISTANCE': 'The Euclidean Gaussian kernel distance is an integral of squared characteristic-function differences. The full-support frequency law requires a strictly positive bandwidth parameter, and the expectations use independent product measures.',
    'METHOD_ENERGY_SCORE': 'Strict propriety holds on finite-dimensional Euclidean probability laws with finite moments of order α∈(0,2). The product-law expectation, empirical-law score, independent-member size correction, distinct-pair unbiased estimator and order-two limit are proved. Bind the moment regime, geometry, exact sample estimator and full executable replay.',
    'BRIDGE_FINITE_DISTANCE_ENSEMBLE': 'The empirical score and the distinct-pair estimator use different member-pair denominators. An expectation identity requires measurable draws, an identical first marginal, integrable distance, pairwise independence and more than one member for the latter estimator.',
    'METHOD_CONTINUOUS_RANKED_PROBABILITY_SCORE': 'The CDF threshold integral equals the scalar energy form for finite first moments. Expected regret is the integrated squared CDF gap, positive for unequal laws. Bind the forecast and verifying laws, units, moment regime and the exact finite estimator.',
    'BRIDGE_PROBABILITY_WEIGHTED_CRPS': 'The scalar energy score admits a probability-weighted form with both left and right CDFs. For a finite-first-moment atomless law the two terms coincide. For point masses bind the strict/weak convention.',
    'BRIDGE_REAL_LAW_QUANTILE': 'For every interior level, the generalized inverse of a real CDF has the inclusive threshold characterization. Bind the probability levels and their ordering, including ties and endpoint choices.',
    'METHOD_MIDPOINT_QUANTILE_CRPS': 'The midpoint empirical CDF is a nearest equal-mass grid value. It has uniform CDF error at most half a grid step and minimizes expected CRPS when its law is the verifying law. Bind member count, target law and first moments.',
    'METHOD_POLYNOMIAL_SIMPSON_QUADRATURE': 'Simpson quadrature is exact through cubic polynomials and has the stated quartic residual. Bind the integrand, interval and arithmetic regime.',
    'METHOD_LINEAR_CDF_INTERPOLATION': 'An increasing affine segment has the stated local inverse and exact integrated squared threshold error. Bind the selected unique knots, exterior CDF, interval and concrete rounding choices.',
    'BRIDGE_PIECEWISE_LINEAR_CDF_LAW': 'Ordered distinct abscissae and nondecreasing levels in the unit interval construct a probability law with capped exterior CDF and finite first moment. Bind the actual ordered knots and the endpoint convention.',
    'BRIDGE_QUANTILE_KNOT_SELECTION': 'The predecessor of each request is unique when present. Lowest-request selection from a monotone finite return map yields ordered distinct knots. Bind the actual returned orders and the missing-predecessor behavior. The probability calculation assumes independent uniform level draws.',
    'METHOD_COMPACT_CDF_SCORE_ERROR': 'Compactly supported CDFs with a common exterior convention give a uniform score error from their CDF error. Midpoint resampling converges to the fixed law at a support-length-over-member-count bound. Reconstruction error against a distinct true law is a separate term.',
    'METHOD_GAUSSIAN_CRPS_REFERENCE': 'Gaussian absolute moments give the scalar CRPS and an exact-real series remainder. Bind mean, variance, observation and cutoff. Source-specific rounding enclosures require the evaluated elementary constants.',
    'BRIDGE_FINITE_MEASURE_MIXTURE': 'Finite normalized weights preserve probability mass. Product laws carry the product component weights. Bind the supplied component measures and the integrability of the tested quantity.',
    'BRIDGE_GAUSSIAN_TRUNCATED_FIRST_MOMENT': 'The lower Gaussian first moment follows from the density derivative. Standardization yields the absolute first moment in the cited standard normal PDF/CDF form. Bind the mean and positive variance for that density formula.',
    'METHOD_GAUSSIAN_MIXTURE_CRPS_REFERENCE': 'Scalar Gaussian mixtures have a weighted observation term and an ordered independent component-pair term. The exact-real series bound requires each pair variance at most two and both kinds of shift exponent at most one half. Bind the mixture parameters, units and numerical rounding method.',
    'BRIDGE_GAUSSIAN_EXPONENTIAL_TILT': 'Multiplying a Gaussian density by an exponential shifts the mean by the tilt times the variance. Bind the tilt parameter and the original Gaussian law.',
    'BRIDGE_GAUSSIAN_ORDERING_PROBABILITY': 'Expected CDF under an independent Gaussian law gives the Gaussian difference CDF at zero. Bind means, variances, independence and weak ordering.',
    'BRIDGE_SCALAR_CRPS_TRUNCATED_MOMENTS': 'The observation absolute error splits at the lower tail. For atomless scalar laws the pair term is a single probability-weighted first moment. The full score is one-Lipschitz in the observation. Bind the forecast and moment conditions.',
    'BRIDGE_LOGNORMAL_LAW': 'The exponential image of a Gaussian has a positive-support density and explicit first, second, truncated first moments and variance. Bind the log-location, log-variance and units or supply the corresponding physical moments.',
    'METHOD_LOGNORMAL_CRPS_REFERENCE': 'The exact score uses the lower first moment and a shifted Gaussian ordering probability. The zero-speed approximation at positive speed has error at most the observation distance from zero. Bind the forecast parameters and any finite-precision evaluation bounds.',
    'BRIDGE_UPPER_TAIL_CONDITIONAL_LAW': 'Normalize a restricted scalar law by the mass above the cutoff. Bind the cutoff and positive tail probability. Perturbations of the inverse-square normalizer are bounded when both probabilities are at least one half.',
    'BRIDGE_SCALAR_CDF_WEIGHTED_INTEGRAL': 'Reverse the order of integration to exchange a scalar CDF weight for an upper-tail integral. Bind signed integrability and atomlessness for the strict upper tail. The centered CRPS formula uses this representation.',
    'BRIDGE_TRUNCATED_GAUSSIAN_LAW': 'A Gaussian conditioned above a fixed cutoff has a normalized density and explicit upper, lower and total centered first moments. Bind the cutoff, mean and positive variance.',
    'BRIDGE_GAUSSIAN_DENSITY_SQUARE': 'The square of a Gaussian density is a scaled Gaussian density with half the variance. Bind the common mean, positive variance and integration cutoff.',
    'METHOD_TRUNCATED_NORMAL_CRPS_REFERENCE': 'The exact upper-truncated Gaussian CRPS uses a centered first moment and the half-variance Gaussian tail. Bind the forecast parameters and cutoff. The equivalent survival formula and inverse-square normalizer bound do not certify full floating-point evaluation.',
    'BRIDGE_GAUSSIAN_UPPER_SECOND_MOMENT': 'The derivative of the centered coordinate times the Gaussian density gives the upper second moment including its boundary term. Bind location, positive variance and cutoff.',
    'BRIDGE_SQUARED_TRUNCATED_GAUSSIAN_LAW': 'On a nonnegative upper tail, squaring preserves order and its inverse is the square root. CDF values and first moments of the image law follow from the original CDF and second moments. Bind the original law, nonnegative cutoff and observation scale.',
    'BRIDGE_SCALAR_CRPS_SURVIVAL': 'Bind a probability law and a lower support bound. Finiteness of the threshold loss reduces to square-survival integrability above the bound. The observation contributes a finite-interval correction.',
    'BRIDGE_GENERALIZED_PARETO_LAW': 'Bind the threshold, positive scale and dimensionless shape. The pushforward of a unit exponential gives the CDF, including zero shape and the finite endpoint at negative shape.',
    'BRIDGE_BETA_LAW': 'Bind two positive dimensionless shape parameters and the unit-interval support. Density weighting by the variate raises the first shape by one; corresponding first moments use the shifted CDF.',
    'METHOD_BETA_CRPS_REFERENCE': 'For two positive shapes the beta score uses ordinary and shifted CDFs and a doubled-shape normalizer ratio. The half-shift Gamma expression follows by duplication. Bind dimensionless observations and verify numerical evaluation separately.',
    'BRIDGE_GAMMA_LAW': 'Bind positive shape and rate and the nonnegative support. Shape increments give first and second moments. The unit-rate CDF uses a rate-scaled observation, and mean-variance parameters require both inputs to be positive.',
    'BRIDGE_GAMMA_EXPONENTIAL_MOMENT': 'Exponential weighting changes the rate to rate minus tilt. The full moment is finite exactly for positive residual rate. For an upper truncation bound the omitted moment uses the tilted-law tail.',
    'METHOD_EXPONENTIAL_MIDPOINT_BINS': 'Uniform bins with exact mass weights bound the finite-interval exponential integral by midpoint sums times exp of the signed half-bin tilt. Separately bind tail loss and numerical errors in bin coordinates and weights.',
    'BRIDGE_GENERALIZED_EXTREME_VALUE_LAW': 'The exponential coordinate provides the fitted real law. Bind source shape convention, positive scale, support and the first-moment regime ξ < 1 when using moment-based scores.',
    'BRIDGE_GENERALIZED_EXTREME_VALUE_CRPS': 'For nonzero shape ξ < 1, positive scale and strict printed support, probability-weighted truncated moments give the exact incomplete-Gamma CRPS coordinate formula. Support boundaries, ξ >= 1 and numerical enclosures remain outside this theorem.',
    'BRIDGE_GEV_RETURN_LEVEL': 'Bind the stationary block law, positive scale and period T > 1 in block units. The inverse CDF gives exceedance 1/T, the Gumbel limit at zero shape, and a location and scale perturbation bound at fixed shape and period.',
    'BRIDGE_GENERALIZED_EXTREME_VALUE_CRPS': 'Bind the positive scale, nonzero shape below one, and component of the observation support. The exponential-coordinate Gamma formula covers the interior regime. Check the zero-shape and exterior-support formulas separately and bind the numerical evaluation.',
    'BRIDGE_GEV_VARIANCE': 'The nonzero-shape variance follows from the first two exponential-coordinate Gamma moments for ξ < 1/2. Bind the source sign convention and admissible fitted scale.',
    'METHOD_CRPS_SECOND_MOMENT_TAIL': 'Bind the nonnegative support, finite second moment, positive cutoff and an observation at or below the cutoff. The tail error bound does not enclose finite-interval quadrature or floating-point rounding.',
    'METHOD_GAMMA_CRPS_REFERENCE': 'The exact density and shifted-CDF forms share the doubled-shape and doubled-rate density overlap. Bind the positive rate, observation and units. The original 2013 thesis link in the Zamo and Naveau bibliography is unresolved. The corresponding 2015 Scheuerer and Möller journal formula is checked separately.',
    'BRIDGE_LEFT_CENSORED_REAL_LAW': 'Bind the signed shift, zero censoring threshold, base measure and observation. At and above zero the CDF is the shifted base CDF, and the atom is its value at the cutoff. The score reduction requires a finite base threshold integral and nonnegative observation.',
    'BRIDGE_CDF_DENSITY_CALCULUS': 'Bind an integrable density representing the CDF. Its primitive is continuous, and the density is the pointwise derivative where it is continuous.',
    'BRIDGE_GAMMA_SQUARE_CDF_INTEGRAL': 'Bind positive shape and rate. The closed lower square-CDF primitive uses the original, shifted-shape and doubled-shape laws. The density may be singular at zero, where integration uses CDF continuity.',
    'BRIDGE_EMPIRICAL_CRPS_FITTING': 'Bind finite nonempty observations, a common empirical reference and a forecast law with a finite first moment. Integrated quadratic CDF distance and mean CRPS differ by the empirical self-score.',
    'METHOD_CENSORED_SHIFTED_GAMMA_CRPS': 'Use the signed shift in Scheuerer and Hamill Eq. (2) and the nonpositive fitting convention on p. 4583. The zero atom requires negative shift. The printed Eq. (10) and the Eq. (7) and Eq. (8) objective identity are checked for nonnegative observations. Original supplement access and finite-precision score evaluation remain open.',
    'BRIDGE_WEIGHTED_FINITE_LAW': 'Bind finite indexed observations and nonnegative weights with unit total. The weighted measure, threshold mass, mean and ordered-pair distance retain repeated values.',
    'BRIDGE_NEIGHBORHOOD_TAPER': 'Bind a positive radius, distances in the same units and a cell strictly inside the radius. The clipped quadratic weights then sum to one. Cells on or outside the boundary contribute zero.',
    'BRIDGE_NORMALIZED_LOG_LINK': 'Bind a dimensionless input and curvature. The link is strictly increasing for positive curvature and nonnegative inputs. Its zero-curvature limit is the linear link.',
    'BRIDGE_EMPIRICAL_QUANTILE_MAPPING': 'Bind the empirical weights, training values and interior probability levels. The inverse-CDF rank interval is exact at atoms. Values absent from the training sample have no exact inverse-CDF rank. Different compatible levels at a tie can give different target quantiles, bounded by the target quantile range.',
    'BRIDGE_QUANTILE_DELTA_MAPPING': 'Match the assigned rank in projected, historical modeled and observed laws. Positive historical baselines are required for a physical ratio. Bind rank interpolation, quantile order and trace or cap activation before claiming a corrected-law trend.',
    'BRIDGE_EMPIRICAL_ORDINAL_REORDERING': 'A stable ordinal permutation leaves the sorted donor sample and its empirical law unchanged. Exact ordinal rank equality requires distinct donor values. Bind the template, donor and operational tie policy.',
    'METHOD_CANNON_PRECIPITATION_QDM': 'Cannon et al. 2015 Eqs. (1)–(6) and Appendix A give the pointwise absolute or ratio change. Bind the original seasonal and projected windows, fitting convention, dry trace and cited comparison baselines.',
    'METHOD_GEV_RETURN_LEVEL_REPLAY': 'Cannon et al. 2015 Appendix B checks density, CDF, inverse, nonzero-shape variance and shifted beta reflection under κ = −ξ. A stationary annual law gives 5% exceedance at T = 20. Recover original annual Rx1day, the fit invocation, normalization, admissible scale and shape restrictions, and replay the return-level comparisons.',
    'METHOD_CANNON_CMIP5_EXTREMES_REPLAY': 'Recover all three original CMIP5 and NRCAN grids, masks and scenario windows, then reproduce the synthetic examples, ETCCDI diagnostics and 20-year return-level comparisons.',
    'METHOD_ROTATED_MULTIVARIATE_QDM': 'Eqs. (4)–(7) and step (d) use Euclidean energy distance, supplied orthogonal rotations, absolute corrections and final ordinal restoration. Bind normalization, interpolated ranks and trace policy to the actual implementation.',
    'METHOD_NPDFT_RANDOM_ROTATION_CONVERGENCE': 'Pitié et al. 2007 Appendix A Theorem 1 covers a standard Gaussian target and random axes with differentiable marginal matching. Prove or supply a verified bridge for arbitrary direct finite empirical MBCn targets before using this theorem to certify convergence.',
    'METHOD_MBCN_CLIMATE_VALIDATION_REPLAY': 'Bind original CanRCM4, WFDEI, image and precipitation inputs, rotations and finite iteration settings, FWI routines and evaluation masks. Resolve the stated early-stopping direction for the raw energy distance.',
    'BRIDGE_EXTREMA_RANGE': 'The reconstructed extrema remain ordered exactly when the carried range is nonnegative. Separate monotone maps require cross-order of the two mappings. Bind paired endpoint and range units.',
    'BRIDGE_SEASONAL_TRAINING_WINDOW': 'Each complete year contributes one occurrence per integer offset. Bind year and calendar indexing, boundary wrap, missing-date and leap-day rules, and the source interpolation and rank convention.',
    'METHOD_TEMPERATURE_RANGE_QUANTILE_CORRECTION': 'For the stated complete 620-slot design, ordered observations and interior empirical ranks, Cases 2 and 3 retain the corrected nonnegative range and obey paired RMSE bounds. The literal Cases 1 and 3 have identical corrected maxima under matched inputs.',
    'METHOD_CMIP3_TEMPERATURE_VALIDATION_REPLAY': 'Recover the seventeen original CMIP3 daily runs and the original gridded observations, regridding and validation masks, and resolve the Table 1 model label and the stated 15 percent maximum-RMSE baseline before verifying the published comparisons.',
    'METHOD_PRECIPITATION_QUANTILE_ADJUSTMENT': 'Section 4a maps a supplied source rank to the matching observed quantile through 0.9 and uses a linear upper mapping above 0.9. Bind the source rank and interpolation convention, censoring and zero policy, and the upper-tail coefficients and joining behavior from Appendix A. Check the paired arrays before claiming source replay.',
    'METHOD_PRECIPITATION_NEIGHBORHOOD_PREDICTORS': 'Eqs. (3)–(6) use equal member weights within each distance-weighted cell and all ordered pairs for dispersion. Bind the published grid, radius, quantile mapping, matched forecast and water arrays, and member count.',
    'METHOD_PRECIPITATION_CSGD_REGRESSION': 'Eqs. (11)–(15) give positive latent gamma parameters and compose with Eq. (10) for nonnegative observations, given positive climatology denominators, admissible predictors and published coefficient bounds. Recover the original fit, fixed climatological shift, dry-cell pooling, monthly leave-one-year-out masks, fitted parameters and verification results.',
    'METHOD_PRECIPITATION_CSGD_PREPROCESSED_SCORE': 'The already supplied positive ranks and admissible upper fit yield nonnegative adjusted precipitation. With admissible original predictors and regression parameters the composed score is Eq. (10). Fitting the ranks and coefficients and validating the numerical evaluation remain open.',
    'METHOD_PRECIPITATION_CSGD_FIGURE_CONFIGURATION': 'The zeros for coefficients 3, 4 and 8 printed on pp. 4585–4586 remove the forecast mean from the fitted law when water is fixed. Figure 5 and the Figure 6 experiment describe varying that mean alone. The untransformed five-member values on p. 4585 use the distinct-pair divisor 20. Eq. (6) gives 3.2 and 1.84 with divisor 25. Recover the original coefficients and confirm the dispersion convention before replay.',
    'METHOD_GEV_CRPS_REFERENCE': 'The zero-shape Gumbel exponential-integral formula is proved for every real location and observation and positive scale, bound to Friederichs–Thorarinsdottir arXiv v3 Eq. (10). The nonzero-shape incomplete-gamma expression, support boundaries and finite-score conditions remain open. Resolve the cited Wiley publisher-version comparison and check numerical regimes and finite-precision evaluation before replay.',
    'BRIDGE_LOGISTIC_LAW': 'Bind a real location, positive scale and whole-real support. The sigmoid CDF has an atomless normalized density, first moment equal to the location, and softplus half-line moments. Location, scale and observation share units; the standardized coordinate is dimensionless.',
    'METHOD_LOGISTIC_CRPS_REFERENCES': 'Taillardat Appendix B(g) is proved from the two squared-CDF tails for every real observation and positive scale. Appendix B(j) is proved for the zero-censored logistic law with its retained zero atom and nonnegative observations. Appendix B(h) has a proved corrected conditional-law formula and counterexamples refuting the literal print. B(k) now has a registered corrected alternative tail evaluation and closed form for nonnegative observations; the literal printed formula remains refuted. B(i) has registered complete first and CDF-weighted first moments, a lower-first-moment beta-CDF reduction, and an independently audited incomplete-beta/hypergeometric identification yielding the positive lower first moment. Its AnalyticBridges inhabitant remains open pending a separately audited composition, so the printed formula remains conditional. Fitted inputs, numerical enclosures and replay remain open.',
    'BRIDGE_CIRCULAR_ANGULAR_DISTANCE': 'Directions use radians on AddCircle (2*pi), with wrapped metric in [0,pi]. The deterministic and independent-pair energy algebra is proved; general Fourier propriety and von Mises evaluation remain open.',
    'METHOD_CIRCULAR_CONTINUOUS_RANKED_PROBABILITY_SCORE': 'Grimit et al. Eqs. (7)–(8), reached from Taillardat Appendix B(m), use the angular energy score and all ordered ensemble pairs. Bind a nonempty ensemble and the original forecast and observation arrays before replay.',
    'BRIDGE_CIRCULAR_UNIFORM_HAAR_SCORE': 'The normalized circular Haar law has observation and independent-pair angular expectations pi/2 and exact score pi/4. This uniform result does not prove general propriety or a von Mises closed form.',
    'METHOD_CIRCULAR_CRPS_REFERENCE': 'Taillardat Appendix B(m) delegates to Grimit et al. The angular, empirical, deterministic and uniform subset is checked. General Fourier propriety, exact and numerical von Mises scores, publisher-version comparison and forecast replay remain open.',
    'BRIDGE_EMPIRICAL_FOREST_CDF': 'Bind finite nonempty routed leaves, equal tree weights and empirical response occurrences. The resulting CDF can jump; use the generalized-inverse inequalities and preserve repeated responses.',
    'METHOD_QUANTILE_REGRESSION_FOREST_TRAINING': 'Recover predictors and observations on the published training masks. Verify CART split variance, tie policy, bootstrap occurrences, random feature subsampling and the original forest fit.',
    'METHOD_ENSEMBLE_MODEL_OUTPUT_STATISTICS': 'Bind observation and predictor units, fitting windows, fitted location and scale, and the optimization stopping and initialization rules. Recover the published PEARP parameters and forecasts for replay.',
    'METHOD_RANK_HISTOGRAM_DIAGNOSTICS': 'Check rank and PIT calibration assumptions, ties, normalized variance, discrepancy norms, entropy, and bootstrap dependence. Preserve the distinction between sampled members and deterministic forecast quantiles.',
    'METHOD_GENERALIZED_PARETO_CRPS_REFERENCE': 'The threshold CRPS is finite exactly when the generalized Pareto shape is below two. Bind the support branch and use separate formulas at zero and unit shape. The exact cutoff remainder bounds the omitted square-survival integral; arithmetic rounding still requires validation.',
    'METHOD_SQUARED_TRUNCATED_NORMAL_CRPS_REFERENCE': 'The score after squaring uses a probability-weighted second moment and the upper first moment of the halved-variance density. Bind cutoff, Gaussian parameters on the root scale and observation on the original scale. Use the corrected Hemri Eq. (10) with the restored w factor.',
    'BRIDGE_ORDERED_ENSEMBLE_MOMENTS': 'For monotone samples the absolute-pair sum is twice the single rank-weighted sum. Bind sort order, indexing and member count, retaining tied values. The L-moment normalization requires more than one member.',
    'BRIDGE_ENSEMBLE_COVARIANCE_RANK': 'For an ordinary nonempty centered ensemble the covariance rank is at most member count minus one, under either scalar normalization. Bind the estimator and regularization. A sufficient member count gives no lower bound on the smallest eigenvalue.',
    'METHOD_PROBABILISTIC_ENSEMBLE_REPLAY': 'Bind verification observations and times, ensemble realizations, spatial masks and probability law. Check the ensemble-size bias, model configurations, exact numerical estimators and observation/reanalysis comparability before reproducing the reported scores.',
    'BRIDGE_SEASONAL_MEAN_BENCHMARK': 'The within-group and between-group loss partition is proved for a finite in-sample calendar partition. Bind the actual climatology training years, leap-day convention, paired mask and positive denominator. An independently trained baseline needs a separate comparison.',
    'BRIDGE_AFFINE_CALIBRATION_SKILL': 'The two regression directions and the squared Pearson coefficient for the observed-on-simulated fit are proved. Reconcile Melsen et al. (2025) Eq. (A3) with Aitken (1973), p. 123, before treating the printed fit as the cited coefficient.',
    'METHOD_ABSOLUTE_POWER_HYDROGRAPH_SCORE': 'The absolute-power and pointwise-relative formulas are implemented, including error-order checks. Krause et al. (2005), pp. 91–93 leave the universal first-power ordering incompatible with positive paired counterexamples. Full run replay needs the Wilde Gera discharge, random multipliers, and prefix indexing.',
    'METHOD_CITATION_HISTORY_REPLAY': 'Melsen et al. (2025), section 3 and Figs. 1 and 3 name Scopus retrieval dates and the sampled citing literature. The original query exports, ranked 25-paper set, manual coding and data used for plot fractions are unbound.',
    'BRIDGE_GAUSSIAN_CONDITIONAL_REGRESSION': 'The nonsingular bivariate density yields the exact Gaussian conditional distribution and an independent centered residual. Bind the source predictor direction, strictly positive standard deviations, covariance determinant and population moments. Gupta et al. (2009), p. 83 also needs matched means for a unit slope to give the one-to-one population line. Degenerate or non-Gaussian laws and fitted-data validity remain separate.',
    'METHOD_HBV_DISTRIBUTED_CALIBRATION': 'Gupta et al. (2009), pp. 84–85, Fig. 5 and Table 1 give the grids, conceptual stores, forcings and calibration settings. Bind the update equations and fixed snow and routing values from Kling and Gupta (2009), DOI 10.1016/j.jhydrol.2009.04.031, then identify the original basin records, initial stores, routing boundary series, SCE runs and numerical errors.',
    'METHOD_HYMOD_RUNOFF_REPLAY': 'Gupta et al. (2009), p. 82, Fig. 1 names Boyle (2000), HyMod, Leaf River and 11 years of daily data. It does not identify the exact record window, run-specific parameter samples or initialized stores. Recover the cited model, forcing and simulations before replay.',
    'BRIDGE_TWO_LAYER_SOIL_WATER_BALANCE': 'The local and integrated pre-routing ledger are proved. Bind areal inventory units and internal transfers to the physical catchment. Routed outlet budgets additionally need initial routing storage and the mass left in the routing tail.',
    'BRIDGE_QQE_ACCOUNTING_ALGEBRA': 'Liu et al. Eqs. (2)–(6) give denominator-guarded quantity and quality ratios, fractional-percentage Tennant accounting and unit-coherent grey-water dilution. Eq. (5) needs Pij/100 and Eq. (6) needs an explicit factor 1000 in the printed kg/yr, mg/L to m3/yr units. APEX, raw arrays and rounded case-study replay remain unbound.',
    'METHOD_QQE_WATER_SCARCITY_CHECKS': 'The source module checks exact synthetic arithmetic for Table 1 Good-habitat percentages and Eqs. (2), (3), (5) and (6). These are not the reported Huangqihai values. Recover APEX code/version, calibration, raw monthly flows, withdrawals, loads and sector tables before execution or observational validation.',
    'BRIDGE_MORPHOMETRIC_RATIOS': 'Positive-area, perimeter and length ratios, rescaling and half-up display intervals are proved for bounded morphometric algebra. Bind coherent physical units and actual indexed stream data before using these identities as a DEM/GIS derivation.',
    'METHOD_GILGEL_ABAY_MORPHOMETRY': 'Nineteen printed scalars from Gilgel Abay Tables 1–2 are checked. The source-defined texture N1/P and elongation with Lb=93 are proved inconsistent with the printed 1.17 and 0.49; separately named Nu=662 and 141-km alternatives are not substitutions. DEM/GIS replay, summation indices, unit reconciliation and hydrologic validation remain open.',
    'BRIDGE_PERCENTAGE_DISCORDANCE': 'Signed percentage discordance is proved under explicit same-row, common-unit and nonzero-207Pb*/206Pb*-date premises, including equivalent, cleared, sign and Ma-rescaling forms. These scalar identities do not derive geochronology or uncertainty propagation.',
    'METHOD_YARRABUBBA_DISCORDANCE': 'The two supplement rows 14YB07-z1.1 and 14YB07-m3.2 have exact rational discordance values 30900/2539 and -7000/757 with proved signs; the other 61 rows are listed but not computed. Geochronological reduction, regression, uncertainty, iSALE, replay and observational validation remain open.',
    'BRIDGE_MICROTREMOR_HVSR': 'Bounded scalar HVSR, period, window-count, SESAME and vulnerability formulas are proved with strict thresholds and distinct printed/prose readings. Raw miniSEED records, spectral processing, peak picking, interpolation, source notation discrepancies and observational validation remain open.',
    'METHOD_SUSILO2024_MICROTREMOR': 'Ten printed Table 1 stations have exact period and prose/table-A0 vulnerability checks; selected Table 2 and crack-site discrepancies are preserved. Raw spectra, processing controls, classification closure, interpolation, uncertainty and independent validation remain open.',
    'BRIDGE_OCCUPANCY_DURATIONS': 'Exact occupancy-duration equations, sign domains and rounding bounds are proved. External OctoMap/global-volume semantics, l_free sign conventions, per-scan aggregation and convergence remain source-anchored open dependencies.',
    'METHOD_GEHRUNG_OCCUPANCY_DURATIONS': 'All 16 printed Table 1 entries equal exact unrounded products; seven noninteger B–D entries differ from literal full-product ceilings. Two-pass scanning, raycasting, labeling, replay and observational validation remain open.',
    'BRIDGE_WEIGHTED_NEXUS_ALGEBRA': 'Reusable normalized-score weighted means, weight-sum-one reduction, [0,1] bounds and uniform error preservation are proved. Patel-specific ratings and outer sums are excluded; bind actual indicator populations, weights and units.',
    'METHOD_EL_GAFY2017_INDICATOR_AND_FOOTPRINT_ALGEBRA': 'Bounded Eqs. (1)–(12), (15) and (16) algebra is proved with explicit denominator, finite-set and unit premises. Printed grouping, notation and unit discrepancies remain unrepaired; raw CAPMAS/EAS/WMRI inputs, external energy closures, normalization populations, uncertainty and replay remain open.',
    'BRIDGE_FINITE_FOURIER_2D': 'The full finite transform has an inverse with explicit normalization. Bind both sample axes, phase signs, normalization and the error from truncating modes on the actual data.',
    'BRIDGE_AVAILABLE_STATION_COMPOSITION': 'Bind a nonempty station roster at each time, nonzero latitude cosines and aligned disturbances. Bound errors due to missing stations and normalization.',
    'METHOD_ANNUAL_ABSOLUTE_INDEX_AGGREGATION': 'Recover year boundaries, the hourly observation mask and gap weights. Compute absolute values before averaging and verify which hours enter each annual estimate.',
    'METHOD_KARINEN_MURSULA_2005_FOURIER': 'Resolve the printed transform normalization and selection of the 7 by 7 modes. Check the reconstructed quiet variation against the original 12 by 24 grid.',
    'METHOD_KARINEN_MURSULA_2005_STATION_COMPOSITION': 'Recover station baselines, quiet variation, time alignment and latitude corrections. Test the two averaging orders against source Dst records with changing station availability.',
    'METHOD_KARINEN_MURSULA_2005_AP_LAWS': 'The two rounded laws use annual mean absolute Dst in nT. Recover annual Dst and Ap observations, reproduce each period fit and bound prediction uncertainty.',
    'BRIDGE_ELMAN_RECURRENT_FORECAST': 'Bind state dimensions, inputs, divisors, activation, weights and initial context. Bound numerical error through the recurrent horizon.',
    'METHOD_TRAINING_TARGET_NORMALIZATION': 'Resolve whether the EDDA training objective uses physical Dst or targets normalized by Nr4. Check both interpretations against recorded losses.',
    'METHOD_ERROR_SIGN_CONVENTION': 'The printed percentage error divides by a signed bin centre. Recover the reporting convention for negative and zero centres and reproduce the published bin scores.',
    'METHOD_VARIANCE_CONVENTION': 'Identify the event windows, observations and variance divisor. Verify the positive variance premise and replay normalized mean square error per event.',
    'METHOD_OPTIMIZATION_REPRODUCIBILITY': 'Recover the training inputs, parameter initialization, optimization sequence and stopping rule. Compare the resulting weights with the published rounded matrix.',
    'METHOD_NETWORK_RECURRENCE': 'Reconstruct hourly inputs and context through gaps. Check each one-hour forecast against an independent run and score only the declared evaluation windows.',
    'BRIDGE_CUMULATIVE_DELAY_ROUTING': 'Successive cumulative fractions give a causal convolution and queue recurrence with exact outlet plus pending mass. Bind the time convention, prehistory or empty initial queue, and any supplied CDF error and cutoff bounds.',
    'METHOD_FUSE_GAMMA_ROUTING': 'Clark Eqs. (13a)–(13b) give the rate as shape over mean delay. A daily routing ledger covers the printed shape 3 and separately models the public NCAR shape 2.5 with cutoff normalization. Bind each original executable, exact initial and final queue, routing parameters and numerical CDF errors.',
    'METHOD_FUSE_TOPOGRAPHIC_RUNOFF': 'The printed shifted gamma terrain law, power mean, and TOPMODEL surface runoff and baseflow are checked under their positive-storage and moment conditions. The infinite moment requires terrain scale smaller than the baseflow exponent. Table bounds admit divergence. The public finite midpoint cutoff uses a separate approximate normalizer. Bind study topology, terrain units, accepted parameter draws, closure version and floating-point error.',
    'METHOD_FUSE_DAILY_RUNOFF': 'Clark et al. (2008), sections 4–6 and Appendix A specify the model. Store budgets, evaporation bounds, the TOPMODEL branch and Eq. (13) daily routing are checked under their stated hypotheses. Formalize the other runoff branches and adaptive implicit solver, then bind the sampled parameters, initial storage, time window, forcing, and executable for each application.',
    'BRIDGE_WEIGHTED_EMPIRICAL_QUANTILE': 'The inverse cumulative mass convention, uniqueness and perturbation bounds are proved for fixed weights. Lane et al. (2019), section 3.3 does not print its weighted interpolation and tie rules. Bind the implementation before claiming exact reproduction of the published percentile series.',
    'BRIDGE_UNCERTAINTY_INTERVAL_AGREEMENT': 'The point-error scale and intersection over enclosing span are proved for positive denominators. Lane et al. (2019), p. 4019 describes the normalization in prose. Confirm the exact coded span and degenerate-interval behavior against the producer workflow.',
    'METHOD_UNCERTAINTY_OBSERVATION': 'Bind observation operator, dependence structure, calibration and scientifically justified tolerance.',
    'METHOD_MULTIPLE_WAVELET_COHERENCE': 'The conditional spectral quadratic-form bounds and one-predictor reduction are proved. Bind the actual wavelet construction, smoothing, scale-location domain, positive-definite predictor spectrum, positive response auto-power and positive-semidefinite joint spectrum. Finite-sample estimation, AR(1) Monte Carlo significance, multiple testing and numerical or observational replay require separate evidence.',
    'METHOD_THRESHOLD_EVENTS': 'Bind the threshold construction, calendar and missing observations. Check run boundaries and robustness near the threshold against the archived implementation.',
    'BRIDGE_EMPIRICAL_QUANTILE': 'Bind the matched observation pool, quantile convention and numerical error tolerance. The uniform error theorem assumes the same sample indices and interpolation convention.',
    'BRIDGE_FINITE_VARIABILITY': 'Bind the observed variable, varying reference, and sample divisor. Match the convention to the study analysis and quantify observation error for each use.',
    'METHOD_WEIGHTED_CATEGORY_AREA': 'Bind nonoverlapping cells or segments, the source geometry and mask, area or length in consistent units, and classification over that domain.',
    'METHOD_CENTERED_LINEAR_TREND': 'Bind the source time window and observed series. Match the uncertainty model separately before interpreting significance.',
    'METHOD_PAIRED_LEAST_SQUARES': 'Bind the paired predictor and response, fit weights and intercept convention. Source code behavior at rank deficiency is checked separately.',
    'BRIDGE_ABSOLUTE_ERROR_ALLOCATION': 'Bind the signed component ledger and aggregation weights. Keep the source treatment of zero denominators explicit for each application.',
    'BRIDGE_NORMALIZED_DEPARTURE': 'Bind the local reference and percentile threshold, prove the positive separation for the selected regime, and resolve exact category ties and error margins.',
    'METHOD_WEIGHTED_ARITHMETIC_WATER_QUALITY': 'Bind nonzero standards and reciprocal sums, standard-ideal separation and the source concentration units. Resolve Patel et al. Table 1 turbidity/K discrepancies, Eq. (5) aggregation, Table 2 continuous-score gaps, the IS standard citation, missing laboratory data and Excel replay before claiming published classifications.',
    'BRIDGE_EVENT_PREFIX_CUMULATIVE': 'Bind sampling intervals and anomaly units and determine whether the source reports a terminal sum or a maximum of running sums. The equality criterion requires nonnegative suffix sums after every nonempty prefix.',
}

# The forecast inputs are paper-specific assumptions. Keep them separate from
# the shared methods whose open obligations are required by validate_graph.
FORECAST_INPUT_OBLIGATIONS = {
    'INPUT_NORMALIZATION_CONSTANTS': 'Bind nonzero divisors and target scale to the units, hourly averaging and transformations used to train the network.',
    'INPUT_INITIAL_CONTEXT_AND_WARMUP': 'Supply the initial hidden state, warm-up interval, reset times and missing-input policy for each evaluated sequence.',
    'INPUT_FORECAST_TIME_CONVENTION': 'Align each input hour with its one-hour-ahead target and establish the measurement availability cutoff.',
    'INPUT_EVALUATION_PARTITION': 'Provide the training, validation and evaluation intervals. Check for overlap, repeated events and leakage through preprocessing.',
}

for name, obligation in (OPEN_OBLIGATIONS | FORECAST_INPUT_OBLIGATIONS).items():
    NODES[name]['open_obligation'] = obligation

SUBFIELDS = {
    'Soil Science': ['ROUTE_SOIL'],
    'Geology': ['ROUTE_GEOLOGY'],
    'Geophysics': ['ROUTE_SEISMIC', 'ROUTE_EM'],
    'Oceanography': ['ROUTE_OCEAN'],
    'Earth-Surface Processes': ['ROUTE_SEDIMENT'],
    'Water Science and Technology': ['ROUTE_HYDROLOGY'],
    'Atmospheric Science': ['ROUTE_ATMOSPHERE'],
    'Pollution': ['ROUTE_POLLUTION'],
    'Space and Planetary Science': ['ROUTE_PLANETARY'],
    'Environmental Chemistry': ['ROUTE_GEOCHEMISTRY'],
    'Environmental Engineering': ['ROUTE_POLLUTION', 'ROUTE_HYDROLOGY'],
    'Geochemistry and Petrology': ['ROUTE_GEOCHEMISTRY', 'ROUTE_GEOLOGY'],
    'Nature and Landscape Conservation': ['ROUTE_ECOLOGY'],
    'Ecology': ['ROUTE_ECOLOGY'],
    'Global and Planetary Change': ['ROUTE_CLIMATE'],
    'Waste Management and Disposal': ['ROUTE_POLLUTION'],
    'Paleontology': ['ROUTE_PALEONTOLOGY'],
    'Ecological Modeling': ['ROUTE_ECOLOGY'],
}

# These Earth Challenge problem fields propose routes for legacy papers with
# an owner problem but no OpenAlex subfield. They do not verify paper physics.
FIELD_ROUTES = {
    'Abrupt water release and landscape cascades': ['ROUTE_HYDROLOGY', 'ROUTE_SEDIMENT'],
    'Adaptation and systemic Earth risk': ['ROUTE_CLIMATE', 'ROUTE_ECOLOGY'],
    'Agroecology and food-system resilience': ['ROUTE_SOIL', 'ROUTE_ECOLOGY'],
    'Aquatic ecology, biogeochemistry and environmental hazards': ['ROUTE_ECOLOGY', 'ROUTE_GEOCHEMISTRY', 'ROUTE_POLLUTION'],
    'Astrochemistry and organic geochemistry': ['ROUTE_GEOCHEMISTRY', 'ROUTE_PLANETARY'],
    'Atmospheric chemistry, aerosols and dust': ['ROUTE_ATMOSPHERE', 'ROUTE_GEOCHEMISTRY'],
    'Atmospheric electricity': ['ROUTE_EM', 'ROUTE_ATMOSPHERE'],
    'Atmospheric molecular chemistry': ['ROUTE_ATMOSPHERE', 'ROUTE_GEOCHEMISTRY'],
    'Atmospheric water and precipitation': ['ROUTE_ATMOSPHERE', 'ROUTE_HYDROLOGY'],
    'Biomineralization': ['ROUTE_GEOCHEMISTRY', 'ROUTE_ECOLOGY'],
    'Biosphere energetics and nutrients': ['ROUTE_ECOLOGY', 'ROUTE_GEOCHEMISTRY'],
    'Climate dynamics, causation and control': ['ROUTE_CLIMATE'],
    'Coasts, deltas and relative sea level': ['ROUTE_OCEAN', 'ROUTE_SEDIMENT'],
    'Community ecology and ecosystem function': ['ROUTE_ECOLOGY'],
    'Compound Earth-system extremes': ['ROUTE_CLIMATE', 'ROUTE_HYDROLOGY'],
    'Cryosphere': ['ROUTE_ICE'],
    'Deep Earth and planetary materials': ['ROUTE_GEOLOGY', 'ROUTE_PLANETARY'],
    'Deep biosphere': ['ROUTE_ECOLOGY', 'ROUTE_GEOLOGY'],
    'Developmental biophysics': ['ROUTE_ECOLOGY'],
    'Disease ecology and environmental health': ['ROUTE_ECOLOGY', 'ROUTE_POLLUTION'],
    'Earthquakes and rupture': ['ROUTE_SEISMIC', 'ROUTE_GEOLOGY'],
    'Environmental and engineering geology': ['ROUTE_GEOLOGY', 'ROUTE_POLLUTION'],
    'Environmental biochemistry': ['ROUTE_GEOCHEMISTRY', 'ROUTE_ECOLOGY'],
    'Environmental virology': ['ROUTE_ECOLOGY'],
    'Episodic greenhouse-gas exchange': ['ROUTE_CLIMATE', 'ROUTE_GEOCHEMISTRY'],
    'Evolutionary dynamics': ['ROUTE_ECOLOGY', 'ROUTE_PALEONTOLOGY'],
    'Geoarchaeology and human–Earth history': ['ROUTE_GEOLOGY', 'ROUTE_PALEONTOLOGY'],
    'Geohealth': ['ROUTE_ECOLOGY', 'ROUTE_POLLUTION'],
    'Geological time and Earth history': ['ROUTE_GEOLOGY', 'ROUTE_PALEONTOLOGY'],
    'Hidden Earth and observational identifiability': ['ROUTE_GEOLOGY', 'ROUTE_SEISMIC', 'ROUTE_EM'],
    'High-energy astroparticle physics': ['ROUTE_ASTROPARTICLE'],
    'Hydrology and groundwater': ['ROUTE_HYDROLOGY'],
    'Inverse problems and observation design': ['ROUTE_INVERSE_METHOD'],
    'Lakes and limnogeology': ['ROUTE_HYDROLOGY', 'ROUTE_OCEAN'],
    'Land, ecosystems and inland-water carbon': ['ROUTE_ECOLOGY', 'ROUTE_GEOCHEMISTRY'],
    'Landscape and sediment dynamics': ['ROUTE_SEDIMENT'],
    'Life–Earth evolution and biosignatures': ['ROUTE_PALEONTOLOGY', 'ROUTE_ECOLOGY'],
    'Molecular geoscience': ['ROUTE_GEOCHEMISTRY'],
    'Nuclear astrophysics and cosmochemistry': ['ROUTE_ASTROPARTICLE', 'ROUTE_PLANETARY'],
    'Ocean biogeochemistry and crustal exchange': ['ROUTE_OCEAN', 'ROUTE_GEOCHEMISTRY'],
    'Ocean physics and seafloor': ['ROUTE_OCEAN'],
    'Origins of life': ['ROUTE_ECOLOGY', 'ROUTE_GEOCHEMISTRY', 'ROUTE_PLANETARY'],
    'Paleontology and the history of life': ['ROUTE_PALEONTOLOGY'],
    'Photosynthetic energy conversion': ['ROUTE_ECOLOGY', 'ROUTE_GEOCHEMISTRY'],
    'Planet formation and comparative worlds': ['ROUTE_PLANETARY'],
    'Planetary biosignatures': ['ROUTE_PLANETARY', 'ROUTE_ECOLOGY'],
    'Planetary surfaces and regolith': ['ROUTE_PLANETARY', 'ROUTE_SEDIMENT'],
    'Reactive transport and self-organizing pathways': ['ROUTE_GEOCHEMISTRY', 'ROUTE_HYDROLOGY'],
    'Resources, subsurface use and intervention': ['ROUTE_GEOLOGY', 'ROUTE_HYDROLOGY'],
    'Rock and mineral processes': ['ROUTE_GEOLOGY', 'ROUTE_GEOCHEMISTRY'],
    'Sedimentary basins and diagenesis': ['ROUTE_GEOLOGY', 'ROUTE_SEDIMENT'],
    'Slope failure and debris flows': ['ROUTE_SEDIMENT', 'ROUTE_GEOLOGY'],
    'Soils and the critical zone': ['ROUTE_SOIL'],
    'Solar–terrestrial electrical coupling': ['ROUTE_EM', 'ROUTE_PLANETARY'],
    'Space weather and upper atmosphere': ['ROUTE_EM', 'ROUTE_PLANETARY'],
    'Surface transport and pattern formation': ['ROUTE_SEDIMENT'],
    'Tectonics and continental evolution': ['ROUTE_GEOLOGY', 'ROUTE_SEISMIC'],
    'Tsunamis and disaster cascades': ['ROUTE_OCEAN', 'ROUTE_SEISMIC'],
    'Volcanoes and magmatism': ['ROUTE_GEOLOGY', 'ROUTE_GEOCHEMISTRY'],
    'Weather and predictability': ['ROUTE_ATMOSPHERE'],
}

# These routes are supported by a source-specific receipt, yet remain partial.
SOURCE_OVERRIDES = {
    'OA-GEO-W2120013349': ['ROUTE_ECOLOGY'],
    'OA-GEO-W2529422904': ['ROUTE_EM'],
    'OA-GEO-W2732270144': ['ROUTE_OCEAN', 'ROUTE_ICE'],
    'OA-GEO-W2738226874': ['ROUTE_SEISMIC'],
    'OA-GEO-W2770840879': ['ROUTE_OCEAN'],
    'OA-GEO-W2946141553': ['ROUTE_ICE', 'ROUTE_CLIMATE'],
    'OA-GEO-W3141646501': ['ROUTE_GEOCHEMISTRY'],
    'OA-GEO-W4315588586': ['ROUTE_SEDIMENT'],
    'OA-GEO-W4387494495': ['ROUTE_EM'],
    'OA-GEO-W7160082619': ['ROUTE_GEOLOGY'],
}

# Source-checked method choices are additional obligations, not discharges.
SOURCE_SPECIFIC_DEPENDENCIES = {
    'OA-GEO-W2120013349': [],
    'OA-GEO-W2529422904': ['APPROX_QUASISTATIC_EM'],
    'OA-GEO-W2732270144': ['INPUT_COUPLING', 'INPUT_CONSTITUTIVE_LAW'],
    'OA-GEO-W2738226874': ['APPROX_ELASTIC_WAVES', 'METHOD_TIME_EVOLUTION'],
    'OA-GEO-W2770840879': ['APPROX_FLUID_HYDROSTATIC',
                           'BRIDGE_MOVING_UPPER_LIMIT', 'BRIDGE_COLUMN_DEPTH_AVERAGE',
                           'METHOD_ALE_AFFINE_COLUMN', 'METHOD_FINITE_ELEMENT',
                           'METHOD_TIME_EVOLUTION', 'INPUT_COMPOSITION'],
    'OA-GEO-W2946141553': ['APPROX_SHALLOW_ICE_SHELF', 'BRIDGE_COLUMN_DEPTH_AVERAGE',
                           'METHOD_TIME_EVOLUTION',
                           'METHOD_UNCERTAINTY_OBSERVATION'],
    'OA-GEO-W3141646501': ['INPUT_CONSTITUTIVE_LAW',
                           'INPUT_REGIME_SCALE'],
    'OA-GEO-W4315588586': ['APPROX_SEDIMENT_TRANSPORT', 'BRIDGE_STEADY_CHANNEL_STRESS',
                           'METHOD_ORIGIN_LINEAR_FIT', 'METHOD_UNCERTAINTY_OBSERVATION'],
    'OA-GEO-W4387494495': ['ROOT_MAXWELL'],
    'OA-GEO-W7160082619': ['BALANCE_LINEAR_MOMENTUM',
                           'BALANCE_ENERGY_ENTROPY',
                           'METHOD_TIME_EVOLUTION'],
}

# Original-page workflow reviews establish scientific eligibility and bounded
# routes, not membership in the ten primary source-checked theory receipts.
SOURCE_REVIEWED_WORKFLOWS = {
    'OA-GEO-W2102148524': {
        'review_path': 'references/OA-GEO-W2102148524/original_workflow_review.json',
        'routes': ['ROUTE_PAIRED_ERROR_NORM_AND_GAUSSIAN_SAMPLING'],
        'dependencies': [],
    },
    'OA-GEO-W2039240409': {
        'review_path': 'references/OA-GEO-W2039240409/original_workflow_review.json',
        'routes': ['ROUTE_PAIRED_ERROR_MAGNITUDE_COMPARISON'],
        'dependencies': [],
    },
    'OA-GEO-W1084865476': {
        'review_path': 'references/OA-GEO-W1084865476/original_workflow_review.json',
        'routes': ['ROUTE_QQE_WATER_SCARCITY'],
        'dependencies': [
            'BALANCE_CLASSICAL_MASS', 'INPUT_DOMAIN_GEOMETRY', 'INPUT_COMPOSITION',
            'INPUT_CONSTITUTIVE_LAW', 'INPUT_INITIAL_CONDITION', 'INPUT_BOUNDARY_CONDITION',
            'INPUT_COUPLING', 'INPUT_REGIME_SCALE', 'INPUT_OBSERVATION_OPERATOR',
            'INPUT_SAMPLING_DEPENDENCE', 'METHOD_TIME_EVOLUTION',
            'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W4387435181': {
        'review_path': 'references/OA-GEO-W4387435181/original_workflow_review.json',
        'routes': ['ROUTE_WEIGHTED_ARITHMETIC_WATER_QUALITY'],
        'dependencies': ['INPUT_CONSTITUTIVE_LAW', 'METHOD_UNCERTAINTY_OBSERVATION'],
        'staged_evidence': True,
    },
    'OA-GEO-W4376866702': {
        'review_path': 'references/OA-GEO-W4376866702/original_workflow_review.json',
        'routes': ['ROUTE_DETRITAL_WASSERSTEIN'],
        'dependencies': [],
    },
    'OA-GEO-W2769752211': {
        'review_path': 'references/OA-GEO-W2769752211/original_workflow_review.json',
        'routes': ['ROUTE_CRPS_ENSEMBLE_ESTIMATION'],
        'dependencies': [],
    },
    'OA-GEO-W2296277783': {
        'review_path': 'references/OA-GEO-W2296277783/original_workflow_review.json',
        'routes': ['ROUTE_ENSEMBLE_FORECAST_POSTPROCESSING'],
        'dependencies': ['BRIDGE_LEFT_CENSORED_REAL_LAW'],
    },
    'OA-GEO-W1907702319': {
        'review_path': 'references/OA-GEO-W1907702319/original_workflow_review_with_gev_return_levels.json',
        'routes': ['ROUTE_PRECIPITATION_QUANTILE_DELTA_MAPPING'],
        'dependencies': [],
    },
    'OA-GEO-W2597689547': {
        'review_path': 'references/OA-GEO-W2597689547/original_workflow_review.json',
        'routes': ['ROUTE_MULTIVARIATE_CLIMATE_QUANTILE_MAPPING'],
        'dependencies': [],
    },
    'OA-GEO-W2131052750': {
        'review_path': 'references/OA-GEO-W2131052750/original_workflow_review.json',
        'routes': ['ROUTE_DAILY_TEMPERATURE_RANGE_BIAS_CORRECTION'],
        'dependencies': [],
    },
    'OA-GEO-W1951366072': {
        'review_path': 'references/OA-GEO-W1951366072/original_workflow_review_with_preprocessing.json',
        'routes': ['ROUTE_CSGD_PRECIPITATION_POSTPROCESSING'],
        'dependencies': [],
        'staged_evidence': True,
    },
    'OA-GEO-W1976805477': {
        'review_path': 'references/OA-GEO-W1976805477/original_workflow_review.json',
        'routes': ['ROUTE_VARIOGRAM_FORECAST_VERIFICATION'],
        'dependencies': [],
    },
    'OA-GEO-W4400193469': {
        'review_path': 'references/OA-GEO-W4400193469/original_workflow_review.json',
        'routes': ['ROUTE_MULTIVARIATE_PROPER_SCORING'],
        'dependencies': [],
    },
    'OA-GEO-W2180039777': {
        'review_path': 'references/OA-GEO-W2180039777/original_workflow_review.json',
        'routes': ['ROUTE_BINARY_FORECAST_SKILL'],
        'dependencies': [],
    },
    'OA-GEO-W4408298953': {
        'review_path': 'references/OA-GEO-W4408298953/original_workflow_review.json',
        'routes': ['ROUTE_HISTORICAL_RUNOFF_SCORE_COMPARISON'],
        'dependencies': ['METHOD_CITATION_HISTORY_REPLAY'],
    },
    'OA-GEO-W2147746661': {
        'review_path': 'references/OA-GEO-W2147746661/original_workflow_review.json',
        'routes': ['ROUTE_HYDROGRAPH_SCORE_SENSITIVITY'],
        'dependencies': [],
    },
    'OA-GEO-W1586733597': {
        'review_path': 'references/OA-GEO-W1586733597/original_workflow_review_with_topographic_moment.json',
        'routes': ['ROUTE_FUSE_SOIL_MODEL'],
        'dependencies': ['INPUT_SAMPLING_DEPENDENCE'],
    },
    'OA-GEO-W2908766529': {
        'review_path': 'references/OA-GEO-W2908766529/original_workflow_review_with_topographic_moment.json',
        'routes': ['ROUTE_FUSE_DAILY_PEAK_BENCHMARK'],
        'dependencies': ['INPUT_SAMPLING_DEPENDENCE'],
    },
    'OA-GEO-W2138763184': {
        'review_path': 'references/OA-GEO-W2138763184/original_workflow_review.json',
        'routes': ['ROUTE_RUNOFF_EFFICIENCY_DECOMPOSITION'],
        'dependencies': ['METHOD_HBV_DISTRIBUTED_CALIBRATION', 'METHOD_HYMOD_RUNOFF_REPLAY'],
    },
    'OA-GEO-W2887111760': {
        'review_path': 'references/OA-GEO-W2887111760/original_workflow_review.json',
        'routes': ['ROUTE_HEATWAVE_SOFTWARE'],
        'dependencies': [],
    },
    'OA-GEO-W2806387338': {
        'review_path': 'references/OA-GEO-W2806387338/original_workflow_review.json',
        'routes': ['ROUTE_TRANSFORMED_DISCHARGE_EFFICIENCY'],
        'dependencies': ['METHOD_GR4J_CATCHMENT_REPLAY'],
    },
    'OA-GEO-W4285794683': {
        'review_path': 'references/OA-GEO-W4285794683/original_workflow_review_with_residual_scale_and_doi.json',
        'routes': ['ROUTE_ERROR_LIKELIHOOD_RANKING'],
        'dependencies': [],
    },
    'OA-GEO-W4321170165': {
        'review_path': 'references/OA-GEO-W4321170165/original_workflow_review.json',
        'routes': ['ROUTE_PAIRED_ERROR_ATTRIBUTION'],
        'dependencies': [],
    },
    'OA-GEO-W7124287498': {
        'review_path': 'references/OA-GEO-W7124287498/original_workflow_review.json',
        'routes': ['ROUTE_OUTGASSING_RECOIL_INFERENCE'],
        'dependencies': [],
    },
    'OA-GEO-W2230443456': {
        'review_path': 'references/OA-GEO-W2230443456/original_workflow_review.json',
        'routes': ['ROUTE_OBSERVED_THRESHOLD_EVENTS'],
        'dependencies': ['INPUT_SAMPLING_DEPENDENCE', 'BRIDGE_NORMALIZED_DEPARTURE',
                         'BRIDGE_EMPIRICAL_QUANTILE', 'BRIDGE_FINITE_VARIABILITY',
                         'METHOD_WEIGHTED_CATEGORY_AREA'],
    },
    'OA-GEO-W2804828516': {
        'review_path': 'references/OA-GEO-W2804828516/original_workflow_review.json',
        'routes': ['ROUTE_OBSERVED_THRESHOLD_EVENTS'],
        'dependencies': ['BRIDGE_NORMALIZED_DEPARTURE', 'METHOD_UNCERTAINTY_OBSERVATION',
                         'BRIDGE_EMPIRICAL_QUANTILE', 'METHOD_WEIGHTED_CATEGORY_AREA',
                         'METHOD_CENTERED_LINEAR_TREND'],
    },
    'OA-GEO-W2954648193': {
        'review_path': 'references/OA-GEO-W2954648193/original_workflow_review.json',
        'routes': ['ROUTE_MODEL_EVALUATION'],
        'dependencies': ['INPUT_SAMPLING_DEPENDENCE'],
    },
    'OA-GEO-W4387438121': {
        'review_path': 'references/OA-GEO-W4387438121/publisher_version_gaussian_workflow_review.json',
        'routes': ['ROUTE_AFFINE_NOISE_EFFICIENCY'],
        'dependencies': [],
    },
    'OA-GEO-W4389145263': {
        'review_path': 'references/OA-GEO-W4389145263/original_workflow_review.json',
        'routes': ['ROUTE_OCEAN', 'ROUTE_ICE', 'ROUTE_GEOCHEMISTRY'],
        'dependencies': [
            'INPUT_INITIAL_CONDITION', 'INPUT_BOUNDARY_CONDITION',
            'INPUT_COUPLING', 'INPUT_REGIME_SCALE', 'METHOD_INTEGER_SUBCYCLING',
            'METHOD_TIME_EVOLUTION', 'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W1981679261': {
        'review_path': 'references/OA-GEO-W1981679261/original_workflow_review.json',
        'routes': ['ROUTE_HYDROLOGY'],
        'dependencies': [
            'BALANCE_ENERGY_ENTROPY', 'INPUT_CONSTITUTIVE_LAW',
            'INPUT_INITIAL_CONDITION', 'INPUT_COUPLING', 'INPUT_REGIME_SCALE',
            'METHOD_TIME_EVOLUTION'],
    },
    'OA-GEO-W2127901650': {
        'review_path': 'references/OA-GEO-W2127901650/original_workflow_review.json',
        'routes': ['ROUTE_HYDROLOGY'],
        'dependencies': [
            'BALANCE_CLASSICAL_MASS', 'INPUT_CONSTITUTIVE_LAW',
            'INPUT_INITIAL_CONDITION', 'INPUT_COUPLING', 'INPUT_REGIME_SCALE',
            'METHOD_TIME_EVOLUTION', 'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W2129185582': {
        'review_path': 'references/OA-GEO-W2129185582/original_workflow_review.json',
        'routes': ['ROUTE_PLANETARY'],
        'dependencies': [
            'INPUT_CONSTITUTIVE_LAW', 'INPUT_INITIAL_CONDITION',
            'INPUT_BOUNDARY_CONDITION', 'INPUT_COUPLING', 'INPUT_REGIME_SCALE',
            'METHOD_TIME_EVOLUTION', 'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W2272862949': {
        'review_path': 'references/OA-GEO-W2272862949/original_workflow_review.json',
        'routes': ['ROUTE_POLLUTION'],
        'dependencies': [
            'BALANCE_CLASSICAL_MASS', 'BALANCE_ENERGY_ENTROPY',
            'INPUT_CONSTITUTIVE_LAW', 'INPUT_INITIAL_CONDITION',
            'INPUT_COUPLING', 'INPUT_REGIME_SCALE', 'METHOD_TIME_EVOLUTION',
            'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W2032614544': {
        'review_path': 'references/OA-GEO-W2032614544/original_workflow_review.json',
        'routes': ['ROUTE_POLLUTION'],
        'dependencies': [
            'BALANCE_CLASSICAL_MASS', 'INPUT_CONSTITUTIVE_LAW',
            'INPUT_COUPLING', 'INPUT_REGIME_SCALE',
            'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W4225152696': {
        'review_path': 'references/OA-GEO-W4225152696/original_workflow_review.json',
        'routes': ['ROUTE_SOIL'],
        'dependencies': ['INPUT_CONSTITUTIVE_LAW', 'INPUT_REGIME_SCALE'],
    },
    'OA-GEO-W2089487061': {
        'review_path': 'references/OA-GEO-W2089487061/original_workflow_review.json',
        'routes': ['ROUTE_GEOCHEMISTRY'],
        'dependencies': [
            'INPUT_CONSTITUTIVE_LAW', 'INPUT_DOMAIN_GEOMETRY',
            'INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE',
            'INPUT_COUPLING', 'INPUT_SAMPLING_DEPENDENCE',
            'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W4319596298': {
        'review_path': 'references/OA-GEO-W4319596298/original_workflow_review.json',
        'routes': ['ROUTE_SOIL'],
        'dependencies': [
            'INPUT_CONSTITUTIVE_LAW', 'INPUT_REGIME_SCALE',
            'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W3176554301': {
        'review_path': 'references/OA-GEO-W3176554301/original_workflow_review.json',
        'routes': ['ROUTE_SOIL'],
        'dependencies': [
            'INPUT_CONSTITUTIVE_LAW',
            'INPUT_OBSERVATION_OPERATOR',
            'INPUT_SAMPLING_DEPENDENCE',
            'INPUT_REGIME_SCALE',
            'INPUT_COUPLING',
            'BRIDGE_COLUMN_DEPTH_AVERAGE',
            'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W2914849477': {
        'review_path': 'references/OA-GEO-W2914849477/original_workflow_review.json',
        'routes': ['ROUTE_SEDIMENT'],
        'dependencies': [
            'INPUT_DOMAIN_GEOMETRY', 'INPUT_OBSERVATION_OPERATOR',
            'INPUT_SAMPLING_DEPENDENCE', 'INPUT_COUPLING',
            'BRIDGE_FINITE_VARIABILITY', 'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W4221017648': {
        'review_path': 'references/OA-GEO-W4221017648/original_workflow_review.json',
        'routes': ['ROUTE_EM', 'ROUTE_PLANETARY'],
        'dependencies': [
            'INPUT_CONSTITUTIVE_LAW', 'INPUT_INITIAL_CONDITION',
            'INPUT_COUPLING', 'INPUT_REGIME_SCALE', 'METHOD_TIME_EVOLUTION',
            'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W1018198118': {
        'review_path': 'references/OA-GEO-W1018198118/original_workflow_review.json',
        'routes': ['ROUTE_HYDROLOGY', 'ROUTE_SEDIMENT'],
        'dependencies': [
            'BALANCE_CLASSICAL_MASS', 'INPUT_CONSTITUTIVE_LAW',
            'INPUT_COUPLING', 'INPUT_REGIME_SCALE',
            'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W4387234418': {
        'review_path': 'references/OA-GEO-W4387234418/original_workflow_review.json',
        'routes': ['ROUTE_GEOCHEMISTRY'],
        'dependencies': [
            'BALANCE_ENERGY_ENTROPY', 'INPUT_CONSTITUTIVE_LAW',
            'INPUT_COUPLING', 'INPUT_REGIME_SCALE',
            'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W2131008958': {
        'review_path': 'references/OA-GEO-W2131008958/original_workflow_review.json',
        'routes': ['ROUTE_PLANETARY', 'ROUTE_OBSERVED_THRESHOLD_EVENTS'],
        'dependencies': [
            'INPUT_CONSTITUTIVE_LAW', 'INPUT_COUPLING', 'INPUT_REGIME_SCALE',
            'INPUT_OBSERVATION_OPERATOR', 'INPUT_SAMPLING_DEPENDENCE',
            'BRIDGE_POSITIVE_LOG_RESIDUAL', 'BRIDGE_FINITE_VARIABILITY',
            'METHOD_THRESHOLD_EVENTS', 'METHOD_CENTERED_LINEAR_TREND',
            'METHOD_PAIRED_LEAST_SQUARES', 'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W2265337872': {
        'review_path': 'references/OA-GEO-W2265337872/original_workflow_review.json',
        'routes': ['ROUTE_HYDROLOGY'],
        'dependencies': [
            'INPUT_CONSTITUTIVE_LAW', 'INPUT_OBSERVATION_OPERATOR',
            'INPUT_COUPLING', 'INPUT_REGIME_SCALE', 'INPUT_SAMPLING_DEPENDENCE',
            'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W4214824100': {
        'review_path': 'references/OA-GEO-W4214824100/original_workflow_review.json',
        'routes': ['ROUTE_POLLUTION'],
        'dependencies': [
            'BALANCE_CLASSICAL_MASS', 'INPUT_CONSTITUTIVE_LAW',
            'INPUT_COUPLING', 'INPUT_REGIME_SCALE',
            'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W2343567034': {
        'review_path': 'references/OA-GEO-W2343567034/original_workflow_review.json',
        'routes': ['ROUTE_HYDROLOGY'],
        'dependencies': [
            'METHOD_MULTIPLE_WAVELET_COHERENCE',
            'INPUT_DOMAIN_GEOMETRY', 'INPUT_CONSTITUTIVE_LAW', 'INPUT_COUPLING',
            'INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE',
            'INPUT_SAMPLING_DEPENDENCE', 'BRIDGE_AUTOREGRESSIVE_MOMENTS',
            'BRIDGE_AUTOREGRESSIVE_COVARIANCE', 'BRIDGE_EMPIRICAL_QUANTILE',
            'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W3173464304': {
        'review_path': 'references/OA-GEO-W3173464304/original_workflow_review.json',
        'routes': ['ROUTE_GEOLOGY', 'ROUTE_GILGEL_ABAY_MORPHOMETRY'],
        'dependencies': [
            'INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE',
            'INPUT_SAMPLING_DEPENDENCE', 'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W2153985013': {
        'review_path': 'references/OA-GEO-W2153985013/original_workflow_review.json',
        'routes': ['ROUTE_PLANETARY'],
        'dependencies': [
            'INPUT_CONSTITUTIVE_LAW', 'INPUT_INITIAL_CONDITION',
            'INPUT_BOUNDARY_CONDITION', 'INPUT_COUPLING', 'INPUT_REGIME_SCALE',
            'INPUT_OBSERVATION_OPERATOR', 'INPUT_SAMPLING_DEPENDENCE',
            'METHOD_TIME_EVOLUTION', 'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W3001225883': {
        'review_path': 'references/OA-GEO-W3001225883/original_workflow_review.json',
        'routes': ['ROUTE_GEOLOGY', 'ROUTE_YARRABUBBA_DISCORDANCE'],
        'dependencies': [
            'INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE',
            'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W2620757719': {
        'review_path': 'references/OA-GEO-W2620757719/original_workflow_review.json',
        'routes': ['ROUTE_GEHRUNG_OCCUPANCY_DURATIONS'],
        'dependencies': [
            'INPUT_CONSTITUTIVE_LAW', 'INPUT_OBSERVATION_OPERATOR',
            'INPUT_REGIME_SCALE', 'INPUT_SAMPLING_DEPENDENCE',
            'METHOD_TIME_EVOLUTION', 'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W4399539013': {
        'review_path': 'references/OA-GEO-W4399539013/original_workflow_review.json',
        'routes': ['ROUTE_SEISMIC', 'ROUTE_GEOLOGY', 'ROUTE_SUSILO2024_MICROTREMOR'],
        'dependencies': [
            'INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE',
            'INPUT_COUPLING', 'INPUT_SAMPLING_DEPENDENCE',
            'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W2603766597': {
        'review_path': 'references/OA-GEO-W2603766597/original_workflow_review.json',
        'routes': ['ROUTE_WFE_INDICATOR_ALGEBRA_AND_FOOTPRINT_AGGREGATION'],
        'dependencies': [
            'INPUT_DOMAIN_GEOMETRY', 'INPUT_CONSTITUTIVE_LAW',
            'INPUT_REGIME_SCALE', 'INPUT_OBSERVATION_OPERATOR',
            'INPUT_SAMPLING_DEPENDENCE', 'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W2424453843': {
        'review_path': 'references/OA-GEO-W2424453843/original_workflow_review.json',
        'routes': ['ROUTE_GEOCHEMISTRY', 'ROUTE_GEOLOGY'],
        'dependencies': [
            'INPUT_COMPOSITION', 'INPUT_CONSTITUTIVE_LAW', 'INPUT_DOMAIN_GEOMETRY',
            'INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE',
            'INPUT_SAMPLING_DEPENDENCE', 'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W2585039702': {
        'review_path': 'source_reviews/OA-GEO-W2585039702.json',
        'routes': ['ROUTE_INVERSE_METHOD'],
        'dependencies': [
            'INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE',
            'INPUT_DOMAIN_GEOMETRY', 'INPUT_COMPOSITION', 'INPUT_CONSTITUTIVE_LAW',
            'INPUT_INITIAL_CONDITION', 'INPUT_COUPLING', 'INPUT_SAMPLING_DEPENDENCE',
            'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'AI284': {
        'review_path': 'source_reviews/original_page/AI284_2026-12-11.normalized.json',
        'routes': ['ROUTE_PALEONTOLOGY', 'ROUTE_ECOLOGY'],
        'dependencies': [
            'INPUT_DOMAIN_GEOMETRY', 'INPUT_OBSERVATION_OPERATOR',
            'INPUT_BIOLOGICAL_MECHANISM', 'INPUT_REGIME_SCALE',
            'INPUT_SAMPLING_DEPENDENCE', 'INPUT_COMPOSITION', 'INPUT_COUPLING',
            'INPUT_INITIAL_CONDITION', 'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W1527223577': {
        'review_path': 'references/OA-GEO-W1527223577/original_workflow_review.json',
        'routes': ['ROUTE_INVERSE_METHOD'],
        'dependencies': [
            'INPUT_DOMAIN_GEOMETRY', 'INPUT_COMPOSITION', 'INPUT_CONSTITUTIVE_LAW',
            'INPUT_INITIAL_CONDITION', 'INPUT_COUPLING',
            'INPUT_SAMPLING_DEPENDENCE', 'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W2133144388': {
        'review_path': 'references/OA-GEO-W2133144388/original_workflow_review.json',
        'routes': ['ROUTE_PLANETARY', 'ROUTE_INVERSE_METHOD'],
        'dependencies': [
            'BALANCE_LINEAR_MOMENTUM', 'INPUT_DOMAIN_GEOMETRY',
            'INPUT_COMPOSITION', 'INPUT_CONSTITUTIVE_LAW',
            'INPUT_INITIAL_CONDITION', 'INPUT_COUPLING', 'INPUT_REGIME_SCALE',
            'INPUT_OBSERVATION_OPERATOR', 'INPUT_SAMPLING_DEPENDENCE',
            'METHOD_PAIRED_LEAST_SQUARES', 'METHOD_UNCERTAINTY_OBSERVATION'],
    },
    'OA-GEO-W2127403333': {
        'review_path': 'references/OA-GEO-W2127403333/original_workflow_review.json',
        'routes': ['ROUTE_HYDROLOGY', 'ROUTE_MODEL_EVALUATION'],
        'dependencies': [
            'BALANCE_ENERGY_ENTROPY', 'INPUT_COMPOSITION',
            'INPUT_CONSTITUTIVE_LAW', 'INPUT_INITIAL_CONDITION',
            'INPUT_BOUNDARY_CONDITION', 'INPUT_COUPLING', 'INPUT_REGIME_SCALE',
            'INPUT_OBSERVATION_OPERATOR', 'INPUT_SAMPLING_DEPENDENCE',
            'METHOD_TIME_EVOLUTION', 'METHOD_FINITE_PAIRED_RMSE',
            'METHOD_PAIRED_FORECAST_EFFICIENCY', 'METHOD_UNCERTAINTY_OBSERVATION'],
    },
}

# Additive source-anchored proof evidence lives with the corpus, not in Git.
# These receipts supplement the immutable primary source-theory receipts.
SOURCE_PROOF_ADDENDA = {
    'OA-GEO-W2102148524': [
        'references/OA-GEO-W2102148524/error_norm_and_sampling_addendum.json'],
    'OA-GEO-W2039240409': [
        'references/OA-GEO-W2039240409/paired_error_theory_addendum.json'],
    'OA-GEO-W1084865476': [
        'proof_evidence/liu_2016_water_scarcity_2026-12-10/liu2016_water_scarcity_addendum.json'],
    'OA-GEO-W2343567034': [
        'references/OA-GEO-W2343567034/multiple_wavelet_coherence_addendum.json'],
    'OA-GEO-W4214824100': [
        'references/OA-GEO-W4214824100/graphene_oxide_adsorption_diagnostics_addendum.json'],
    'OA-GEO-W4387435181': [
        'references/OA-GEO-W4387435181/weighted_arithmetic_water_quality_addendum.json'],
    'OA-GEO-W4376866702': [
        'references/OA-GEO-W4376866702/detrital_wasserstein_addendum.json'],
    'OA-GEO-W2769752211': [
        'references/OA-GEO-W2769752211/crps_estimator_theory_addendum.json',
        'references/OA-GEO-W2769752211/crps_quantile_protocol_addendum.json',
        'references/OA-GEO-W2769752211/crps_normal_reference_rounding_addendum.json',
        'references/OA-GEO-W2769752211/crps_tied_quantile_reconstruction_addendum.json',
        'references/OA-GEO-W2769752211/crps_gaussian_mixture_reference_addendum.json',
        'references/OA-GEO-W2769752211/crps_regular_tail_addendum.json',
        'references/OA-GEO-W2769752211/crps_lognormal_reference_addendum.json',
        'references/OA-GEO-W2769752211/crps_lognormal_degenerate_addendum.json',
        'references/OA-GEO-W2769752211/crps_truncated_normal_reference_addendum.json',
        'references/OA-GEO-W2769752211/crps_squared_truncated_normal_reference_addendum.json',
        'references/OA-GEO-W2769752211/crps_generalized_pareto_reference_addendum.json',
        'references/OA-GEO-W2769752211/crps_beta_reference_current_beta_law_addendum.json',
        'references/OA-GEO-W2769752211/crps_gamma_density_moment_reference_addendum.json',
        'references/OA-GEO-W2769752211/crps_generalized_extreme_value_reference_addendum.json',
        'references/OA-GEO-W2769752211/crps_gumbel_reference_addendum.json'],
    'OA-GEO-W2296277783': [
        'references/OA-GEO-W2296277783/beta_crps_current_beta_law_addendum.json',
        'references/OA-GEO-W2296277783/forest_quantiles_addendum.json',
        'references/OA-GEO-W2296277783/gamma_density_reference_addendum.json',
        'references/OA-GEO-W2296277783/fair_crps_addendum.json',
        'references/OA-GEO-W2296277783/rank_diagnostics_addendum.json',
        'references/OA-GEO-W2296277783/logistic_crps_addendum.json',
        'references/OA-GEO-W2296277783/taillardat2016_appendix_bj_addendum.json',
        'references/OA-GEO-W2296277783/taillardat2016_appendix_bh_addendum.json',
        'references/OA-GEO-W2296277783/taillardat2016_appendix_bk_law_addendum.json',
        'references/OA-GEO-W2296277783/taillardat2016_appendix_bk_dilog_addendum.json',
        'references/OA-GEO-W2296277783/taillardat2016_appendix_bk_crps_addendum.json',
        'references/OA-GEO-W2296277783/taillardat2016_appendix_bk_tail_addendum.json',
        'references/OA-GEO-W2296277783/taillardat2016_appendix_bi_analytic_bridges_addendum.json',
        'references/OA-GEO-W2296277783/taillardat2016_appendix_bi_hypergeometric_addendum.json',
        'references/OA-GEO-W2296277783/taillardat2016_appendix_bi_unconditional_registration_addendum.json',
        'references/OA-GEO-W2769752211/cited_grimit_uw_tr493/circular_crps_addendum.json'],
    'OA-GEO-W1907702319': [
        'references/OA-GEO-W1907702319/quantile_delta_with_gev_return_levels_addendum.json',
        'references/OA-GEO-W1907702319/gev_return_levels_addendum.json'],
    'OA-GEO-W2597689547': [
        'references/OA-GEO-W2597689547/multivariate_rank_restoration_addendum.json'],
    'OA-GEO-W2131052750': [
        'references/OA-GEO-W2131052750/coupled_temperature_quantile_mapping_addendum.json'],
    'OA-GEO-W1951366072': [
        'references/OA-GEO-W1951366072/censored_gamma_distribution_verified_addendum.json',
        'references/OA-GEO-W1951366072/censored_gamma_closed_score_addendum.json',
        'references/OA-GEO-W1951366072/censored_gamma_distribution_preprocessing_addendum.json',
        'references/OA-GEO-W1951366072/censored_gamma_score_preprocessing_addendum.json',
        'references/OA-GEO-W1951366072/neighborhood_predictors_preprocessing_addendum.json',
        'references/OA-GEO-W1951366072/precipitation_regression_preprocessing_addendum.json',
        'references/OA-GEO-W1951366072/quantile_mapping_addendum.json',
        'references/OA-GEO-W1951366072/preprocessed_score_addendum.json',
        'references/OA-GEO-W1951366072/figure_configuration_addendum.json'],
    'OA-GEO-W1976805477': [
        'references/OA-GEO-W1976805477/variogram_propriety_addendum.json',
        'references/OA-GEO-W1976805477/ensemble_sampling_and_rank_addendum.json',
        'references/OA-GEO-W1976805477/poisson_shot_noise_addendum.json',
        'references/OA-GEO-W1976805477/comparison_scores_addendum.json',
        'references/OA-GEO-W1976805477/energy_strict_propriety_addendum.json',
        'references/OA-GEO-W1976805477/gaussian_variogram_theory_addendum.json',
        'references/OA-GEO-W1976805477/gaussian_shifted_moments_and_pair_weights_addendum.json',
        'references/OA-GEO-W1976805477/gaussian_variogram_truncation_addendum.json'],
    'OA-GEO-W4400193469': [
        'references/OA-GEO-W4400193469/proper_score_composition_addendum.json',
        'references/OA-GEO-W4400193469/gaussian_patch_mean_code_addendum.json',
        'references/OA-GEO-W4400193469/comparison_scores_addendum.json',
        'references/OA-GEO-W4400193469/energy_strict_propriety_addendum.json'],
    'OA-GEO-W2180039777': [
        'references/OA-GEO-W2180039777/binary_odds_ratio_roc_addendum.json'],
    'OA-GEO-W4408298953': [
        'references/OA-GEO-W4408298953/seasonal_regression_efficiency_addendum.json'],
    'OA-GEO-W2147746661': [
        'references/OA-GEO-W2147746661/hydrograph_score_sensitivity_addendum.json'],
    'OA-GEO-W1586733597': [
        'references/OA-GEO-W1586733597/fuse_storage_evaporation_with_gamma_routing_current_topographic_addendum.json',
        'references/OA-GEO-W1586733597/gamma_routing_current_topographic_addendum.json',
        'references/OA-GEO-W1586733597/topographic_moment_addendum.json'],
    'OA-GEO-W2908766529': [
        'references/OA-GEO-W2908766529/fuse_benchmark_diagnostics_with_gamma_routing_current_topographic_addendum.json',
        'references/OA-GEO-W2908766529/gamma_routing_current_topographic_addendum.json',
        'references/OA-GEO-W2908766529/topographic_moment_addendum.json'],
    'OA-GEO-W2131008958': [
        'references/OA-GEO-W2131008958/planetary_ionospheric_storm_index_addendum.json'],
    'OA-GEO-W2265337872': [
        'references/OA-GEO-W2265337872/storm_hysteresis_index_addendum.json'],
    'OA-GEO-W2138763184': [
        'references/OA-GEO-W2138763184/efficiency_decomposition_addendum.json',
        'references/OA-GEO-W2138763184/gaussian_regression_addendum.json'],
    'OA-GEO-W2887111760': [
        'references/OA-GEO-W2887111760/archived_release_and_reference_discrepancies.json'],
    'OA-GEO-W3176554301': [
        'references/OA-GEO-W3176554301/deep_soil_inventory_equations_addendum.json',
        'references/OA-GEO-W3176554301/deep_soil_total_carbon_addendum.json',
        'references/OA-GEO-W3176554301/deep_soil_displayed_discrepancies_addendum.json'],
    'OA-GEO-W2806387338': [
        'references/OA-GEO-W2806387338/transformed_discharge_efficiency_addendum.json'],
    'OA-GEO-W4285794683': [
        'references/OA-GEO-W4285794683/error_likelihood_with_version_bound_residual_scale_addendum.json',
        'references/OA-GEO-W4285794683/residual_distribution_and_mad_version_bound_addendum.json'],
    'OA-GEO-W4321170165': [
        'references/OA-GEO-W4321170165/mae_publication_replay.json'],
    'OA-GEO-W4315588586': [
        'references/OA-GEO-W4315588586/flume_stress_and_figure_seven_addendum.json'],
    'OA-GEO-W7124287498': [
        'references/OA-GEO-W7124287498/forbes_butler_outgassing_proof.json',
        'references/OA-GEO-W7124287498/forbes_butler_cited_rate_replay.json'],
    'OA-GEO-W2230443456': [
        'references/OA-GEO-W2230443456/event_detector_addendum.json',
        'references/OA-GEO-W2230443456/climatology_replay_addendum.json',
        'references/OA-GEO-W2230443456/table_two_metric_addendum.json',
        'references/OA-GEO-W2230443456/table_two_variability_addendum.json',
        'references/OA-GEO-W2230443456/table_two_spatial_extent_addendum.json'],
    'OA-GEO-W2804828516': [
        'references/OA-GEO-W2804828516/threshold_categories_addendum.json',
        'references/OA-GEO-W2804828516/archival_r_normalization_addendum.json',
        'references/OA-GEO-W2804828516/figure_five_area_trend_addendum.json'],
    'OA-GEO-W2954648193': [
        'references/OA-GEO-W2954648193/efficiency_theory_and_execution_status_addendum.json',
        'references/OA-GEO-W2954648193/offsets_and_camels_addendum.json',
        'references/OA-GEO-W2954648193/appendix_a_and_supplement_addendum.json',
        'references/OA-GEO-W2954648193/complete_theory_execution_findings_addendum.json'],
    'OA-GEO-W4387438121': [
        'references/OA-GEO-W4387438121/efficiency_theory_addendum.json',
        'references/OA-GEO-W4387438121/gaussian_signal_processing_addendum.json'],
    'OA-GEO-W1981679261': [
        'references/OA-GEO-W1981679261/air2water_reduction_addendum.json',
        'references/OA-GEO-W1981679261/air2water_constant_solution_addendum.json',
        'references/OA-GEO-W1981679261/air2water_regime_bounds_addendum.json'],
    'OA-GEO-W2127901650': [
        'references/OA-GEO-W2127901650/muskingum_cunge_mass_balance_addendum.json',
        'references/OA-GEO-W2127901650/muskingum_cunge_coefficients_addendum.json',
        'references/OA-GEO-W2127901650/muskingum_cunge_corrected_balance_addendum.json'],
    'OA-GEO-W2129185582': [
        'references/OA-GEO-W2129185582/radial_diffusion_empirical_lifetime_addendum.json'],
    'OA-GEO-W2272862949': [
        'references/OA-GEO-W2272862949/guava_congo_red_kinetics_addendum.json',
        'references/OA-GEO-W2272862949/guava_congo_red_closure_consequences_addendum.json'],
    'OA-GEO-W2032614544': [
        'references/OA-GEO-W2032614544/adsorption_isotherm_algebra_addendum.json',
        'references/OA-GEO-W2032614544/source_defined_r_squared_addendum.json',
        'references/OA-GEO-W2032614544/adsorption_capacity_comparisons_addendum.json'],
    'OA-GEO-W4389145263': [
        'references/OA-GEO-W4389145263/barotropic_subcycling_addendum.json'],
    'OA-GEO-W4319596298': [
        'references/OA-GEO-W4319596298/soil_mass_correction_addendum.json',
        'references/OA-GEO-W4319596298/soil_depth_profile_addendum.json'],
    'OA-GEO-W4221017648': [
        'references/OA-GEO-W4221017648/geomagnetic_storm_balance_addendum.json',
        'references/OA-GEO-W4221017648/geomagnetic_storm_closure_addendum.json',
        'references/OA-GEO-W4221017648/geomagnetic_storm_table_addendum.json',
        'references/OA-GEO-W4221017648/geomagnetic_storm_sensitivity_addendum.json',
        'references/OA-GEO-W4221017648/geomagnetic_storm_pressure_sensitivity_addendum.json'],
    'OA-GEO-W1018198118': [
        'references/OA-GEO-W1018198118/yangtze_reservoir_storage_addendum.json',
        'references/OA-GEO-W1018198118/yangtze_reservoir_storage_convexity_addendum.json',
        'references/OA-GEO-W1018198118/yangtze_sediment_budget_addendum.json',
        'references/OA-GEO-W1018198118/yangtze_sediment_monotonicity_addendum.json'],
    'OA-GEO-W4387234418': [
        'references/OA-GEO-W4387234418/dual_site_langmuir_coverage_addendum.json',
        'references/OA-GEO-W4387234418/dual_site_isosteric_derivative_addendum.json',
        'references/OA-GEO-W4387234418/dual_site_arrhenius_limits_addendum.json',
        'references/OA-GEO-W4387234418/dual_site_temperature_direction_addendum.json',
        'references/OA-GEO-W4387234418/dual_site_thermodynamic_reductions_addendum.json'],
    'OA-GEO-W2529422904': [
        'references/OA-GEO-W2529422904/simpeg_maxwell_uniqueness_addendum.json',
        'references/OA-GEO-W2529422904/simpeg_diagonal_uniqueness_addendum.json'],
    'OA-GEO-W2738226874': [
        'references/OA-GEO-W2738226874/openswpc_field_to_box_addendum.json',
        'references/OA-GEO-W2738226874/openswpc_eq5_elastic_decomposition_addendum.json',
        'references/OA-GEO-W2738226874/openswpc_eq6_memory_cn_addendum.json'],
    'OA-GEO-W2732270144': [
        'references/OA-GEO-W2732270144/pico_A8_error_bound_addendum.json'],
    'OA-GEO-W2770840879': [
        'references/OA-GEO-W2770840879/thetis_moving_surface_addendum.json',
        'references/OA-GEO-W2770840879/thetis_mode_coupling_addendum.json',
        'references/OA-GEO-W2770840879/thetis_ale_column_addendum.json',
        'references/OA-GEO-W2770840879/thetis_baroclinic_sign_addendum.json'],
    'OA-GEO-W2946141553': [
        'references/OA-GEO-W2946141553/ua_moving_bounds_addendum.json',
        'references/OA-GEO-W2946141553/ua_depth_mean_flux_addendum.json'],
    'OA-GEO-W2914849477': [
        'references/OA-GEO-W2914849477/high_curvature_meandering_addendum.json'],
    'OA-GEO-W4225152696': [
        'references/OA-GEO-W4225152696/soil_grain_scale_closure_addendum.json',
        'references/OA-GEO-W4225152696/soil_conservative_mixing_addendum.json',
        'references/OA-GEO-W4225152696/soil_equation_eight_discrepancy_addendum.json'],
    'OA-GEO-W2089487061': [
        'references/OA-GEO-W2089487061/soil_phosphorus_saturation_addendum.json'],
    'OA-GEO-W3173464304': [
        'references/OA-GEO-W3173464304/morphometric_ratios_registration_addendum.json',
        'references/OA-GEO-W3173464304/gilgel_abay_morphometry_registration_addendum.json'],
    'OA-GEO-W3001225883': [
        'references/OA-GEO-W3001225883/percentage_discordance_registration_addendum.json',
        'references/OA-GEO-W3001225883/yarrabubba_discordance_registration_addendum.json'],
    'OA-GEO-W4399539013': [
        'references/OA-GEO-W4399539013/microtremor_hvsr_reusable_registration_addendum.json',
        'references/OA-GEO-W4399539013/susilo2024_microtremor_registration_addendum.json'],
    'OA-GEO-W2620757719': [
        'references/OA-GEO-W2620757719/occupancy_durations_registration_addendum.json',
        'references/OA-GEO-W2620757719/gehrung2017_occupancy_durations_registration_addendum.json'],
    'OA-GEO-W2603766597': [
        'references/OA-GEO-W2603766597/el_gafy2017_nexus_indicators_registration_addendum.json',
        'references/OA-GEO-W2603766597/el_gafy2017_footprint_accounting_registration_addendum.json'],
}

WORKFLOW_EXCLUSIONS = {
    'OA-GEO-W3119249089':
        'references/OA-GEO-W3119249089/proof_workflow_exclusion.json',
    'NBS-IUCN-STANDARD-2025':
        'references/NBS-IUCN-STANDARD-2025/proof_workflow_exclusion.json',
    'SEQ-GC025-GEOSDATA':
        'references/SEQ-GC025-GEOSDATA/proof_workflow_exclusion.json',
    'OA-GEO-W978601029':
        'references/OA-GEO-W978601029/proof_workflow_exclusion.json',
    'OA-GEO-W1572665370':
        'references/OA-GEO-W1572665370/proof_workflow_exclusion.json',
}

SHARED_PROOF_RECEIPTS = {
    'METHOD_MULTIPLE_WAVELET_COHERENCE': ['proof_evidence/shared/multiple_wavelet_coherence.json'],
    'METHOD_PROPER_SCORE_COMPOSITION': ['proof_evidence/shared/proper_score_composition.json'],
    'BRIDGE_SQUARED_FEATURE_SCORE': ['proof_evidence/shared/squared_feature_score.json'],
    'METHOD_VARIOGRAM_SCORE': ['proof_evidence/shared/variogram_score.json'],
    'BRIDGE_FINITE_ENSEMBLE_RISK': ['proof_evidence/shared/finite_ensemble_risk.json'],
    'BRIDGE_IID_FEATURE_MEAN': [
        'proof_evidence/chai_draxler_2014_2026-12-10/shared/iid_feature_mean.json'],
    'METHOD_ENSEMBLE_RANK_COUPLING': ['proof_evidence/shared/ensemble_rank_coupling.json'],
    'BRIDGE_COMPOUND_POISSON_MOMENTS': ['proof_evidence/shared/poisson_compound_moments.json'],
    'BRIDGE_GAUSSIAN_ABSOLUTE_MOMENTS': ['proof_evidence/shared/gaussian_absolute_moments.json'],
    'BRIDGE_GAUSSIAN_DIFFERENCE_MOMENTS': ['proof_evidence/shared/gaussian_difference_moments.json'],
    'BRIDGE_GAUSSIAN_SHIFTED_ABSOLUTE_MOMENTS': ['proof_evidence/shared/gaussian_shifted_absolute_moments.json'],
    'BRIDGE_GAUSSIAN_SHIFTED_DIFFERENCE_MOMENTS': ['proof_evidence/shared/gaussian_shifted_difference_moments.json'],
    'METHOD_GEOMETRIC_SERIES_REMAINDER': ['proof_evidence/shared/geometric_series_remainder.json'],
    'METHOD_GAUSSIAN_SHIFTED_MOMENT_TRUNCATION': ['proof_evidence/shared/gaussian_shifted_moment_truncation.json'],
    'METHOD_VARIOGRAM_MOMENT_ERROR': ['proof_evidence/shared/variogram_moment_error.json'],
    'BRIDGE_VARIOGRAM_PAIR_WEIGHTS': ['proof_evidence/shared/variogram_pair_weights.json'],
    'BRIDGE_AUTOREGRESSIVE_MOMENTS': ['proof_evidence/shared/autoregressive_moments.json'],
    'BRIDGE_AUTOREGRESSIVE_COVARIANCE': ['proof_evidence/shared/autoregressive_covariance.json'],
    'BRIDGE_LAG_CORRELATION_KERNELS': ['proof_evidence/shared/lag_correlation_kernels.json'],
    'BRIDGE_GAUSSIAN_MATRIX_LAW': ['proof_evidence/shared/gaussian_matrix_law.json'],
    'BRIDGE_QUADRATIC_PULSE_OVERLAP': ['proof_evidence/shared/quadratic_pulse_overlap.json'],
    'BRIDGE_KERNEL_FEATURE_SCORE': ['proof_evidence/shared/kernel_feature_score.json'],
    'METHOD_DAWID_SEBASTIANI_SCORE': ['proof_evidence/shared/dawid_sebastiani_score.json'],
    'BRIDGE_LAPLACE_POWER': ['proof_evidence/shared/laplace_power.json'],
    'BRIDGE_GAUSSIAN_KERNEL_DISTANCE': ['proof_evidence/shared/gaussian_kernel_distance.json'],
    'METHOD_ENERGY_SCORE': ['proof_evidence/shared/energy_score.json',
                            'proof_evidence/shared/strict_energy_score.json'],
    'BRIDGE_FINITE_DISTANCE_ENSEMBLE': ['proof_evidence/shared/energy_score.json'],
    'METHOD_CONTINUOUS_RANKED_PROBABILITY_SCORE': ['proof_evidence/shared/continuous_ranked_probability_score.json'],
    'BRIDGE_PROBABILITY_WEIGHTED_CRPS': ['proof_evidence/shared/probability_weighted_crps.json'],
    'BRIDGE_REAL_LAW_QUANTILE': ['proof_evidence/shared/real_law_quantile.json'],
    'METHOD_MIDPOINT_QUANTILE_CRPS': ['proof_evidence/shared/quantile_ensemble_crps.json'],
    'METHOD_POLYNOMIAL_SIMPSON_QUADRATURE': ['proof_evidence/shared/simpson_polynomial_error.json'],
    'METHOD_LINEAR_CDF_INTERPOLATION': ['proof_evidence/shared/linear_cdf_interpolation.json'],
    'BRIDGE_PIECEWISE_LINEAR_CDF_LAW': ['proof_evidence/shared/piecewise_linear_cdf.json'],
    'BRIDGE_QUANTILE_KNOT_SELECTION': ['proof_evidence/shared/quantile_knot_selection.json'],
    'METHOD_COMPACT_CDF_SCORE_ERROR': ['proof_evidence/shared/compact_cdf_score_error.json'],
    'METHOD_GAUSSIAN_CRPS_REFERENCE': ['proof_evidence/shared/gaussian_crps.json'],
    'BRIDGE_FINITE_MEASURE_MIXTURE': ['proof_evidence/shared/finite_measure_mixture.json'],
    'BRIDGE_GAUSSIAN_TRUNCATED_FIRST_MOMENT': ['proof_evidence/shared/gaussian_truncated_first_moment.json'],
    'METHOD_GAUSSIAN_MIXTURE_CRPS_REFERENCE': ['proof_evidence/shared/gaussian_mixture_crps.json'],
    'BRIDGE_GAUSSIAN_EXPONENTIAL_TILT': ['proof_evidence/shared/gaussian_exponential_tilt.json'],
    'BRIDGE_GAUSSIAN_ORDERING_PROBABILITY': ['proof_evidence/shared/gaussian_ordering_probability.json'],
    'BRIDGE_SCALAR_CRPS_TRUNCATED_MOMENTS': ['proof_evidence/shared/scalar_crps_truncated_moments.json'],
    'BRIDGE_LOGNORMAL_LAW': ['proof_evidence/shared/lognormal_law.json'],
    'METHOD_LOGNORMAL_CRPS_REFERENCE': ['proof_evidence/shared/lognormal_crps.json'],
    'BRIDGE_UPPER_TAIL_CONDITIONAL_LAW': ['proof_evidence/shared/upper_tail_conditional_law.json'],
    'BRIDGE_SCALAR_CDF_WEIGHTED_INTEGRAL': ['proof_evidence/shared/scalar_cdf_weighted_integral.json'],
    'BRIDGE_TRUNCATED_GAUSSIAN_LAW': ['proof_evidence/shared/truncated_gaussian_law.json'],
    'BRIDGE_GAUSSIAN_DENSITY_SQUARE': ['proof_evidence/shared/gaussian_density_square.json'],
    'METHOD_TRUNCATED_NORMAL_CRPS_REFERENCE': ['proof_evidence/shared/truncated_gaussian_crps.json'],
    'BRIDGE_GAUSSIAN_UPPER_SECOND_MOMENT': ['proof_evidence/shared/gaussian_upper_second_moment.json'],
    'BRIDGE_SQUARED_TRUNCATED_GAUSSIAN_LAW': ['proof_evidence/shared/squared_truncated_gaussian_law.json'],
    'METHOD_SQUARED_TRUNCATED_NORMAL_CRPS_REFERENCE': ['proof_evidence/shared/squared_truncated_gaussian_crps.json'],
    'BRIDGE_GAMMA_LAW': ['proof_evidence/gamma_crps_references_2026-12-10/shared/gamma_law.json'],
    'BRIDGE_GENERALIZED_EXTREME_VALUE_LAW': [
        'proof_evidence/shared/generalized_extreme_value_law.json'],
    'BRIDGE_GENERALIZED_EXTREME_VALUE_CRPS': [
        'proof_evidence/shared/generalized_extreme_value_crps.json'],
    'METHOD_GEV_CRPS_REFERENCE': [
        'proof_evidence/shared/gumbel_exponential_integral.json',
        'proof_evidence/shared/gumbel_crps.json'],
    'BRIDGE_GAMMA_EXPONENTIAL_MOMENT': ['proof_evidence/fuse_topographic_2026-12-10/shared/gamma_exponential_moment.json'],
    'METHOD_EXPONENTIAL_MIDPOINT_BINS': ['proof_evidence/fuse_topographic_2026-12-10/shared/exponential_midpoint_bins.json'],
    'BRIDGE_GEV_RETURN_LEVEL': ['proof_evidence/cannon_gev_return_levels_2026-12-10/shared/gev_return_level.json'],
    'BRIDGE_GEV_VARIANCE': ['proof_evidence/cannon_gev_return_levels_2026-12-10/shared/gev_variance.json'],
    'METHOD_GAMMA_CRPS_REFERENCE': ['proof_evidence/gamma_crps_references_2026-12-10/shared/gamma_crps.json',
                                    'proof_evidence/gamma_crps_references_2026-12-10/shared/scheuerer_moeller_gamma_reference.json'],
    'BRIDGE_LOGISTIC_LAW': ['proof_evidence/shared/logistic_law.json'],
    'METHOD_LOGISTIC_CRPS_REFERENCES': ['proof_evidence/shared/logistic_crps.json'],
    'METHOD_CIRCULAR_CONTINUOUS_RANKED_PROBABILITY_SCORE': [
        'proof_evidence/circular_crps_2026-12-10/circular_crps_module_audit_receipt.json'],
    'BRIDGE_CIRCULAR_UNIFORM_HAAR_SCORE': [
        'proof_evidence/circular_crps_2026-12-10/circular_uniform_crps_module_audit_receipt.json'],
    'METHOD_CRPS_SECOND_MOMENT_TAIL': ['proof_evidence/gamma_crps_references_2026-12-10/shared/scalar_crps_moment_tail.json'],
    'BRIDGE_LEFT_CENSORED_REAL_LAW': ['proof_evidence/gamma_crps_references_2026-12-10/shared/left_censored_real_law.json'],
    'BRIDGE_CDF_DENSITY_CALCULUS': ['proof_evidence/csg_closed_form_2026-12-10/shared/scalar_cdf_density.json'],
    'BRIDGE_GAMMA_SQUARE_CDF_INTEGRAL': ['proof_evidence/csg_closed_form_2026-12-10/shared/gamma_lower_square_cdf.json'],
    'BRIDGE_EMPIRICAL_CRPS_FITTING': ['proof_evidence/csg_closed_form_2026-12-10/shared/empirical_crps_fitting.json'],
    'BRIDGE_WEIGHTED_FINITE_LAW': ['proof_evidence/csg_predictors_regression_2026-12-10/shared/weighted_finite_law.json'],
    'BRIDGE_NEIGHBORHOOD_TAPER': ['proof_evidence/csg_predictors_regression_2026-12-10/shared/neighborhood_taper.json'],
    'BRIDGE_NORMALIZED_LOG_LINK': ['proof_evidence/csg_predictors_regression_2026-12-10/shared/normalized_log_link.json'],
    'BRIDGE_QUANTILE_DELTA_MAPPING': ['proof_evidence/cannon_quantile_workflows_2026-12-10/shared/quantile_delta_mapping.json'],
    'BRIDGE_EMPIRICAL_ORDINAL_REORDERING': ['proof_evidence/cannon_quantile_workflows_2026-12-10/shared/empirical_rank_reordering.json'],
    'BRIDGE_EXTREMA_RANGE': ['proof_evidence/thrasher_daily_temperature_2026-12-10/shared/extrema_range.json'],
    'BRIDGE_SEASONAL_TRAINING_WINDOW': ['proof_evidence/thrasher_daily_temperature_2026-12-10/shared/seasonal_training_window.json'],
    'METHOD_FINITE_PAIRED_RMSE': ['proof_evidence/thrasher_daily_temperature_2026-12-10/shared/finite_rmse.json'],
    'BRIDGE_FINITE_ERROR_MAGNITUDE_MOMENTS': [
        'proof_evidence/willmott_matsuura_2005_2026-12-10/shared/finite_error_magnitude.json'],
    'BRIDGE_EMPIRICAL_QUANTILE_MAPPING': ['proof_evidence/csg_mapping_figures_2026-12-10/shared/empirical_quantile_mapping.json'],
    'BRIDGE_BETA_LAW': ['proof_evidence/shared/beta_law_with_second_moments.json'],
    'METHOD_BETA_CRPS_REFERENCE': ['proof_evidence/shared/beta_crps.json'],
    'BRIDGE_EMPIRICAL_FOREST_CDF': ['proof_evidence/shared/empirical_forest_cdf.json'],
    'METHOD_RANK_HISTOGRAM_DIAGNOSTICS': ['proof_evidence/shared/finite_rank_diagnostics.json'],
    'BRIDGE_SCALAR_CRPS_SURVIVAL': ['proof_evidence/shared/scalar_crps_survival.json'],
    'BRIDGE_GENERALIZED_PARETO_LAW': ['proof_evidence/shared/generalized_pareto_law.json'],
    'METHOD_GENERALIZED_PARETO_CRPS_REFERENCE': ['proof_evidence/shared/generalized_pareto_crps.json'],
    'BRIDGE_ORDERED_ENSEMBLE_MOMENTS': ['proof_evidence/shared/ordered_ensemble_moments.json'],
    'BRIDGE_ENSEMBLE_COVARIANCE_RANK': ['proof_evidence/shared/ensemble_covariance_rank.json'],
    'BRIDGE_GAUSSIAN_CONDITIONAL_REGRESSION': [
        'proof_evidence/shared/gaussian_conditional_regression.json'],
    'METHOD_BINARY_FORECAST_VERIFICATION': [
        'proof_evidence/shared/binary_forecast_table.json',
        'proof_evidence/shared/binary_forecast_scores.json'],
    'BRIDGE_ODDS_RATIO_ROC': ['proof_evidence/shared/odds_ratio_roc.json'],
    'BRIDGE_BINARY_FORECAST_UNCERTAINTY': [
        'proof_evidence/shared/binary_forecast_uncertainty.json'],
    'BRIDGE_SEASONAL_MEAN_BENCHMARK': ['proof_evidence/shared/seasonal_benchmark.json'],
    'BRIDGE_AFFINE_CALIBRATION_SKILL': ['proof_evidence/shared/affine_calibration_skill.json'],
    'METHOD_ABSOLUTE_POWER_HYDROGRAPH_SCORE': ['proof_evidence/shared/hydrograph_score.json'],
    'BRIDGE_TWO_LAYER_SOIL_WATER_BALANCE': ['proof_evidence/shared/two_layer_water_balance.json'],
    'BRIDGE_QQE_ACCOUNTING_ALGEBRA': [
        'proof_evidence/liu_2016_water_scarcity_2026-12-10/receipts/qqe_algebra.json'],
    'METHOD_QQE_WATER_SCARCITY_CHECKS': [
        'proof_evidence/liu_2016_water_scarcity_2026-12-10/receipts/liu2016_water_scarcity_checks.json'],
    'BRIDGE_CUMULATIVE_DELAY_ROUTING': ['proof_evidence/fuse_clark_lane_2026-12-10/shared/cumulative_delay_routing.json'],
    'METHOD_FUSE_GAMMA_ROUTING': ['proof_evidence/fuse_clark_lane_2026-12-10/shared/fuse_gamma_routing.json'],
    'BRIDGE_WEIGHTED_EMPIRICAL_QUANTILE': ['proof_evidence/shared/weighted_empirical_quantile.json'],
    'BRIDGE_UNCERTAINTY_INTERVAL_AGREEMENT': ['proof_evidence/shared/interval_agreement.json'],
    'METHOD_PAIRED_SCORE_OPTIMIZATION': ['proof_evidence/shared/efficiency_optimization.json'],
    'BRIDGE_EVENT_PREFIX_CUMULATIVE': ['proof_evidence/shared/prefix_cumulative.json'],
    'BRIDGE_PAIRED_AFFINE_EFFICIENCY': ['proof_evidence/shared/paired_affine_invariance.json'],
    'BRIDGE_REFERENCED_BOX_COX': ['proof_evidence/shared/referenced_box_cox.json'],
    'BRIDGE_CONDITIONAL_ERROR_LIKELIHOOD': [
        'proof_evidence/shared/product_error_likelihood.json'],
    'BRIDGE_FLAT_PRIOR_RANKING': ['proof_evidence/shared/posterior_ranking.json'],
    'BRIDGE_POSITIVE_LOG_RESIDUAL': ['proof_evidence/shared/log_ratio_residual.json'],
    'BRIDGE_INDEPENDENT_RESIDUAL_LAWS': ['proof_evidence/hodson_residual_scale_2026-12-10/shared/independent_residual_laws.json'],
    'BRIDGE_GAUSSIAN_MEDIAN_DEVIATION': ['proof_evidence/hodson_residual_scale_2026-12-10/shared/gaussian_median_deviation.json'],
    'METHOD_PAIRED_LEAST_SQUARES': ['proof_evidence/shared/paired_least_squares.json'],
    'BRIDGE_ABSOLUTE_ERROR_ALLOCATION': ['proof_evidence/shared/absolute_error_allocation.json'],
    'BRIDGE_STEADY_CHANNEL_STRESS': ['proof_evidence/shared/steady_uniform_channel_stress.json'],
    'METHOD_ORIGIN_LINEAR_FIT': ['proof_evidence/shared/origin_linear_fit.json'],
    'BALANCE_OPEN_SYSTEM_RECOIL': ['proof_evidence/shared/open_system_momentum.json'],
    'BRIDGE_POSITIVE_CUBIC_RESPONSE': ['proof_evidence/shared/cubic_response.json'],
    'METHOD_THRESHOLD_EVENTS': ['proof_evidence/shared/threshold_runs.json'],
    'BRIDGE_EMPIRICAL_QUANTILE': ['proof_evidence/shared/empirical_quantile.json'],
    'BRIDGE_FINITE_VARIABILITY': ['proof_evidence/shared/finite_variability.json'],
    'METHOD_WEIGHTED_CATEGORY_AREA': ['proof_evidence/shared/weighted_category_area.json'],
    'METHOD_CENTERED_LINEAR_TREND': ['proof_evidence/shared/centered_linear_trend.json'],
    'BRIDGE_NORMALIZED_DEPARTURE': ['proof_evidence/shared/normalized_departure.json'],
    'METHOD_WEIGHTED_ARITHMETIC_WATER_QUALITY': [
        'proof_evidence/shared/weighted_arithmetic_index.json',
        'proof_evidence/shared/weighted_arithmetic_index_error.json',
        'proof_evidence/shared/weighted_arithmetic_index_weight_error.json',
        'proof_evidence/shared/weighted_arithmetic_index_combined_error.json'],
    'BRIDGE_WEIGHTED_NEXUS_ALGEBRA': [
        'proof_evidence/shared/weighted_arithmetic_index.json',
        'proof_evidence/shared/weighted_arithmetic_index_error.json'],
    'BRIDGE_AFFINE_ERROR_MOMENTS': [
        'proof_evidence/shared/affine_error_moments.json'],
    'METHOD_PAIRED_FORECAST_EFFICIENCY': [
        'proof_evidence/shared/forecast_efficiency.json',
        'proof_evidence/shared/forecast_efficiency_error.json',
        'proof_evidence/shared/exact_forecast_efficiency.json',
        'proof_evidence/shared/affine_forecast_scores.json',
        'proof_evidence/shared/score_benchmark_contours.json'],
    'METHOD_INTEGER_SUBCYCLING': [
        'proof_evidence/shared/integer_subcycling.json'],
    'BRIDGE_COLUMN_DEPTH_AVERAGE': [
        'proof_evidence/shared/depth_average.json'],
    'APPROX_FLUID_HYDROSTATIC': [
        'proof_evidence/shared/hydrostatic_column_error.json'],
    'BALANCE_ENERGY_ENTROPY': [
        'proof_evidence/shared/spatial_entropy_balance.json'],
    'BALANCE_CHARGE': [
        'proof_evidence/shared/maxwell_continuum_charge.json'],
    'BALANCE_CHEMICAL_SPECIES': [
        'proof_evidence/shared/species_reaction_invariant.json'],
    'APPROX_ELASTIC_WAVES': [
        'proof_evidence/shared/isotropic_elastic_displacement.json'],
    'APPROX_QUASISTATIC_EM': [
        'proof_evidence/shared/diagonal_mass_positivity.json'],
    'METHOD_TIME_EVOLUTION': [
        'proof_evidence/shared/explicit_euler_residual.json',
        'proof_evidence/shared/explicit_euler_accumulation.json',
        'proof_evidence/shared/explicit_euler_convergence.json',
        'proof_evidence/shared/explicit_euler_limit.json',
        'proof_evidence/shared/vector_explicit_euler_residual.json',
        'proof_evidence/shared/vector_explicit_euler_accumulation.json',
        'proof_evidence/shared/vector_explicit_euler_convergence.json',
        'proof_evidence/shared/vector_explicit_euler_limit.json',
        'proof_evidence/shared/vector_nonuniform_explicit_euler_accumulation.json',
        'proof_receipts/shared/vector_nonuniform_explicit_euler_limit.json',
        'proof_evidence/shared/vector_implicit_euler_residual_full_inventory.json',
        'proof_evidence/shared/vector_implicit_euler_accumulation.json',
        'proof_evidence/shared/vector_nonuniform_implicit_euler_accumulation.json',
        'proof_evidence/shared/vector_nonuniform_implicit_euler_lower_bound.json'],
    'BRIDGE_FINITE_TIME_TO_NUMERICAL_RESIDUAL': [
        'proof_evidence/shared/time_integrated_box_residual.json',
        'proof_evidence/shared/trapezoidal_polynomial_error.json',
        'proof_evidence/shared/simpson_polynomial_error.json',
        'proof_evidence/shared/simpson_error.json',
        'proof_evidence/shared/composite_simpson_error.json',
        'proof_evidence/shared/composite_simpson_polynomial_error.json',
        'proof_evidence/shared/composite_simpson_convergence.json',
        'proof_evidence/shared/composite_trapezoidal_polynomial_error.json',
        'proof_evidence/shared/composite_trapezoidal_convergence.json',
        'proof_evidence/trapezoidal_registration_2026-12-11/shared/trapezoidal_error.json',
        'proof_evidence/trapezoidal_registration_2026-12-11/shared/composite_trapezoidal_error.json'],
}


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def workflow_exclusion(corpus_root, row, path):
    raw = (corpus_root / path).read_bytes()
    data = json.loads(raw)
    status = data.get('status')
    if (data.get('format') != 'earth-challenge-source-workflow-exclusion/1' or
            data.get('source_id') != row['source_id'] or
            data.get('doi_family') != row.get('doi_family') or
            status not in {
                'INELIGIBLE_NO_STANDALONE_SCIENTIFIC_WORKFLOW',
                'INELIGIBLE_NO_SOURCE_BOUNDED_MATHEMATICAL_THEORY'} or
            not data.get('reason') or not data.get('source_version') or
            not data.get('source_anchors') or
            data.get('complete_paper_theory_proof_verified') is not False or
            data.get('full_scicert_certificate_issued') is not False or
            digest((corpus_root / data['original_source_path']).read_bytes()) !=
                data['original_source_sha256']):
        raise ValueError(f"{row['source_id']}: workflow exclusion evidence drift")
    for page in data.get('source_pages', []):
        if (page.get('visually_inspected') is not True or
                digest((corpus_root / page['path']).read_bytes()) != page['sha256']):
            raise ValueError(f"{row['source_id']}: workflow exclusion page evidence drift")
    review_path = data.get('original_workflow_review_path')
    if (review_path and
            digest((corpus_root / review_path).read_bytes()) !=
                data.get('original_workflow_review_sha256')):
        raise ValueError(f"{row['source_id']}: exclusion review evidence drift")
    return {
        'path_in_external_corpus': path,
        'sha256': digest(raw),
        'status': status,
        'reason': data['reason'],
        'source_version': data['source_version'],
        'source_anchors': data['source_anchors'],
        'original_workflow_review_path': review_path,
        'original_workflow_review_sha256': data.get('original_workflow_review_sha256'),
    }


STAGED_SHARED_PROOF_RECEIPTS = {
    'proof_evidence/shared/weighted_arithmetic_index.json',
    'proof_evidence/shared/vector_implicit_euler_accumulation.json',
    'proof_evidence/csg_mapping_figures_2026-12-10/shared/empirical_quantile_mapping.json',
}


def check_registered_aggregate_imports(corpus_root, source_proof_addenda, shared_proof_receipts):
    """Require every admitted receipt to reach the aggregate GeoLean build."""
    def module_imports(import_name):
        module_path = REPO / 'lean' / Path(*import_name.split('.')).with_suffix('.lean')
        if not module_path.is_file():
            raise ValueError(f'aggregate import does not exist: {import_name}')
        return set(re.findall(
            r'^import\s+(GeoLean\.[A-Za-z0-9_.]+)',
            module_path.read_text(), re.MULTILINE))

    reachable = set()
    pending = list(module_imports('GeoLean'))
    while pending:
        import_name = pending.pop()
        if import_name in reachable:
            continue
        reachable.add(import_name)
        pending.extend(module_imports(import_name) - reachable)
    receipt_paths = {
        path
        for paths in source_proof_addenda.values()
        for path in paths
    } | {
        path
        for paths in shared_proof_receipts.values()
        for path in paths
    }
    for receipt_path in sorted(receipt_paths):
        receipt = json.loads((corpus_root / receipt_path).read_text())
        module_path = receipt.get('geolean_module_path') or receipt['module_path_in_geolean']
        if not module_path.startswith('lean/') or not module_path.endswith('.lean'):
            raise ValueError(f'{receipt_path}: invalid registered Lean module path')
        import_name = module_path[len('lean/'):-len('.lean')].replace('/', '.')
        if import_name not in reachable:
            raise ValueError(f'{receipt_path}: proof module absent from aggregate import')
    return len(receipt_paths)


def printed_lean_axioms(raw):
    result = {
        theorem.decode(): {item.strip() for item in axioms.decode().split(',')}
        for theorem, axioms in re.findall(
            rb"'([^']+)' depends on axioms: \[([^\]]+)\]", raw, re.DOTALL)
    }
    result.update({name.decode(): set() for name in re.findall(
        rb"'([^']+)' does not depend on any axioms", raw)})
    return result


def matches_axiom_inventory(receipt, uniform_key, declarations, printed):
    by_declaration = receipt.get('axioms_by_declaration')
    if by_declaration is None:
        by_declaration = dict.fromkeys(declarations, receipt[uniform_key])
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    return (set(by_declaration) == declarations and
            all(set(axioms) <= allowed and printed.get(name) == set(axioms)
                for name, axioms in by_declaration.items()))


def verified_pdf_hashes(corpus_root, source_id, payload_cache):
    """Return original PDF payload hashes only after checking their bytes."""
    assets_path = corpus_root / 'references' / source_id / 'assets.json'
    if not assets_path.is_file():
        return set()
    hashes = set()
    for asset in json.loads(assets_path.read_bytes()):
        if (asset.get('status') != 'VERIFIED_PORTABLE' or
                not asset.get('original_path', '').lower().endswith('.pdf')):
            continue
        expected = asset.get('sha256')
        payload_path = asset.get('payload_path')
        if (not isinstance(expected, str) or len(expected) != 64 or
                payload_path != f'payloads/sha256/{expected[:2]}/{expected}'):
            raise ValueError(f'{source_id}: invalid original PDF payload pointer')
        if expected not in payload_cache:
            path = corpus_root / payload_path
            payload_cache[expected] = path.is_file() and digest(path.read_bytes()) == expected
        if not payload_cache[expected]:
            raise ValueError(f'{source_id}: original PDF payload hash drift: {expected}')
        hashes.add(expected)
    return hashes


def read_hash_bound_source_index(corpus_root, basename, summary_sha_key):
    raw = (corpus_root / f'{basename}.jsonl').read_bytes()
    summary = json.loads((corpus_root / f'{basename}_summary.json').read_bytes())
    if digest(raw) != summary[summary_sha_key]:
        raise ValueError(f'{basename}: source index hash drift')
    rows = [json.loads(line) for line in raw.splitlines()]
    by_id = {row['source_id']: row for row in rows}
    if len(by_id) != len(rows):
        raise ValueError(f'{basename}: duplicate source IDs')
    return by_id, digest(raw)


def encoded(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(',', ':')) + '\n').encode()


def validate_graph():
    shared = {name for name, item in NODES.items()
              if item['kind'] not in ('paper_route', 'paper_assumption')}
    if set(OPEN_OBLIGATIONS) != shared:
        raise ValueError(f'untracked shared proof obligations: {shared ^ set(OPEN_OBLIGATIONS)}')
    if any(not text.strip() for text in OPEN_OBLIGATIONS.values()):
        raise ValueError('blank shared proof obligation')
    if any(NODES[key]['kind'] != 'paper_assumption' or not text.strip()
           for key, text in FORECAST_INPUT_OBLIGATIONS.items()):
        raise ValueError('invalid forecast input obligation')
    visiting, visited = set(), set()

    def visit(name):
        if name not in NODES:
            raise ValueError(f'unknown dependency node: {name}')
        if name in visiting:
            raise ValueError(f'dependency cycle at {name}')
        if name in visited:
            return
        visiting.add(name)
        for dependency in NODES[name]['requires']:
            visit(dependency)
        visiting.remove(name)
        visited.add(name)

    for name in NODES:
        visit(name)
    for routes in [*SUBFIELDS.values(), *FIELD_ROUTES.values(),
                   *SOURCE_OVERRIDES.values(),
                   *[item['routes'] for item in SOURCE_REVIEWED_WORKFLOWS.values()]]:
        if any(NODES[route]['kind'] != 'paper_route' for route in routes):
            raise ValueError(f'non-route assigned to paper: {routes}')
    if set(SOURCE_SPECIFIC_DEPENDENCIES) != set(SOURCE_OVERRIDES):
        raise ValueError('source-specific dependency and route overrides differ')
    if set(SOURCE_REVIEWED_WORKFLOWS) & set(SOURCE_OVERRIDES):
        raise ValueError('reviewed workflow must not duplicate a primary source route')
    if not set(SOURCE_PROOF_ADDENDA) <= (
            set(SOURCE_OVERRIDES) | set(SOURCE_REVIEWED_WORKFLOWS)):
        raise ValueError('source proof addendum lacks a reviewed source route')
    for dependencies in [
            *SOURCE_SPECIFIC_DEPENDENCIES.values(),
            *[item['dependencies'] for item in SOURCE_REVIEWED_WORKFLOWS.values()]]:
        if any(dependency not in NODES for dependency in dependencies):
            raise ValueError(f'unknown source-specific dependency: {dependencies}')
    for name, item in NODES.items():
        for module in item['lean_modules']:
            source = REPO / 'lean' / Path(*module.split('.')).with_suffix('.lean')
            if not source.is_file():
                raise ValueError(f'{name}: missing GeoLean module {module}')


def dependency_closure(routes):
    result = set()

    def visit(name):
        if name in result:
            return
        result.add(name)
        for prerequisite in NODES[name]['requires']:
            visit(prerequisite)

    for route in routes:
        visit(route)
    return result


def generated_lean_catalog():
    @functools.lru_cache(None)
    def rank(name):
        return 1 + max((rank(dep) for dep in NODES[name]['requires']),
                       default=-1)

    names = sorted(NODES)
    lines = [
        'import GeoLean.Proof.DependencyClosure',
        'import Mathlib.Tactic',
        '',
        '/-! Generated by tools/build_earth_challenge_proof_dependencies.py.',
        'These edges are planning obligations; they do not discharge paper physics. -/',
        '',
        'namespace GeoLean.Proof.EarthChallengeDependencyCatalog',
        '',
        'inductive Node where',
    ]
    lines.extend(f'  | {name}' for name in names)
    lines.extend(['  deriving DecidableEq, Repr', '',
                  'def prerequisites : Node → List Node'])
    for name in names:
        deps = ', '.join('.' + dep for dep in NODES[name]['requires'])
        lines.append(f'  | .{name} => [{deps}]')
    lines.extend(['',
                  'def requires (claim prerequisite : Node) : Prop :=',
                  '  DependencyClosure.requires prerequisites claim prerequisite',
                  '', 'def rank : Node → Nat'])
    lines.extend(f'  | .{name} => {rank(name)}' for name in names)
    lines.extend([
        '',
        'set_option maxHeartbeats 1600000 in',
        'theorem direct_rank_decreases :',
        '    ∀ claim prerequisite, requires claim prerequisite →',
        '      rank prerequisite < rank claim := by',
        '  intro claim prerequisite edge',
        "  have checked : (prerequisites claim).all (fun node => decide (rank node < rank claim)) = true := by",
        '    cases claim <;> decide',
        '  exact of_decide_eq_true (List.all_eq_true.mp checked prerequisite edge)',
        '',
        'theorem no_dependency_cycle (claim : Node) :',
        '    ¬DependencyRelations.Depends requires claim claim :=',
        '  DependencyRelations.no_dependency_cycle rank direct_rank_decreases claim',
        '',
        'theorem ready_of_checked_catalog_cover {covered : List Node}',
        '    {checked : Node → Bool} {claim : Node}',
        '    (h : DependencyClosure.checkClosedCover prerequisites covered checked claim = true) :',
        '    DependencyRelations.Ready requires (fun node => checked node = true) claim :=',
        '  DependencyClosure.ready_of_checkClosedCover h',
        '',
        '#print axioms no_dependency_cycle',
        '#print axioms ready_of_checked_catalog_cover',
        '',
        'end GeoLean.Proof.EarthChallengeDependencyCatalog',
        '',
    ])
    return '\n'.join(lines).encode()


def write_or_check(path, raw, check):
    if check:
        if not path.is_file() or path.read_bytes() != raw:
            raise ValueError(f'dependency artifact drift: {path}')
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--corpus-root', type=Path, default=DEFAULT_CORPUS)
    parser.add_argument('--earth-project-catalog', type=Path,
                        default=EARTH_PROJECT_CATALOG)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    validate_graph()
    source_path = args.corpus_root / 'geoscience_goal_register.jsonl'
    source_raw = source_path.read_bytes()
    source_rows = [json.loads(line) for line in source_raw.splitlines()]
    if len(source_rows) != 93975 or len({r['source_id'] for r in source_rows}) != len(source_rows):
        raise ValueError('Earth Challenge source inventory drift or duplicate IDs')
    source_by_id = {row['source_id']: row for row in source_rows}
    cross_title_raw = (OUT / 'cross_doi_title_candidates.json').read_bytes()
    cross_title_index = json.loads(cross_title_raw)
    cross_title_summary = json.loads(
        (OUT / 'cross_doi_title_candidate_summary.json').read_bytes())
    if (cross_title_index['source_register_sha256'] != digest(source_raw) or
            cross_title_summary['source_register_sha256'] != digest(source_raw) or
            cross_title_summary['candidate_index_sha256'] != digest(cross_title_raw)):
        raise ValueError('cross-DOI title family candidates do not match source register')
    cross_title_by_id = {}
    exact_pdf_version_by_id = collections.defaultdict(set)
    for group in cross_title_index['groups']:
        ids = group['source_ids']
        if (len(ids) < 2 or len(set(ids)) != len(ids) or
                not set(ids) <= set(source_by_id) or
                {source_by_id[source_id]['doi_family'] for source_id in ids} !=
                    set(group['doi_family_keys']) or
                len(group['doi_family_keys']) < 2):
            raise ValueError('cross-DOI title candidate membership drift')
        for source_id, manifest_sha in group['source_assets_manifest_sha256'].items():
            manifest_path = (args.corpus_root / 'references' /
                             source_id / 'assets.json')
            if (source_id not in ids or not manifest_path.is_file() or
                    digest(manifest_path.read_bytes()) != manifest_sha):
                raise ValueError(f'{source_id}: cross-DOI asset manifest drift')
        for source_id in ids:
            key = title_key(source_by_id[source_id]['title'])
            if (source_id in cross_title_by_id or not key or
                    digest(key.encode()) != group['title_fingerprint_sha256']):
                raise ValueError(f'{source_id}: cross-DOI title fingerprint drift')
            cross_title_by_id[source_id] = group
        for pdf_group in group['verified_identical_pdf_byte_groups']:
            pdf_hash = pdf_group['original_pdf_sha256']
            if (not pdf_group['same_document_version_verified'] or
                    pdf_group['status'] != 'IDENTICAL_ORIGINAL_PDF_BYTES_VERIFIED' or
                    len(pdf_group['source_ids']) < 2 or
                    not set(pdf_group['source_ids']) <= set(ids) or
                    len({source_by_id[source_id]['doi_family']
                         for source_id in pdf_group['source_ids']}) < 2):
                raise ValueError('cross-DOI exact-PDF group drift')
            payload = (args.corpus_root / 'payloads' / 'sha256' /
                       pdf_hash[:2] / pdf_hash)
            if not payload.is_file() or file_sha(payload) != pdf_hash:
                raise ValueError(f'cross-DOI exact-PDF payload drift: {pdf_hash}')
            for source_id in pdf_group['source_ids']:
                pdfs, manifest_sha = assets_for_source(args.corpus_root, source_id)
                if (pdf_hash not in pdfs or
                        manifest_sha != group['source_assets_manifest_sha256'].get(source_id)):
                    raise ValueError(f'{source_id}: cross-DOI PDF asset evidence drift')
                exact_pdf_version_by_id[source_id].add(pdf_hash)
    if (len(cross_title_index['groups']) !=
            cross_title_summary['cross_doi_normalized_title_groups'] or
            len(cross_title_by_id) !=
            cross_title_summary['records_in_cross_doi_title_groups'] or
            len(exact_pdf_version_by_id) !=
            cross_title_summary['records_in_verified_identical_pdf_byte_groups']):
        raise ValueError('cross-DOI title candidate summary drift')
    text_lead_path = args.corpus_root / 'source_proof_text_leads.jsonl.gz'
    text_lead_raw = text_lead_path.read_bytes()
    text_lead_summary = json.loads((args.corpus_root /
        'source_proof_text_leads_summary.json').read_bytes())
    if (text_lead_summary['source_register_sha256'] != digest(source_raw) or
            text_lead_summary['index_gzip_sha256'] != digest(text_lead_raw)):
        raise ValueError('source proof text leads do not match the source register')
    text_lead_rows = [json.loads(line) for line in gzip.decompress(text_lead_raw).splitlines()]
    text_leads_by_id = {row['source_id']: row for row in text_lead_rows}
    if (len(text_lead_rows) != text_lead_summary['verified_text_sources_indexed'] or
            len(text_leads_by_id) != len(text_lead_rows)):
        raise ValueError('source proof text lead count or IDs drift')
    if any(set(row['candidate_dependency_text_leads']) - set(NODES)
           for row in text_lead_rows):
        raise ValueError('source proof text leads refer to unknown dependency nodes')
    method_leads, method_lead_sha = read_hash_bound_source_index(
        args.corpus_root, 'openalex_novel_method_page_leads', 'lead_index_sha256')
    equation_leads, equation_lead_sha = read_hash_bound_source_index(
        args.corpus_root, 'openalex_geoscience_equation_leads', 'lead_index_sha256')
    premise_leads, premise_lead_sha = read_hash_bound_source_index(
        args.corpus_root, 'openalex_physics_premise_text_leads', 'index_sha256')
    observed_subfields = {r['primary_subfield'] for r in source_rows
                          if r.get('primary_subfield')}
    if observed_subfields != set(SUBFIELDS):
        raise ValueError(f'unmapped or stale subfield labels: {observed_subfields ^ set(SUBFIELDS)}')
    owner_catalog_raw = args.earth_project_catalog.read_bytes()
    owner_catalog = json.loads(owner_catalog_raw)
    owner_fields = {item['problem_id']: item['field']
                    for item in owner_catalog['problems']}
    if (len(owner_fields) != len(owner_catalog['problems']) or
            set(owner_fields.values()) != set(FIELD_ROUTES)):
        raise ValueError('Earth Challenge owner-field route map drift')
    by_id = source_by_id
    if not set(COMPLETE_THEORY_REVIEWS) <= set(by_id):
        raise ValueError('completion review source absent from corpus')
    if not set(SOURCE_OVERRIDES) <= set(by_id):
        raise ValueError('source-checked route override absent from corpus')
    if not set(SOURCE_REVIEWED_WORKFLOWS) <= set(by_id):
        raise ValueError('reviewed workflow source absent from corpus')
    if (not set(WORKFLOW_EXCLUSIONS) <= set(by_id) or
            set(WORKFLOW_EXCLUSIONS) & (set(SOURCE_OVERRIDES) |
                                       set(SOURCE_REVIEWED_WORKFLOWS))):
        raise ValueError('unmapped or contradictory workflow exclusions')
    workflow_reviews = SOURCE_REVIEWED_WORKFLOWS.copy()
    source_proof_addenda = SOURCE_PROOF_ADDENDA.copy()
    pending_evidence = {}
    for source_id, spec in SOURCE_REVIEWED_WORKFLOWS.items():
        if not spec.get('staged_evidence'):
            continue
        review_path = spec['review_path']
        addendum_paths = source_proof_addenda.get(source_id, [])
        if not (args.corpus_root / review_path).exists():
            del workflow_reviews[source_id]
            source_proof_addenda.pop(source_id, None)
            pending_evidence[source_id] = [review_path, *addendum_paths]
        else:
            missing = [path for path in addendum_paths if not (args.corpus_root / path).exists()]
            if missing:
                source_proof_addenda[source_id] = [path for path in addendum_paths if path not in missing]
                pending_evidence[source_id] = missing
    records = []
    routing = collections.Counter()
    status = collections.Counter()
    subfields = collections.Counter()
    pdf_status = collections.Counter()
    potential_reuse = collections.Counter()
    source_checked_reuse = collections.Counter()
    completion_candidates = []
    for row in sorted(source_rows, key=lambda value: value['source_id']):
        source_id = row['source_id']
        cross_title = cross_title_by_id.get(source_id)
        exact_pdf_versions = sorted(exact_pdf_version_by_id.get(source_id, set()))
        text_lead = text_leads_by_id.get(source_id)
        method_lead = method_leads.get(source_id) if text_lead else None
        equation_lead = equation_leads.get(source_id) if text_lead else None
        premise_lead = premise_leads.get(source_id) if text_lead else None
        if text_lead and text_lead['paper_pdf_sha256'] != row.get('paper_pdf_sha256'):
            raise ValueError(f'{source_id}: source proof text PDF identity drift')
        for name, item in (('method', method_lead), ('equation', equation_lead),
                           ('premise', premise_lead)):
            if item and item['paper_pdf_sha256'] != row.get('paper_pdf_sha256'):
                raise ValueError(f'{source_id}: {name} page index PDF identity drift')
        receipt_path = (row.get('source_theory_proof_receipt_path') or
                        row.get('source_anchored_theory_receipt_path'))
        receipt_sha = None
        assumption_evidence = None
        original_pdf_path = None
        original_pdf_sha = None
        review_path = None
        review_sha = None
        reviewed_workflow_evidence = None
        reviewed_version_sha = None
        review_next_action = None
        if source_id in workflow_reviews:
            review_spec = workflow_reviews[source_id]
            review_path = review_spec['review_path']
            review_raw = (args.corpus_root / review_path).read_bytes()
            review = json.loads(review_raw)
            review_sha = digest(review_raw)
            review_pdf = review['original_pdf']
            if (review.get('format') != 'earth-source-original-workflow-review/1' or
                    review.get('source_id') != source_id or
                    review.get('doi_family') != row.get('doi_family') or
                    not review['scientific_workflow_eligibility']['decision'].startswith(
                        'ELIGIBLE_') or
                    review.get('complete_paper_theory_proof_verified') or
                    review.get('full_scicert_certificate_issued')):
                raise ValueError(f'{source_id}: original workflow review identity drift')
            if (digest((args.corpus_root / review_pdf['path']).read_bytes()) !=
                    review_pdf['sha256']):
                raise ValueError(f'{source_id}: reviewed original PDF identity drift')
            if not review['page_images']:
                raise ValueError(f'{source_id}: reviewed workflow lacks original pages')
            for page in review['page_images']:
                if (not page.get('visually_inspected') or
                        digest((args.corpus_root / page['path']).read_bytes()) !=
                        page['sha256']):
                    raise ValueError(f'{source_id}: reviewed original page identity drift')
            for artifact in review.get('supporting_source_artifacts', []):
                if digest((args.corpus_root / artifact['path']).read_bytes()) != artifact['sha256']:
                    raise ValueError(f'{source_id}: reviewed supporting source artifact drift')
            corrigendum_pdf = review.get('corrigendum_pdf')
            if corrigendum_pdf:
                if (digest((args.corpus_root / corrigendum_pdf['path']).read_bytes()) !=
                        corrigendum_pdf['sha256']):
                    raise ValueError(f'{source_id}: reviewed corrigendum PDF identity drift')
                corrigendum_pages = review.get('corrigendum_page_images', [])
                if not corrigendum_pages:
                    raise ValueError(f'{source_id}: reviewed corrigendum lacks original pages')
                for page in corrigendum_pages:
                    if (not page.get('visually_inspected') or
                            digest((args.corpus_root / page['path']).read_bytes()) !=
                            page['sha256']):
                        raise ValueError(
                            f'{source_id}: reviewed corrigendum page identity drift')
            original_pdf_path = review_pdf['path']
            original_pdf_sha = review_pdf['sha256']
            if review_pdf.get('printed_doi'):
                if f"doi:{review_pdf['printed_doi']}" != row.get('doi_family'):
                    raise ValueError(f'{source_id}: original-page DOI does not match the family')
                reviewed_version_sha = original_pdf_sha
            publisher_metadata = review_pdf.get('publisher_citation_metadata')
            if publisher_metadata:
                metadata_raw = (args.corpus_root / publisher_metadata['path']).read_bytes()
                doi_url = f"https://doi.org/{row['doi_family'].removeprefix('doi:')}"
                pdf_url = review_pdf['publisher_pdf_url']
                if (digest(metadata_raw) != publisher_metadata['sha256'] or
                        f'name="citation_doi" content="{doi_url}"'.encode() not in metadata_raw or
                        f'name="citation_pdf_url" content="{pdf_url}"'.encode() not in metadata_raw):
                    raise ValueError(f'{source_id}: publisher DOI-to-PDF evidence drift')
                reviewed_version_sha = original_pdf_sha
            citation_record = review_pdf.get('publisher_citation_record')
            if citation_record:
                record_raw = (args.corpus_root / citation_record['path']).read_bytes()
                citation = json.loads(record_raw)['message']
                citation_page = citation.get('page')
                pagination_matches = (
                    review_pdf['printed_pages'] == citation_page
                    if citation_page is not None else
                    review_pdf['printed_pages'] is None and
                    citation.get('article-number') is not None)
                if (digest(record_raw) != citation_record['sha256'] or
                        f"doi:{citation['DOI'].casefold()}" != row.get('doi_family') or
                        review_pdf['printed_title'] not in citation['title'] or
                        not pagination_matches or
                        review_pdf['printed_volume'] != citation['volume']):
                    raise ValueError(f'{source_id}: publisher bibliographic evidence drift')
                reviewed_version_sha = original_pdf_sha
            reviewed_workflow_evidence = {
                key: review[key] for key in (
                    'selection_and_family_resolution', 'corrigendum_pdf',
                    'corrigendum_page_images', 'scientific_workflow_eligibility',
                    'source_checked_workflow', 'domain', 'composition_and_material',
                    'units', 'equations', 'constitutive_laws_and_closures',
                    'initial_and_boundary_conditions', 'coupling',
                    'approximation_regime', 'numerical_method', 'cited_acceleration_fit',
                    'proof_dependencies', 'supporting_source_artifacts') if key in review
            }
            review_next_action = review['next_action']
        if receipt_path:
            receipt = args.corpus_root / receipt_path
            if not receipt.is_file():
                raise ValueError(f'{source_id}: proof receipt missing')
            receipt_raw = receipt.read_bytes()
            receipt_sha = digest(receipt_raw)
            receipt_data = json.loads(receipt_raw)
            original_pdf_path = (receipt_data.get('original_pdf_path') or
                                 receipt_data.get('paper_pdf_path'))
            original_pdf_sha = (receipt_data.get('original_pdf_sha256') or
                                receipt_data.get('paper_pdf_sha256'))
            if (not original_pdf_path or not original_pdf_sha or
                    digest((args.corpus_root / original_pdf_path).read_bytes()) !=
                    original_pdf_sha):
                raise ValueError(f'{source_id}: original paper PDF identity drift')
            assumption_evidence = {
                key: receipt_data[key]
                for key in ('paper_domain', 'derivation_regime',
                            'inputs_not_derivable_from_conservation_laws',
                            'scientific_premises_not_derived',
                            'field_law_core_premises')
                if key in receipt_data
            }
        exclusion_path = WORKFLOW_EXCLUSIONS.get(source_id)
        exclusion = (workflow_exclusion(args.corpus_root, row, exclusion_path)
                     if exclusion_path else None)
        addenda = []
        for addendum_path in source_proof_addenda.get(source_id, []):
            addendum_raw = (args.corpus_root / addendum_path).read_bytes()
            addendum = json.loads(addendum_raw)
            if addendum.get('source_id') != source_id:
                raise ValueError(f'{source_id}: proof addendum source ID mismatch')
            # A cited model compendium can have its own PDF. A receipt
            # explicitly identifying the registered paper must use its PDF.
            if ('doi_family' in addendum and
                    (addendum['doi_family'] != row.get('doi_family') or
                     addendum.get('original_pdf_sha256') != original_pdf_sha)):
                raise ValueError(f'{source_id}: proof addendum paper version mismatch')
            if (not addendum.get('original_pdf_path') or
                    not addendum.get('original_pdf_sha256') or
                    digest((args.corpus_root / addendum['original_pdf_path']).read_bytes()) !=
                    addendum['original_pdf_sha256']):
                raise ValueError(f'{source_id}: proof addendum original PDF drift')
            if (not addendum.get('source_page_image_path') or
                    digest((args.corpus_root / addendum['source_page_image_path']).read_bytes()) !=
                    addendum.get('source_page_image_sha256')):
                raise ValueError(f'{source_id}: proof addendum page image drift')
            for page in addendum.get('additional_source_pages', []):
                if digest((args.corpus_root / page['path']).read_bytes()) != page['sha256']:
                    raise ValueError(f'{source_id}: proof addendum secondary page image drift')
            replay_evidence = addendum.get('source_replay_evidence')
            if replay_evidence:
                for artifact in replay_evidence['artifacts']:
                    if digest((args.corpus_root / artifact['path']).read_bytes()) != artifact['sha256']:
                        raise ValueError(f"{source_id}: source replay evidence drift: {artifact['path']}")
            code_review = (addendum.get('paper_cited_code_review') or
                           addendum.get('paper_cited_code_sign_review'))
            if code_review:
                archive_path = args.corpus_root / code_review['archive_path_in_external_corpus']
                if digest(archive_path.read_bytes()) != code_review['archive_sha256']:
                    raise ValueError(f'{source_id}: reviewed code archive digest drift')
                with ZipFile(archive_path) as archive:
                    for member in code_review['members']:
                        if digest(archive.read(member['archive_member'])) != member['archive_member_sha256']:
                            raise ValueError(f'{source_id}: reviewed code member digest drift')
                for field in ('producer_metadata', 'numerical_check_method'):
                    evidence = code_review.get(field)
                    if evidence and digest((args.corpus_root / evidence['path']).read_bytes()) != evidence['sha256']:
                        raise ValueError(f'{source_id}: reviewed code {field} digest drift')
                numerical_path = code_review.get('numerical_check_path_in_external_corpus')
                if numerical_path and (digest((args.corpus_root / numerical_path).read_bytes()) !=
                                       code_review.get('numerical_check_sha256')):
                    raise ValueError(f'{source_id}: source numerical check digest drift')
            if (not addendum.get('geolean_module_path') or
                    digest((REPO / addendum['geolean_module_path']).read_bytes()) !=
                    addendum.get('geolean_module_sha256')):
                raise ValueError(f'{source_id}: proof addendum Lean module drift')
            if addendum.get('lean_output_path_in_external_corpus'):
                lean_output = (args.corpus_root /
                    addendum['lean_output_path_in_external_corpus']).read_bytes()
                expected_theorems = {addendum['theorem'],
                                     *addendum.get('additional_theorems', []),
                                     *addendum.get('definitions', []),
                                     *addendum.get('types', [])}
                if addendum.get('additional_theorem'):
                    expected_theorems.add(addendum['additional_theorem'])
                printed = printed_lean_axioms(lean_output)
                if (digest(lean_output) != addendum.get('lean_output_sha256') or
                        not matches_axiom_inventory(addendum, 'theorem_axioms',
                                                    expected_theorems, printed)):
                    raise ValueError(f'{source_id}: proof addendum Lean output drift')
            if (addendum.get('complete_paper_theory_proof_verified') or
                    addendum.get('full_scicert_certificate_issued')):
                raise ValueError(f'{source_id}: addendum cannot assert complete proof or certificate')
            addenda.append({
                'path_in_external_corpus': addendum_path,
                'sha256': digest(addendum_raw),
                'theorem': addendum['theorem'],
                'additional_theorems': [item for item in
                    [addendum.get('additional_theorem'), *addendum.get('additional_theorems', [])]
                    if item],
                'paper_version': addendum.get('paper_version'),
                'source_relationship': addendum.get('source_relationship'),
                'scientific_workflow_screen': addendum.get('scientific_workflow_screen'),
                'source_checked_dependency_ids': addendum.get('source_checked_dependency_ids', []),
                'open_issues': addendum.get('open_issues', []),
                'paper_cited_code_review_status': code_review['status'] if code_review else None,
                **({'source_replay_evidence_status': replay_evidence['status']}
                   if replay_evidence else {}),
                'physical_pdf_page': addendum['physical_pdf_page'],
                'equation_number': addendum['equation_number'],
                'status': 'SOURCE_ANCHORED_CONDITIONAL_SUBCLAIM',
                'next_action': addendum.get('next_action'),
            })
        if source_id in SOURCE_OVERRIDES:
            if not receipt_path:
                raise ValueError(f'{source_id}: source-checked route lacks receipt')
            routes = SOURCE_OVERRIDES[source_id]
            basis = 'SOURCE_CHECKED_PARTIAL_THEORY'
            route_semantics = 'JOINT_PARTIAL_SOURCE_ROUTE'
            specific_dependencies = SOURCE_SPECIFIC_DEPENDENCIES[source_id]
        elif source_id in workflow_reviews:
            review_spec = workflow_reviews[source_id]
            routes = review_spec['routes']
            basis = 'SOURCE_REVIEWED_ELIGIBLE_WORKFLOW'
            route_semantics = 'ORIGINAL_PAGE_REVIEWED_PARTIAL_WORKFLOW_ROUTE'
            specific_dependencies = review_spec['dependencies']
        elif exclusion:
            routes = []
            basis = 'SOURCE_REVIEWED_WORKFLOW_INELIGIBLE'
            route_semantics = 'NO_STANDALONE_PAPER_THEORY'
            specific_dependencies = []
        elif row.get('primary_subfield'):
            routes = SUBFIELDS[row['primary_subfield']]
            basis = 'TOPIC_LABEL_CANDIDATE_ONLY'
            route_semantics = 'ALTERNATIVES_REQUIRE_SOURCE_SELECTION'
            specific_dependencies = []
        elif any(owner in owner_fields for owner in row.get('owner_problem_ids', [])):
            routes = sorted({route for owner in row['owner_problem_ids']
                             if owner in owner_fields
                             for route in FIELD_ROUTES[owner_fields[owner]]})
            basis = 'EARTH_CHALLENGE_OWNER_FIELD_CANDIDATE'
            route_semantics = 'ALTERNATIVES_REQUIRE_SOURCE_SELECTION'
            specific_dependencies = []
        else:
            routes = []
            basis = 'UNROUTED_SOURCE_REVIEW_REQUIRED'
            route_semantics = 'NO_ROUTE_SELECTED'
            specific_dependencies = []
        # Only the complete-theory verifier can set completion.
        if (row['complete_paper_theory_proof_verified'] and
                source_id not in COMPLETE_THEORY_REVIEWS):
            raise ValueError(f'{source_id}: completion requires audited source-specific closure evidence')
        closure = dependency_closure([*routes, *specific_dependencies])
        if any(set(item['source_checked_dependency_ids']) - closure for item in addenda):
            raise ValueError(f'{source_id}: proof addendum dependency absent from source route')
        if exclusion:
            workflow_status = exclusion['status']
        elif (basis == 'SOURCE_CHECKED_PARTIAL_THEORY' or
                reviewed_workflow_evidence or any(
                    item['scientific_workflow_screen'] == 'ELIGIBLE_SOURCE_CHECKED_WORKFLOW'
                    for item in addenda)):
            workflow_status = 'ELIGIBLE_SOURCE_CHECKED_WORKFLOW'
        else:
            workflow_status = 'SOURCE_WORKFLOW_SCREEN_PENDING'
        record = {
            'source_id': source_id,
            'doi_family': row.get('doi_family'),
            'cross_doi_title_candidate_fingerprint_sha256':
                cross_title['title_fingerprint_sha256'] if cross_title else None,
            'cross_doi_title_candidate_index_path':
                'cross_doi_title_candidates.json' if cross_title else None,
            'exact_original_pdf_document_version_sha256': sorted(
                {*exact_pdf_versions, *([reviewed_version_sha] if reviewed_version_sha else [])}),
            'paper_family_identity_evidence_status': (
                'EXACT_ORIGINAL_PDF_DOCUMENT_VERSION_VERIFIED'
                if exact_pdf_versions else
                'ORIGINAL_EXCLUDED_SOURCE_DOCUMENT_VERIFIED'
                if exclusion else
                'CROSS_DOI_TITLE_MATCH_REVIEW_REQUIRED'
                if cross_title else
                'ORIGINAL_REVIEWED_DOI_DOCUMENT_VERSION_VERIFIED'
                if reviewed_version_sha else
                'PAPER_PDF_DOI_TEXT_MATCH_RECORDED'
                if (row.get('canonical_doi_printed_in_pdf') is True and
                    row.get('paper_pdf_path') and
                    row.get('new_openalex_pdf_recovery_status') ==
                        'TITLE_AND_PDF_STRUCTURE_VERIFIED') else
                'TITLE_KEY_ONLY_UNVERIFIED'
                if row.get('doi_family', '').startswith('title:') else
                'DOI_KEY_METADATA_ONLY'),
            'paper_family_next_action': (
                'RECONCILE_DOI_ALIAS_MANUSCRIPT_SUPPLEMENT_AND_CODE_VERSION'
                if exact_pdf_versions else
                'CHECK_ORIGINAL_TITLE_SUBTITLE_AUTHORS_AND_DOI_BEFORE_MERGE'
                if cross_title else
                'VERIFY_SOURCE_IDENTITY_AND_VERSION_WITH_ORIGINAL'
                if row.get('doi_family', '').startswith('title:') and not exclusion else
                None),
            'owner_problem_ids': row.get('owner_problem_ids', []),
            'record_origin': row['record_origin'],
            'screen_category': row['screen_category'],
            'scientific_workflow_review_status': workflow_status,
            'scientific_workflow_exclusion': exclusion,
            'primary_subfield': row.get('primary_subfield'),
            'route_ids': routes,
            'source_checked_partial_specific_dependency_ids':
                specific_dependencies,
            'route_selection_semantics': route_semantics,
            'candidate_shared_dependency_ids': sorted(
                name for name in closure
                if NODES[name]['kind'] not in ('paper_route', 'paper_assumption')),
            'candidate_fundamental_dependency_ids': sorted(
                name for name in closure
                if NODES[name]['kind'] in ('fundamental_law', 'classical_limit')),
            'candidate_continuum_balance_dependency_ids': sorted(
                name for name in closure
                if NODES[name]['kind'] == 'continuum_balance'),
            'candidate_paper_assumption_types': sorted(
                name for name in closure
                if NODES[name]['kind'] == 'paper_assumption'),
            'routing_basis': basis,
            'source_theory_receipt_path_in_external_corpus': receipt_path,
            'source_theory_receipt_sha256': receipt_sha,
            'original_pdf_path_in_external_corpus': original_pdf_path,
            'original_pdf_sha256': original_pdf_sha,
            'source_checked_partial_assumption_evidence': assumption_evidence,
            'source_checked_proof_addenda': addenda,
            'source_reviewed_workflow_path_in_external_corpus': review_path,
            'source_reviewed_workflow_sha256': review_sha,
            'source_reviewed_workflow_evidence': reviewed_workflow_evidence,
            'source_proof_text_lead_index_path_in_external_corpus':
                'source_proof_text_leads.jsonl.gz' if text_lead else None,
            'candidate_dependency_text_lead_node_ids':
                sorted(text_lead['candidate_dependency_text_leads']) if text_lead else [],
            'method_heading_physical_pages_from_unverified_text':
                text_lead['method_heading_physical_pages'] if text_lead else [],
            'candidate_method_physical_pages_from_unverified_text': sorted({
                page['physical_pdf_page']
                for page in method_lead['candidate_pages']}) if method_lead else [],
            'candidate_equation_physical_pages_from_unverified_text': sorted({
                lead['physical_pdf_page']
                for lead in equation_lead['equation_text_leads']}) if equation_lead else [],
            'candidate_premise_kind_pages_from_unverified_text': {
                kind: sorted({lead['physical_pdf_page'] for lead in leads})
                for kind, leads in sorted(premise_lead['premise_and_workflow_text_leads'].items())
                if leads} if premise_lead else {},
            'source_proof_text_lead_status':
                'UNVERIFIED_TEXT_LEADS_ONLY' if text_lead else None,
            'paper_specific_domain_composition_initial_boundary_coupling_fully_bound': False,
            'complete_mathematical_theory_proof_verified': False,
            'complete_fundamental_to_paper_lean_proof_verified': False,
            'next_action': next((item['next_action'] for item in reversed(addenda)
                                 if item['next_action']),
                                'RETAIN_SUPPORTING_SOURCE_EVIDENCE' if exclusion else
                                review_next_action or row['next_action']),
        }
        records.append(record)
        if source_id in pending_evidence:
            record['staged_evidence_paths_pending_admission'] = pending_evidence[source_id]
            record['next_action'] = 'BIND_STAGED_SOURCE_PROOF_EVIDENCE'
        if source_id in COMPLETE_THEORY_REVIEWS:
            if source_id in pending_evidence:
                raise ValueError(f'{source_id}: complete theory has staged source evidence')
            completion_candidates.append((record, COMPLETE_THEORY_REVIEWS[source_id], closure))
        for dependency in closure:
            potential_reuse[dependency] += 1
            if basis == 'SOURCE_CHECKED_PARTIAL_THEORY':
                source_checked_reuse[dependency] += 1
        routing[basis] += 1
        status[row['screen_category']] += 1
        pdf_status[row.get('new_openalex_pdf_recovery_status') or 'MISSING'] += 1
        if row.get('primary_subfield'):
            subfields[row['primary_subfield']] += 1
    lean_catalog_path = REPO / 'lean/GeoLean/Proof/EarthChallengeDependencyCatalog.lean'
    lean_catalog = generated_lean_catalog()
    if completion_candidates:
        write_or_check(lean_catalog_path, lean_catalog, args.check)
        completions = verified_completions(REPO, args.corpus_root, completion_candidates, NODES)
        for record, _, _ in completion_candidates:
            record['complete_theory_evidence'] = completions[record['source_id']]
            record['paper_specific_domain_composition_initial_boundary_coupling_fully_bound'] = True
            record['complete_mathematical_theory_proof_verified'] = True
            record['complete_fundamental_to_paper_lean_proof_verified'] = (
                'physical_basis' in record['complete_theory_evidence'])
            record['next_action'] = 'RETAIN_PROOF_EVIDENCE_FOR_INDEPENDENT_SCICERT_VALIDATION'
    raw_register = b''.join(encoded(record) for record in records)
    family_members = collections.defaultdict(list)
    for record in records:
        if record['doi_family']:
            family_members[record['doi_family']].append(record)
    duplicate_families = []
    payload_cache = {}
    for family_id, members in sorted(family_members.items()):
        if len(members) < 2:
            continue
        pdf_groups = collections.defaultdict(list)
        for member in members:
            for pdf_hash in verified_pdf_hashes(args.corpus_root,
                                                member['source_id'], payload_cache):
                pdf_groups[pdf_hash].append(member['source_id'])
        identical_pdf_groups = [
            {'sha256': pdf_hash, 'source_ids': sorted(source_ids)}
            for pdf_hash, source_ids in sorted(pdf_groups.items())
            if len(source_ids) >= 2
        ]
        duplicate_families.append({
            'doi_family': family_id,
            'source_ids': [member['source_id'] for member in members],
            'candidate_routes_by_source': {
                member['source_id']: member['route_ids'] for member in members},
            'route_sets_disagree': len({tuple(member['route_ids'])
                                        for member in members}) > 1,
            'verified_identical_original_pdf_groups': identical_pdf_groups,
            'same_paper_version_verified': False,
        })
    buffer = io.BytesIO()
    with gzip.GzipFile(filename='', mode='wb', fileobj=buffer, mtime=0) as stream:
        stream.write(raw_register)
    compressed = buffer.getvalue()
    shared_proof_evidence = {}
    pending_shared_evidence = collections.defaultdict(list)
    checked_shared_receipts = collections.defaultdict(list)
    for dependency_id, paths in sorted(SHARED_PROOF_RECEIPTS.items()):
        if dependency_id not in NODES:
            raise ValueError(f'{dependency_id}: unknown shared proof dependency')
        shared_proof_evidence[dependency_id] = []
        for shared_receipt_path in paths:
            if (shared_receipt_path in STAGED_SHARED_PROOF_RECEIPTS and
                    not (args.corpus_root / shared_receipt_path).exists()):
                pending_shared_evidence[dependency_id].append(shared_receipt_path)
                continue
            shared_receipt_raw = (args.corpus_root / shared_receipt_path).read_bytes()
            shared_receipt = json.loads(shared_receipt_raw)
            lean_output = (args.corpus_root /
                shared_receipt['lean_output_path_in_external_corpus']).read_bytes()
            audit_log = shared_receipt.get('axiom_audit_log')
            audit_output = ((args.corpus_root / audit_log['path']).read_bytes()
                            if audit_log else lean_output)
            printed = printed_lean_axioms(audit_output)
            expected_declarations = (set(shared_receipt['theorems']) |
                set(shared_receipt.get('definitions', [])))
            if (shared_receipt['status'] !=
                    'KERNEL_CHECKED_SHARED_CONDITIONAL_SUBCLAIM' or
                    shared_receipt['module_path_in_geolean'] not in [
                        f"lean/{module.replace('.', '/')}.lean"
                        for module in NODES[dependency_id]['lean_modules']] or
                    digest((REPO / shared_receipt['module_path_in_geolean']).read_bytes()) !=
                    shared_receipt['module_sha256'] or
                    digest(lean_output) != shared_receipt['lean_output_sha256'] or
                    (audit_log and digest(audit_output) != audit_log['sha256']) or
                    set(printed) != expected_declarations or
                    not matches_axiom_inventory(shared_receipt, 'reported_axioms',
                                                expected_declarations, printed) or
                    shared_receipt['complete_paper_theory_proof_verified'] or
                    shared_receipt['full_scicert_certificate_issued']):
                raise ValueError(f'{dependency_id}: shared proof evidence drift')
            shared_proof_evidence[dependency_id].append({
                'path_in_external_corpus': shared_receipt_path,
                'sha256': digest(shared_receipt_raw),
                'status': shared_receipt['status'],
                'theorems': shared_receipt['theorems'],
            })
            checked_shared_receipts[dependency_id].append(shared_receipt_path)
    aggregate_receipt_count = check_registered_aggregate_imports(
        args.corpus_root, source_proof_addenda, checked_shared_receipts)
    catalog = {
        'format': 'geolean-earth-challenge-proof-relationship-catalog/1',
        'generated_lean_module': 'GeoLean.Proof.EarthChallengeDependencyCatalog',
        'edge_meaning': 'claim requires prerequisite; a catalog edge is an obligation, not an established theorem',
        'nodes': NODES,
        'shared_conditional_proof_evidence': shared_proof_evidence,
        'openalex_primary_subfield_candidate_routes': SUBFIELDS,
        'earth_challenge_owner_field_candidate_routes': FIELD_ROUTES,
        'source_checked_partial_route_overrides': SOURCE_OVERRIDES,
        'source_checked_partial_specific_dependency_overrides':
            SOURCE_SPECIFIC_DEPENDENCIES,
        'source_reviewed_eligible_workflow_routes': workflow_reviews,
        'staged_evidence_paths_pending_admission_by_source': pending_evidence,
        'staged_shared_receipts_pending_admission_by_node': pending_shared_evidence,
        'source_reviewed_workflow_exclusions': WORKFLOW_EXCLUSIONS,
        'paper_assumption_types_select_only_when_applicable': [
            key for key, item in NODES.items() if item['kind'] == 'paper_assumption'],
    }
    summary = {
        'format': 'geolean-earth-challenge-proof-relationship-snapshot/1',
        'source_register_external_relative_path': 'geoscience_goal_register.jsonl',
        'source_register_sha256': digest(source_raw),
        'cross_doi_title_candidate_index_sha256': digest(cross_title_raw),
        'cross_doi_title_family_evidence_counts': {
            key: cross_title_summary[key] for key in (
                'cross_doi_normalized_title_groups',
                'records_in_cross_doi_title_groups',
                'verified_identical_original_pdf_byte_groups',
                'records_in_verified_identical_pdf_byte_groups',
                'title_only_groups_remain_unresolved')},
        'source_proof_text_lead_index_gzip_sha256': digest(text_lead_raw),
        'source_proof_text_lead_records': len(text_lead_rows),
        'source_method_page_candidate_index_sha256': method_lead_sha,
        'source_equation_text_lead_index_sha256': equation_lead_sha,
        'source_physics_premise_text_lead_index_sha256': premise_lead_sha,
        'shared_conditional_proof_evidence_receipts':
            sum(len(items) for items in shared_proof_evidence.values()),
        'unverified_page_lead_coverage_counts': {
            'page_preserving_text': sum(bool(r['source_proof_text_lead_status'])
                                        for r in records),
            'method_candidate': sum(bool(r['candidate_method_physical_pages_from_unverified_text'])
                                    for r in records),
            'equation_candidate': sum(bool(r['candidate_equation_physical_pages_from_unverified_text'])
                                      for r in records),
            'premise_candidate': sum(bool(r['candidate_premise_kind_pages_from_unverified_text'])
                                     for r in records),
            'dependency_word_candidate': sum(bool(r['candidate_dependency_text_lead_node_ids'])
                                             for r in records),
        },
        'earth_challenge_owner_catalog_external_relative_path': 'challenges/catalog.json',
        'earth_challenge_owner_catalog_sha256': digest(owner_catalog_raw),
        'paper_records': len(records),
        'unique_doi_families_present': len({r['doi_family'] for r in records
                                            if r['doi_family']}),
        'duplicate_doi_family_count': len(duplicate_families),
        'records_in_duplicate_doi_families': sum(len(f['source_ids'])
                                                 for f in duplicate_families),
        'duplicate_families_with_candidate_route_disagreement':
            sum(f['route_sets_disagree'] for f in duplicate_families),
        'duplicate_families_with_verified_identical_original_pdf_bytes':
            sum(bool(f['verified_identical_original_pdf_groups'])
                for f in duplicate_families),
        'verified_identical_original_pdf_byte_groups':
            sum(len(f['verified_identical_original_pdf_groups'])
                for f in duplicate_families),
        'route_node_count': sum(node['kind'] == 'paper_route' for node in NODES.values()),
        'shared_dependency_node_count': sum(node['kind'] != 'paper_route' for node in NODES.values()),
        'reusable_shared_dependency_node_count': sum(
            node['kind'] not in ('paper_route', 'paper_assumption')
            for node in NODES.values()),
        'paper_assumption_type_count': sum(
            node['kind'] == 'paper_assumption' for node in NODES.values()),
        'generated_lean_catalog_sha256': digest(generated_lean_catalog()),
        'routing_basis_counts': dict(sorted(routing.items())),
        'screen_category_counts': dict(sorted(status.items())),
        'scientific_workflow_review_status_counts': dict(sorted(collections.Counter(
            row['scientific_workflow_review_status'] for row in records).items())),
        'source_anchored_open_issue_count': sum(len(item['open_issues'])
            for row in records for item in row['source_checked_proof_addenda']),
        'pdf_recovery_status_counts': dict(sorted(pdf_status.items())),
        'topic_subfield_counts': dict(sorted(subfields.items())),
        'potential_route_reuse_count_by_node': dict(sorted(potential_reuse.items())),
        'source_checked_partial_route_reuse_count_by_node':
            dict(sorted(source_checked_reuse.items())),
        'source_checked_partial_theory_receipts': sum(bool(r['source_theory_receipt_path_in_external_corpus'])
                                                       for r in records),
        'source_checked_proof_addenda': sum(len(r['source_checked_proof_addenda'])
                                            for r in records),
        'registered_proof_receipts_in_aggregate': aggregate_receipt_count,
        'source_reviewed_eligible_workflows': sum(
            bool(r['source_reviewed_workflow_path_in_external_corpus']) for r in records),
        'source_checked_original_pdfs_sha256_verified': sum(
            r['routing_basis'] == 'SOURCE_CHECKED_PARTIAL_THEORY' and
            bool(r['original_pdf_sha256']) for r in records),
        'source_reviewed_workflow_original_pdfs_sha256_verified': sum(
            r['routing_basis'] == 'SOURCE_REVIEWED_ELIGIBLE_WORKFLOW' and
            bool(r['original_pdf_sha256']) for r in records),
        'complete_mathematical_theory_proofs': sum(
            r['complete_mathematical_theory_proof_verified'] for r in records),
        'complete_physics_only_paper_families': len({
            r['complete_theory_evidence']['canonical_family'] for r in records
            if r['complete_fundamental_to_paper_lean_proof_verified']}),
        'complete_fundamental_to_paper_lean_proofs': sum(r['complete_fundamental_to_paper_lean_proof_verified']
                                                         for r in records),
        'complete_distinct_paper_families': len({
            r['complete_theory_evidence']['canonical_family'] for r in records
            if r['complete_mathematical_theory_proof_verified']}),
        'all_paper_specific_dependencies_extracted': False,
        'register_uncompressed_sha256': digest(raw_register),
        'register_gzip_sha256': digest(compressed),
    }
    write_or_check(OUT / 'proof_relationship_catalog.json',
                   json.dumps(catalog, ensure_ascii=False, indent=2,
                              sort_keys=True).encode() + b'\n', args.check)
    write_or_check(OUT / 'paper_routes.jsonl.gz', compressed, args.check)
    write_or_check(lean_catalog_path, lean_catalog, args.check)
    write_or_check(OUT / 'duplicate_doi_families.json',
                   json.dumps(duplicate_families, ensure_ascii=False, indent=2,
                              sort_keys=True).encode() + b'\n', args.check)
    write_or_check(OUT / 'snapshot.json',
                   json.dumps(summary, ensure_ascii=False, indent=2,
                              sort_keys=True).encode() + b'\n', args.check)
    trace = register_summary(OUT, DependencyGraph(catalog), catalog)
    write_or_check(OUT / 'physics_trace_summary.json',
                   (json.dumps(trace, indent=2, sort_keys=True) + '\n').encode(), args.check)
    print(json.dumps({key: summary[key] for key in
                      ('paper_records', 'routing_basis_counts',
                       'source_checked_partial_theory_receipts', 'complete_mathematical_theory_proofs',
                       'complete_fundamental_to_paper_lean_proofs')}, sort_keys=True))


if __name__ == '__main__':
    main()
