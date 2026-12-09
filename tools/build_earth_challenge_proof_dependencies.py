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

from index_earth_challenge_cross_doi_titles import assets_for_source, file_sha, title_key

REPO = Path(__file__).resolve().parents[1]
OUT = REPO / 'provenance/earth-challenge'
DEFAULT_CORPUS = Path('/Volumes/KINGSTON/earth_challenge_experiments')
EARTH_PROJECT_CATALOG = Path('/Users/grantboquet/git/earth_challenge/challenges/catalog.json')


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
        'GeoLean.Physics.MaxwellChargeContinuity',
        'GeoLean.Physics.MaxwellContinuumCharge',
        'GeoLean.Physics.MagnetostaticLaplace'], status='SCOPED_LEAN_SUBCLAIM'),
    'ROOT_THERMODYNAMICS': node('fundamental_law', modules=[
        'GeoLean.Physics.ThermodynamicPair',
        'GeoLean.Continuum.SpatialEntropyBalance'], status='SCOPED_LEAN_SUBCLAIM'),
    'ROOT_RELATIVITY': node('fundamental_law', modules=[
        'GeoLean.Physics.LorentzInterval'], status='SCOPED_LEAN_SUBCLAIM'),
    'ROOT_STANDARD_MODEL': node('fundamental_law'),
    'ROOT_LOCAL_MASS_CONSERVATION': node('fundamental_law',
        status='STARTING_PHYSICS_LAW_ASSUMED'),
    'ROOT_LOCAL_LINEAR_MOMENTUM_CONSERVATION': node('fundamental_law',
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
         'GeoLean.Dynamics.OpenSWPCFieldToBox'], 'SHARED_BRIDGE_PARTIAL'),
    'BALANCE_ANGULAR_MOMENTUM': node('continuum_balance',
        ['ROOT_LOCAL_ANGULAR_MOMENTUM_CONSERVATION',
         'INPUT_DOMAIN_GEOMETRY',
         'BRIDGE_LOCAL_CONSERVATION_TO_BOX'],
        ['GeoLean.Continuum.LocalFieldToBoxBalance'],
        'SHARED_BRIDGE_PARTIAL'),
    'BALANCE_ENERGY_ENTROPY': node('continuum_balance',
        ['ROOT_THERMODYNAMICS', 'ROOT_LOCAL_ENERGY_CONSERVATION',
         'BRIDGE_LOCAL_CONSERVATION_TO_BOX'],
        ['GeoLean.Continuum.LocalFieldToBoxBalance',
         'GeoLean.Continuum.CoupledEnergy',
         'GeoLean.Continuum.SpatialEntropyBalance'], 'SHARED_BRIDGE_PARTIAL'),
    'BALANCE_CHARGE': node('continuum_balance',
        ['ROOT_MAXWELL', 'BRIDGE_LOCAL_CONSERVATION_TO_BOX'],
        ['GeoLean.Continuum.LocalFieldToBoxBalance',
         'GeoLean.Physics.MaxwellChargeContinuity',
         'GeoLean.Physics.MaxwellContinuumCharge'], 'SHARED_BRIDGE_PARTIAL'),
    'BALANCE_CHEMICAL_SPECIES': node('continuum_balance',
        ['BALANCE_CLASSICAL_MASS', 'ROOT_LOCAL_ELEMENTAL_CONSERVATION',
         'INPUT_COMPOSITION', 'BRIDGE_LOCAL_CONSERVATION_TO_BOX'],
        ['GeoLean.Continuum.LocalFieldToBoxBalance',
         'GeoLean.Continuum.SpeciesReactionInvariant',
         'GeoLean.Coupling.ReactionConstitutiveBalance'],
        'SHARED_BRIDGE_PARTIAL'),
    'APPROX_NEWTONIAN_GRAVITY': node('approximation',
        ['ROOT_RELATIVITY',
         'INPUT_DOMAIN_GEOMETRY', 'INPUT_REGIME_SCALE']),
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
         'GeoLean.Physics.IsotropicElasticWaves'], 'SHARED_BRIDGE_PARTIAL'),
    'APPROX_QUASISTATIC_EM': node('approximation',
        ['ROOT_MAXWELL', 'BALANCE_CHARGE', 'INPUT_CONSTITUTIVE_LAW',
         'INPUT_REGIME_SCALE', 'INPUT_BOUNDARY_CONDITION'],
        ['GeoLean.Physics.SimPEGMaxwellElimination'], 'SHARED_BRIDGE_PARTIAL'),
    'APPROX_FLUID_HYDROSTATIC': node('approximation',
        ['BALANCE_CLASSICAL_MASS', 'BALANCE_LINEAR_MOMENTUM',
         'BALANCE_ENERGY_ENTROPY', 'APPROX_NEWTONIAN_GRAVITY',
         'BRIDGE_LOCAL_CONSERVATION_TO_1D_CELL',
         'INPUT_REGIME_SCALE',
         'INPUT_DOMAIN_GEOMETRY', 'INPUT_BOUNDARY_CONDITION'],
        ['GeoLean.Dynamics.ThetisHydrostaticPressure'], 'SHARED_BRIDGE_PARTIAL'),
    'APPROX_POROUS_FLOW': node('approximation',
        ['BALANCE_CLASSICAL_MASS', 'INPUT_CONSTITUTIVE_LAW',
         'INPUT_DOMAIN_GEOMETRY', 'INPUT_BOUNDARY_CONDITION'],
        ['GeoLean.Hydrogeology.DarcyTravel'], 'SHARED_BRIDGE_PARTIAL'),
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
        status='UNIMPLEMENTED'),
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
        ['INPUT_INITIAL_CONDITION', 'INPUT_REGIME_SCALE'],
        ['GeoLean.Dynamics.ValidatedEvolution'], 'SHARED_BRIDGE_PARTIAL'),
    'METHOD_UNCERTAINTY_OBSERVATION': node('numerical_method',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE',
         'INPUT_SAMPLING_DEPENDENCE'],
        ['GeoLean.Statistics.JointRisk'], 'SHARED_BRIDGE_PARTIAL'),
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
    'ROUTE_PLANETARY': node('paper_route',
        ['INPUT_DOMAIN_GEOMETRY', 'INPUT_COMPOSITION']),
    'ROUTE_POLLUTION': node('paper_route',
        ['BALANCE_CHEMICAL_SPECIES', 'INPUT_COMPOSITION',
         'INPUT_COUPLING']),
    'ROUTE_PALEONTOLOGY': node('paper_route',
        ['INPUT_DOMAIN_GEOMETRY', 'INPUT_OBSERVATION_OPERATOR']),
    'ROUTE_ASTROPARTICLE': node('paper_route',
        ['ROOT_QUANTUM', 'ROOT_RELATIVITY', 'ROOT_STANDARD_MODEL',
         'INPUT_DOMAIN_GEOMETRY', 'INPUT_OBSERVATION_OPERATOR']),
    'ROUTE_INVERSE_METHOD': node('paper_route',
        ['INPUT_OBSERVATION_OPERATOR', 'INPUT_REGIME_SCALE']),
}

# This is an open-proof register, not evidence that the listed modules prove
# their entire node. Every shared type retains its next missing dependency.
OPEN_OBLIGATIONS = {
    'ROOT_QUANTUM': 'Formalize the applicable many-body or field model and its scale limit; current two-state norm lemma is scoped.',
    'ROOT_MAXWELL': 'Bind the differential Ampere-Maxwell and Gauss premises to actual fields with justified temporal/spatial derivative interchange; extend the charge theorem to weak fields and material interfaces.',
    'ROOT_THERMODYNAMICS': 'Bind the spatial entropy ledger to actual energy/heat fields and constitutive production; formalize material state, phase regimes and the full first/second-law coupling.',
    'ROOT_RELATIVITY': 'Formalize the field equations and controlled weak-field limit where a paper invokes gravity.',
    'ROOT_STANDARD_MODEL': 'No Standard Model field theory or controlled coarse-graining proof is formalized.',
    'ROOT_LOCAL_MASS_CONSERVATION': 'Bind the paper material species, transport frame and local continuity equation to a source anchor.',
    'ROOT_LOCAL_LINEAR_MOMENTUM_CONSERVATION': 'Bind the paper force density, stress tensor, frame and local momentum equation.',
    'ROOT_LOCAL_ANGULAR_MOMENTUM_CONSERVATION': 'Bind angular momentum and couple-stress assumptions; prove stress symmetry where used.',
    'ROOT_LOCAL_ENERGY_CONSERVATION': 'Bind the energy definition, heat/work fluxes, source terms and reference frame.',
    'ROOT_LOCAL_ELEMENTAL_CONSERVATION': 'Bind the conserved elements, stoichiometry, species fluxes and reaction sources.',
    'LIMIT_CLASSICAL_CONTINUUM': 'Prove a controlled coarse-grained limit for the selected species, frame and scale; no universal limit is available.',
    'BRIDGE_LOCAL_CONSERVATION_TO_1D_CELL': 'Extend the fixed-interval result to moving boundaries and justify time differentiation under the integral.',
    'BRIDGE_LOCAL_CONSERVATION_TO_BOX': 'Extend the rectangular smooth-field divergence result to curved/moving domains and material interfaces.',
    'BRIDGE_MOVING_UPPER_LIMIT': 'Bind paper regularity witnesses; extend the dominated one-sided result to two moving boundaries, curved domains, interfaces and weak fields.',
    'BRIDGE_TIME_DERIVATIVE_TO_INVENTORY': 'Extend the fixed-box dominated derivative result to moving domains, weak solutions and paper-specific regularity.',
    'BRIDGE_EXACT_BALANCE_TO_NUMERICAL_RESIDUAL': 'Derive paper-specific storage, flux and source error budgets from the adopted discretization and solver.',
    'BRIDGE_TIME_FIELD_TO_NUMERICAL_RESIDUAL': 'Bind a source-specific field law and prove numerical rate, flux and source error bounds for the actual solver.',
    'BALANCE_CLASSICAL_MASS': 'Bind a typed density, flux, source and geometry; distinguish steady, transient, weak and moving-domain regimes.',
    'BALANCE_TIME_DEPENDENT_MASS_INVENTORY': 'Bind source-specific density, velocity, mass source and dominated regularity; extend to moving domains and interfaces.',
    'BALANCE_LINEAR_MOMENTUM': 'Connect the stress-divergence and body-force field law to multidimensional traction fluxes.',
    'BALANCE_ANGULAR_MOMENTUM': 'Prove the tensor angular-momentum balance and paper-specific torque/interface conditions.',
    'BALANCE_ENERGY_ENTROPY': 'Bind the proved entropy inequality and generic energy box law to source-specific material, heat/work flux, interfaces and production closure.',
    'BALANCE_CHARGE': 'Bind the proved 3-D box charge balance to source-specific current, charge, boundary/interface laws and any material or numerical approximation.',
    'BALANCE_CHEMICAL_SPECIES': 'Prove species and elemental invariants for the chosen reaction network and transport closure.',
    'APPROX_NEWTONIAN_GRAVITY': 'Prove the weak-field, low-speed limit with an explicit bound on omitted relativistic terms.',
    'APPROX_RADIATIVE_TRANSFER': 'Derive absorption, emission and scattering transfer under stated electromagnetic/material regimes.',
    'APPROX_SHALLOW_ICE_SHELF': 'Prove depth integration, stress scaling, Glen/Weertman closure, moving boundary and grounding-line conditions.',
    'APPROX_ELASTIC_WAVES': 'Connect the 3-D constant-coefficient small-strain stress identity to actual differentiable fields; add heterogeneous coefficients, interfaces, anisotropy, attenuation and source-specific regimes.',
    'APPROX_QUASISTATIC_EM': 'Bound neglected displacement current and bind conductivity, permeability and boundary conditions.',
    'APPROX_FLUID_HYDROSTATIC': 'Bound vertical-acceleration terms and bind density, free surface, pressure boundary and stratification.',
    'APPROX_POROUS_FLOW': 'Bind permeability/porosity, multiphase closure and heterogeneous boundary/interface conditions.',
    'APPROX_REACTIVE_TRANSPORT': 'Bind reaction kinetics/equilibrium and prove positivity and mass preservation for coupled transport.',
    'APPROX_SEDIMENT_TRANSPORT': 'Bind entrainment/deposition thresholds, grain mixture law and moving-bed regime.',
    'APPROX_ECOLOGICAL_PROCESS': 'No source-specific biological mechanism, state variables or closure has a reusable proof interface.',
    'APPROX_GEOCHRONOLOGY': 'No source-specific decay/preservation and clock-calibration law is formally linked to observations.',
    'METHOD_FINITE_VOLUME': 'Prove paper flux consistency, stability, convergence, mesh geometry and each numerical error budget.',
    'METHOD_FINITE_ELEMENT': 'Bind weak form, element spaces, quadrature, solver and a posteriori reliability to the paper PDE.',
    'METHOD_TIME_EVOLUTION': 'Bind time integrator and step regime; prove stability and accumulated temporal error.',
    'METHOD_UNCERTAINTY_OBSERVATION': 'Bind observation operator, dependence structure, calibration and scientifically justified tolerance.',
}

for name, obligation in OPEN_OBLIGATIONS.items():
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
                           'BRIDGE_MOVING_UPPER_LIMIT', 'METHOD_FINITE_ELEMENT',
                           'METHOD_TIME_EVOLUTION'],
    'OA-GEO-W2946141553': ['APPROX_SHALLOW_ICE_SHELF',
                           'METHOD_TIME_EVOLUTION',
                           'METHOD_UNCERTAINTY_OBSERVATION'],
    'OA-GEO-W3141646501': ['INPUT_CONSTITUTIVE_LAW',
                           'INPUT_REGIME_SCALE'],
    'OA-GEO-W4315588586': ['APPROX_SEDIMENT_TRANSPORT'],
    'OA-GEO-W4387494495': ['ROOT_MAXWELL'],
    'OA-GEO-W7160082619': ['BALANCE_LINEAR_MOMENTUM',
                           'BALANCE_ENERGY_ENTROPY',
                           'METHOD_TIME_EVOLUTION'],
}

# Additive source-anchored proof evidence lives with the corpus, not in Git.
# These receipts supplement the immutable primary source-theory receipts.
SOURCE_PROOF_ADDENDA = {
    'OA-GEO-W2738226874': [
        'references/OA-GEO-W2738226874/openswpc_field_to_box_addendum.json',
        'references/OA-GEO-W2738226874/openswpc_eq5_elastic_decomposition_addendum.json',
        'references/OA-GEO-W2738226874/openswpc_eq6_memory_cn_addendum.json'],
    'OA-GEO-W2770840879': [
        'references/OA-GEO-W2770840879/thetis_moving_surface_addendum.json'],
}

SHARED_PROOF_RECEIPTS = {
    'BALANCE_ENERGY_ENTROPY': [
        'proof_evidence/shared/spatial_entropy_balance.json'],
    'BALANCE_CHARGE': [
        'proof_evidence/shared/maxwell_continuum_charge.json'],
    'BALANCE_CHEMICAL_SPECIES': [
        'proof_evidence/shared/species_reaction_invariant.json'],
    'APPROX_ELASTIC_WAVES': [
        'proof_evidence/shared/isotropic_elastic_displacement.json'],
}


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def printed_lean_axioms(raw):
    return {
        theorem.decode(): {item.strip() for item in axioms.decode().split(',')}
        for theorem, axioms in re.findall(
            rb"'([^']+)' depends on axioms: \[([^\]]+)\]", raw, re.DOTALL)
    }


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
                   *SOURCE_OVERRIDES.values()]:
        if any(NODES[route]['kind'] != 'paper_route' for route in routes):
            raise ValueError(f'non-route assigned to paper: {routes}')
    if set(SOURCE_SPECIFIC_DEPENDENCIES) != set(SOURCE_OVERRIDES):
        raise ValueError('source-specific dependency and route overrides differ')
    if not set(SOURCE_PROOF_ADDENDA) <= set(SOURCE_OVERRIDES):
        raise ValueError('source proof addendum lacks a source-checked route')
    for dependencies in SOURCE_SPECIFIC_DEPENDENCIES.values():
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
        'import GeoLean.Proof.DependencyRelations',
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
                  '  prerequisite ∈ prerequisites claim',
                  '', 'def rank : Node → Nat'])
    lines.extend(f'  | .{name} => {rank(name)}' for name in names)
    lines.extend([
        '',
        'set_option maxHeartbeats 800000 in',
        'theorem direct_rank_decreases :',
        '    ∀ claim prerequisite, requires claim prerequisite →',
        '      rank prerequisite < rank claim := by',
        '  intro claim',
        '  cases claim <;> simp [requires, prerequisites, rank]',
        '',
        'theorem no_dependency_cycle (claim : Node) :',
        '    ¬DependencyRelations.Depends requires claim claim :=',
        '  DependencyRelations.no_dependency_cycle rank direct_rank_decreases claim',
        '',
        '#print axioms no_dependency_cycle',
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
    if not set(SOURCE_OVERRIDES) <= set(by_id):
        raise ValueError('source-checked route override absent from corpus')
    records = []
    routing = collections.Counter()
    status = collections.Counter()
    subfields = collections.Counter()
    pdf_status = collections.Counter()
    potential_reuse = collections.Counter()
    source_checked_reuse = collections.Counter()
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
        addenda = []
        for addendum_path in SOURCE_PROOF_ADDENDA.get(source_id, []):
            addendum_raw = (args.corpus_root / addendum_path).read_bytes()
            addendum = json.loads(addendum_raw)
            if addendum.get('source_id') != source_id:
                raise ValueError(f'{source_id}: proof addendum source ID mismatch')
            if (not addendum.get('original_pdf_path') or
                    not addendum.get('original_pdf_sha256') or
                    digest((args.corpus_root / addendum['original_pdf_path']).read_bytes()) !=
                    addendum['original_pdf_sha256']):
                raise ValueError(f'{source_id}: proof addendum original PDF drift')
            if (not addendum.get('source_page_image_path') or
                    digest((args.corpus_root / addendum['source_page_image_path']).read_bytes()) !=
                    addendum.get('source_page_image_sha256')):
                raise ValueError(f'{source_id}: proof addendum page image drift')
            if (not addendum.get('geolean_module_path') or
                    digest((REPO / addendum['geolean_module_path']).read_bytes()) !=
                    addendum.get('geolean_module_sha256')):
                raise ValueError(f'{source_id}: proof addendum Lean module drift')
            if addendum.get('lean_output_path_in_external_corpus'):
                lean_output = (args.corpus_root /
                    addendum['lean_output_path_in_external_corpus']).read_bytes()
                expected_theorems = {addendum['theorem']}
                if addendum.get('additional_theorem'):
                    expected_theorems.add(addendum['additional_theorem'])
                printed = printed_lean_axioms(lean_output)
                if (digest(lean_output) != addendum.get('lean_output_sha256') or
                        not expected_theorems <= set(printed) or
                        any(printed[name] != set(addendum['theorem_axioms'])
                            for name in expected_theorems)):
                    raise ValueError(f'{source_id}: proof addendum Lean output drift')
            if (addendum.get('complete_paper_theory_proof_verified') or
                    addendum.get('full_scicert_certificate_issued')):
                raise ValueError(f'{source_id}: addendum cannot assert complete proof or certificate')
            addenda.append({
                'path_in_external_corpus': addendum_path,
                'sha256': digest(addendum_raw),
                'theorem': addendum['theorem'],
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
        if row['complete_paper_theory_proof_verified'] and basis != 'SOURCE_CHECKED_PARTIAL_THEORY':
            raise ValueError(f'{source_id}: complete proof without source route')
        closure = dependency_closure([*routes, *specific_dependencies])
        record = {
            'source_id': source_id,
            'doi_family': row.get('doi_family'),
            'cross_doi_title_candidate_fingerprint_sha256':
                cross_title['title_fingerprint_sha256'] if cross_title else None,
            'cross_doi_title_candidate_index_path':
                'cross_doi_title_candidates.json' if cross_title else None,
            'exact_original_pdf_document_version_sha256': exact_pdf_versions,
            'paper_family_identity_evidence_status': (
                'EXACT_ORIGINAL_PDF_DOCUMENT_VERSION_VERIFIED'
                if exact_pdf_versions else
                'CROSS_DOI_TITLE_MATCH_REVIEW_REQUIRED'
                if cross_title else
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
                if row.get('doi_family', '').startswith('title:') else
                None),
            'owner_problem_ids': row.get('owner_problem_ids', []),
            'record_origin': row['record_origin'],
            'screen_category': row['screen_category'],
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
            'complete_fundamental_to_paper_lean_proof_verified':
                row['complete_paper_theory_proof_verified'],
            'next_action': next((item['next_action'] for item in reversed(addenda)
                                 if item['next_action']), row['next_action']),
        }
        records.append(record)
        for dependency in closure:
            potential_reuse[dependency] += 1
            if basis == 'SOURCE_CHECKED_PARTIAL_THEORY':
                source_checked_reuse[dependency] += 1
        routing[basis] += 1
        status[row['screen_category']] += 1
        pdf_status[row.get('new_openalex_pdf_recovery_status') or 'MISSING'] += 1
        if row.get('primary_subfield'):
            subfields[row['primary_subfield']] += 1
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
    for dependency_id, paths in sorted(SHARED_PROOF_RECEIPTS.items()):
        if dependency_id not in NODES:
            raise ValueError(f'{dependency_id}: unknown shared proof dependency')
        shared_proof_evidence[dependency_id] = []
        for shared_receipt_path in paths:
            shared_receipt_raw = (args.corpus_root / shared_receipt_path).read_bytes()
            shared_receipt = json.loads(shared_receipt_raw)
            lean_output = (args.corpus_root /
                shared_receipt['lean_output_path_in_external_corpus']).read_bytes()
            printed = printed_lean_axioms(lean_output)
            expected_axioms = set(shared_receipt['reported_axioms'])
            if (shared_receipt['status'] !=
                    'KERNEL_CHECKED_SHARED_CONDITIONAL_SUBCLAIM' or
                    shared_receipt['module_path_in_geolean'] not in [
                        f"lean/{module.replace('.', '/')}.lean"
                        for module in NODES[dependency_id]['lean_modules']] or
                    digest((REPO / shared_receipt['module_path_in_geolean']).read_bytes()) !=
                    shared_receipt['module_sha256'] or
                    digest(lean_output) != shared_receipt['lean_output_sha256'] or
                    set(printed) != set(shared_receipt['theorems']) or
                    not expected_axioms <= {'propext', 'Classical.choice',
                                             'Quot.sound'} or
                    any(axioms != expected_axioms for axioms in printed.values()) or
                    shared_receipt['complete_paper_theory_proof_verified'] or
                    shared_receipt['full_scicert_certificate_issued']):
                raise ValueError(f'{dependency_id}: shared proof evidence drift')
            shared_proof_evidence[dependency_id].append({
                'path_in_external_corpus': shared_receipt_path,
                'sha256': digest(shared_receipt_raw),
                'status': shared_receipt['status'],
                'theorems': shared_receipt['theorems'],
            })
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
        'paper_assumption_types_select_only_when_applicable': [
            'INPUT_DOMAIN_GEOMETRY', 'INPUT_COMPOSITION',
            'INPUT_CONSTITUTIVE_LAW', 'INPUT_INITIAL_CONDITION',
            'INPUT_BOUNDARY_CONDITION',
            'INPUT_COUPLING', 'INPUT_REGIME_SCALE',
            'INPUT_OBSERVATION_OPERATOR',
            'INPUT_SAMPLING_DEPENDENCE',
            'INPUT_BIOLOGICAL_MECHANISM'],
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
        'pdf_recovery_status_counts': dict(sorted(pdf_status.items())),
        'topic_subfield_counts': dict(sorted(subfields.items())),
        'potential_route_reuse_count_by_node': dict(sorted(potential_reuse.items())),
        'source_checked_partial_route_reuse_count_by_node':
            dict(sorted(source_checked_reuse.items())),
        'source_checked_partial_theory_receipts': sum(bool(r['source_theory_receipt_path_in_external_corpus'])
                                                       for r in records),
        'source_checked_proof_addenda': sum(len(r['source_checked_proof_addenda'])
                                            for r in records),
        'source_checked_original_pdfs_sha256_verified': sum(bool(r['original_pdf_sha256'])
                                                            for r in records),
        'complete_fundamental_to_paper_lean_proofs': sum(r['complete_fundamental_to_paper_lean_proof_verified']
                                                         for r in records),
        'all_paper_specific_dependencies_extracted': False,
        'register_uncompressed_sha256': digest(raw_register),
        'register_gzip_sha256': digest(compressed),
    }
    write_or_check(OUT / 'proof_relationship_catalog.json',
                   json.dumps(catalog, ensure_ascii=False, indent=2,
                              sort_keys=True).encode() + b'\n', args.check)
    write_or_check(OUT / 'paper_routes.jsonl.gz', compressed, args.check)
    write_or_check(REPO / 'lean/GeoLean/Proof/EarthChallengeDependencyCatalog.lean',
                   generated_lean_catalog(), args.check)
    write_or_check(OUT / 'duplicate_doi_families.json',
                   json.dumps(duplicate_families, ensure_ascii=False, indent=2,
                              sort_keys=True).encode() + b'\n', args.check)
    write_or_check(OUT / 'snapshot.json',
                   json.dumps(summary, ensure_ascii=False, indent=2,
                              sort_keys=True).encode() + b'\n', args.check)
    print(json.dumps({key: summary[key] for key in
                      ('paper_records', 'routing_basis_counts',
                       'source_checked_partial_theory_receipts',
                       'complete_fundamental_to_paper_lean_proofs')}, sort_keys=True))


if __name__ == '__main__':
    main()
