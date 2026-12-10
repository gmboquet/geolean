"""Reviewed physical scopes for whole-paper completion.

Each entry fixes the raw state, primitive laws and observable proposition.
Inspect all three definitions when extending the list: an empirical assumption
hidden in a state subtype or in the conclusion changes the scientific scope.
The paper review separately binds the exact source version and claims.
"""

import re

NEWTON = 'GeoLean.Physics.NewtonianMomentum'
MAXWELL = 'GeoLean.Physics.MaxwellCellCharge'
PHYSICAL_SCOPES = {
    'finite-particle-linear-momentum/1': (
        f'{NEWTON}.World', f'{NEWTON}.Laws', f'{NEWTON}.TotalBalance',
        f'{NEWTON}.total_balance_basis', 'ROOT_LOCAL_LINEAR_MOMENTUM_CONSERVATION',
    ),
    'integral-maxwell-cell-charge/1': (
        f'{MAXWELL}.World', f'{MAXWELL}.Laws', f'{MAXWELL}.ChargeBalance',
        f'{MAXWELL}.charge_balance_basis', 'ROOT_MAXWELL',
    ),
}


def basis_checks(review, nodes):
    """Return fixed Lean type checks for an explicitly requested physical scope."""
    if 'physical_scope' not in review:
        return [], None
    scope = review['physical_scope']
    if not isinstance(scope, str) or scope not in PHYSICAL_SCOPES:
        raise ValueError(f"{review['source_id']}: unreviewed physical scope {scope!r}")
    world, laws, claim, certificate, law_id = PHYSICAL_SCOPES[scope]
    covered = review['dependency_discharges']
    witness = covered.get(law_id, {})
    if (witness.get('kind') != 'source_hypothesis' or
            type(witness.get('binder_index')) is not int or witness['binder_index'] != 1 or
            len(review['binders']) < 2 or review['binders'][1]['proposition'] is not True):
        raise ValueError(f"{review['source_id']}: {law_id} must bind the reviewed law premise")
    for name, item in covered.items():
        if item['kind'] == 'source_hypothesis' and name != law_id:
            raise ValueError(f"{review['source_id']}: independent source premise {name}")
    if nodes[law_id]['kind'] != 'fundamental_law':
        raise ValueError(f'{law_id}: expected a basic physical law')
    names = {review['paper_theorem']['theorem']}
    names.update(item['theorem'] for item in review['claims'].values())
    if not all(re.fullmatch(r"GeoLean(?:\.[A-Za-z_][A-Za-z_0-9']*)+", n) for n in names):
        raise ValueError('invalid physical claim theorem name')
    # These two profiles each describe a single observable. All source claims
    # counted under a profile must have its exact statement. A distinct result
    # in a future multi-observable profile needs its own reviewed statement.
    checks = [f'example : ∀ w : {world}, {laws} w → {claim} w := @{n}' for n in sorted(names)]
    checks.append(f'example : GeoLean.Proof.PhysicalConsequence {laws} {claim} := @{certificate}')
    return checks, certificate
