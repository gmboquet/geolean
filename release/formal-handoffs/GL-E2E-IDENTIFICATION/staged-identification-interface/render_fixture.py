import argparse
from pathlib import Path
import json

from pytest import MonkeyPatch
from geolean.core.budget import Budget
from geolean.core.codec import raw_digest
from geolean.core.shared_study_native import render_source
from test_e2e_forward_native import candidate
from test_shared_age_inverse_native import candidate_files, request_files
from test_shared_study_native import shared_study

parser = argparse.ArgumentParser(description="Render the controlled staged identification proof.")
parser.add_argument("destination", type=Path)
root = parser.parse_args().destination
(root / "selected/forward").mkdir(parents=True)
(root / "selected/inverse").mkdir(parents=True)
with MonkeyPatch.context() as patch:
    forward = candidate.__wrapped__(root / "selected/forward", patch)
    inverse = request_files.__wrapped__(candidate_files.__wrapped__(root / "selected/inverse"))
    originals, request = shared_study.__wrapped__(forward, inverse)
    source, measured = render_source(*originals, budget=Budget(), proof_request=request, staged_interface=True)
scope = '''
namespace SharedStudyCandidateInput
open GeoLean.Historical.SharedStudyIdentification

theorem incompleteFixtureActuallyRefused : result = none := by
  apply incompleteOriginalRefused
  decide +kernel

#print axioms incompleteFixtureActuallyRefused
end SharedStudyCandidateInput
'''
(root / "StagedInterfaceFixture.lean").write_text(source + scope)
(root / "originals.json").write_text(json.dumps(measured, sort_keys=True, indent=2) + "\n")
print(raw_digest((root / "StagedInterfaceFixture.lean").read_bytes()))
