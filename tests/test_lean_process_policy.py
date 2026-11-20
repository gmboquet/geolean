from pathlib import Path
import pytest
from geolean.core.errors import VerificationError
from geolean.core.lean_bridge import CHECKER_STACK_KIB,LeanInstallation,require_compiler_success

def test_owned_invocation_has_explicit_bounded_stack_and_single_job():
    installation=object.__new__(LeanInstallation);installation._compiler=Path('/approved/lean')
    assert installation.proof_command('-o','Out.olean','Input.lean')==[
        '/approved/lean','-j','1','--tstack=65536','-o','Out.olean','Input.lean']
    assert CHECKER_STACK_KIB==65536

@pytest.mark.parametrize('message',[
    'Stack overflow detected. Aborting.',
    'error: maximum recursion depth has been reached',
    'error: maximum number of heartbeats (4000000) has been reached',
    'out of memory','memory allocation failed'])
def test_compiler_resource_failures_are_not_reported_as_false_certificates(message):
    with pytest.raises(VerificationError,match='RESOURCE_LIMIT') as caught:
        require_compiler_success(-6,message,'INPUT_KERNEL_REJECTED')
    assert caught.value.status=='RESOURCE_LIMIT'

def test_actual_proof_rejection_retains_its_stage_and_never_accepts_a_crash():
    with pytest.raises(VerificationError,match='INPUT_KERNEL_REJECTED'):
        require_compiler_success(1,'error: application type mismatch','INPUT_KERNEL_REJECTED')
    with pytest.raises(VerificationError,match='METHOD_KERNEL_REJECTED'):
        require_compiler_success(-6,'aborted','METHOD_KERNEL_REJECTED')

def test_successful_diagnostics_do_not_trigger_resource_classification():
    require_compiler_success(0,'warning: observed stack overflow counter is zero','INPUT_KERNEL_REJECTED')
