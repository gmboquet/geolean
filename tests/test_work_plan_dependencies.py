from dataclasses import replace
from graphlib import TopologicalSorter

import pytest

from tools.work_plan import build_register, validate


@pytest.mark.parametrize(
    ("consumer", "prerequisite"),
    [
        ("GL-E2E-INVERSE-UQ-REPLAY-POSITIVE", "GL-E2E-FOSSIL-LIKELIHOOD-AUDIT"),
        ("GL-E2E-INVERSE-UQ-BIND-REQUEST", "GL-E2E-FOSSIL-LIKELIHOOD-HANDOFF"),
        ("GL-PILOT-FLOODING-R03-REPLAY-POSITIVE", "GL-W48-PIL01-AUDIT"),
        ("GL-LIBRARY-RELEASE-HANDOFF", "GL-ENV-MACOS-HANDOFF"),
        ("GL-W39-LANG03-HANDOFF", "GL-W39-LANG03-AUDIT"),
        ("GL-E2E-INVERSE-UQ-HANDOFF", "GL-E2E-INVERSE-UQ-BIND-REQUEST"),
    ],
)
def test_missing_formal_dependency_is_detected_even_with_acyclic_graph(consumer, prerequisite):
    tasks = build_register()
    task = tasks[consumer]
    assert prerequisite in task.depends
    tasks[consumer] = replace(task, depends=tuple(item for item in task.depends if item != prerequisite))
    tuple(TopologicalSorter({name: item.depends for name, item in tasks.items()}).static_order())
    with pytest.raises(ValueError, match=consumer):
        validate(tasks)


def test_standalone_replay_can_finish_before_scicert_candidate_publication():
    tasks = build_register()
    consumer = "GL-E2E-INVERSE-UQ-REPLAY-POSITIVE"
    replay = tasks[consumer]
    tasks[consumer] = replace(replay, depends=(*replay.depends, "GL-E2E-FOSSIL-LIKELIHOOD-HANDOFF"))
    with pytest.raises(ValueError, match="requires a candidate handoff for a standalone fixture"):
        validate(tasks)


@pytest.mark.parametrize(("suffix", "publication"), [
    ("W39-LANG03", "W39-LANG03-PUBLISH-INPUTS"),
    ("E2E-INVERSE-UQ", "E2E-INVERSE-UQ-PUBLISH-INPUTS"),
    ("PILOT-FLOODING-R03", "PILOT-FLOODING-R03-WITNESS"),
    ("L-WATER-CARBON", "L-WATER-CARBON-INPUTS"),
])
def test_candidate_binding_requires_exact_scicert_request_and_original_inputs(suffix, publication):
    tasks = build_register()
    binding = f"GL-{suffix}-BIND-REQUEST"
    request = f"PROOF-REQUEST-{suffix}"
    assert tasks[binding].external_depends == (request, publication)
    tasks[binding] = replace(tasks[binding], external_depends=("PROOF-REQUEST-E2E-FORWARD-UQ", publication))
    with pytest.raises(ValueError, match="SciCert request prerequisites differ"):
        validate(tasks)
    tasks[binding] = replace(tasks[binding], external_depends=(request,))
    with pytest.raises(ValueError, match="SciCert request prerequisites differ"):
        validate(tasks)
