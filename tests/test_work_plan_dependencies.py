from dataclasses import replace
from graphlib import TopologicalSorter

import pytest

from tools.work_plan import build_register, validate_contract_coverage


@pytest.mark.parametrize(
    ("consumer", "prerequisite"),
    [
        ("E2E-INVERSE-UQ-RUN", "E2E-FOSSIL-LIKELIHOOD-RUN"),
        ("PILOT-FLOODING-R03-NATIVE", "CANDIDATE-INSTALLED"),
        ("EARTH-GC001-COMPILE", "W39-LANG03-READY"),
        ("W55-PIL02-HANDOFF", "AR-T10-RUN"),
        ("W50-CLOSE", "E04-EVIDENCE"),
    ],
)
def test_missing_required_dependency_is_detected_even_in_acyclic_graph(consumer, prerequisite):
    tasks = build_register()
    task = tasks[consumer]
    assert prerequisite in task.depends
    tasks[consumer] = replace(task, depends=tuple(item for item in task.depends if item != prerequisite))
    tuple(TopologicalSorter({name: item.depends for name, item in tasks.items()}).static_order())
    with pytest.raises(ValueError, match=prerequisite):
        validate_contract_coverage(tasks)
