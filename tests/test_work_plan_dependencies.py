from dataclasses import replace
from graphlib import TopologicalSorter

import pytest

from tools.work_plan import build_register, validate


@pytest.mark.parametrize(
    ("consumer", "prerequisite"),
    [
        ("GL-E2E-INVERSE-UQ-REPLAY-POSITIVE", "GL-E2E-FOSSIL-LIKELIHOOD-HANDOFF"),
        ("GL-PILOT-FLOODING-R03-REPLAY-POSITIVE", "GL-W48-PIL01-HANDOFF"),
        ("GL-LIBRARY-RELEASE-REPLAY-POSITIVE", "GL-ENV-MACOS-HANDOFF"),
        ("GL-W39-LANG03-HANDOFF", "GL-W39-LANG03-AUDIT"),
    ],
)
def test_missing_formal_dependency_is_detected_even_with_acyclic_graph(consumer, prerequisite):
    tasks = build_register()
    task = tasks[consumer]
    assert prerequisite in task.depends
    tasks[consumer] = replace(task, depends=tuple(item for item in task.depends if item != prerequisite))
    tuple(TopologicalSorter({name: item.depends for name, item in tasks.items()}).static_order())
    with pytest.raises(ValueError, match=consumer.removesuffix("-REPLAY-POSITIVE").removesuffix("-HANDOFF")):
        validate(tasks)
