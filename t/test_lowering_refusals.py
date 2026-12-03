from pathlib import Path

import pytest

import tasks_io
import tlib


FIXTURES = Path(__file__).with_name("lowering_refusals")


@pytest.mark.parametrize(("kernel", "probe", "twin", "construct", "section"), [
    ("lean", "method_field", False, "datatype", "Datatypes"),
    ("framac", "spec_pair", False, "spec_fun", "Compositional types"),
    ("framac", "spec_float", False, "float", "Compositional types"),
    ("framac", "record_loop", True, "datatype", "The twins"),
    ("rocq", "spec_pair", False, "spec_fun", "Compositional types"),
    ("rocq", "recursive_seq", False, "seq", "Gate 3"),
    ("rocq", "spec_set", False, "set", "Compositional types"),
    ("fstar", "spec_real", False, "spec_fun", "Exact rationals"),
], ids=["lean_method_field", "framac_spec_pair", "framac_spec_float", "framac_record_twin",
        "rocq_spec_pair", "rocq_recursive_seq", "rocq_spec_set", "fstar_spec_real"])
def test_lowering(kernel, probe, twin, construct, section):
    task = tasks_io.load_task(FIXTURES / (probe + ".t"))
    assert tlib.check_task(task) == []
    try:
        source = tlib.lower(task, kernel, twin_body=twin)
    except NotImplementedError as refusal:
        assert construct in str(refusal)
        assert "SPEC.md" in str(refusal)
        assert section in str(refusal)
    else:
        assert source.strip()


@pytest.mark.parametrize(("probe", "rule"), [
    ("missing_return", "return-unassigned"),
    ("read_return", "read-unassigned"),
], ids=["spark_missing_return", "spark_read_return"])
def test_assignment(probe, rule):
    task = tasks_io.load_task(FIXTURES / (probe + ".t"))
    errors = tlib.check_task(task, positions={})
    if not errors:
        tlib.lower(task, "spark")
        pytest.fail("an unassigned return reached the lowering")
    assert [error.rule for error in errors] == [rule]
    for kernel, _, _ in tlib.BACKENDS:
        with pytest.raises(ValueError, match="ill-formed task"):
            tlib.lower(task, kernel)
