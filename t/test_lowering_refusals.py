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
    ("rocq", "spec_pair", False, "pair", "Compositional types"),
    ("rocq", "spec_slice", False, "slice", "Compositional types"),
    ("rocq", "recursive_seq", False, "seq", "Gate 3"),
    ("rocq", "spec_set", False, "set-valued call", "Finite sets"),
    ("fstar", "spec_real", False, "rational literal", "Exact rationals"),
], ids=["lean_method_field", "framac_spec_pair", "framac_spec_float", "framac_record_twin",
        "rocq_spec_pair", "rocq_spec_slice", "rocq_recursive_seq", "rocq_spec_set", "fstar_spec_real"])
def test_lowering(kernel, probe, twin, construct, section):
    task = tasks_io.load_task(FIXTURES / (probe + ".t"))
    assert tlib.check_task(task) == []
    with pytest.raises(NotImplementedError) as caught:
        tlib.lower(task, kernel, twin_body=twin)
    reason = str(caught.value)
    assert construct in reason
    assert "SPEC.md" in reason
    assert section in reason


@pytest.mark.parametrize("probe", ["loop_once", "empty_forall"])
def test_well_formed_assignment(probe):
    task = tasks_io.load_task(FIXTURES / (probe + ".t"))
    assert tlib.check_task(task) == []


@pytest.mark.parametrize(("kernel", "probe", "definition"), [
    ("rocq", "pair_identity", "Definition sf_sf (a : (Z * Z)) : (Z * Z) :="),
    ("fstar", "real_identity", "let sf (a:real) : Tot real = a"),
])
def test_identity_spec_function(kernel, probe, definition):
    task = tasks_io.load_task(FIXTURES / (probe + ".t"))
    assert definition in tlib.lower(task, kernel).splitlines()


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
