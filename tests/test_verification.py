"""Adversarial pytest (-W error) verification suite for the complete resolution
of Krasniqi's Alzer-Berg uniqueness conjecture and all four open problems
(arXiv:2609.28707).
"""

from fractions import Fraction
import hashlib
import json
from pathlib import Path

from flint import arb, ctx
import pytest

from verify import verify_zero_float as vzf

ctx.prec = 450

REPO_ROOT = Path(__file__).resolve().parent.parent
CERT_PATH = REPO_ROOT / "verify" / "certificate.json"


def test_ast_zero_float_audit():
    res = vzf.check_ast_zero_float(REPO_ROOT / "verify" / "verify_zero_float.py")
    assert tuple(res["tuple"]) == (0, 0, 0)


def test_ast_audit_negative_control(tmp_path):
    """Adversarial negative control: AST auditor MUST detect float literals,
    float() calls, and math imports.
    """
    bad = tmp_path / "bad_floats.py"
    bad.write_text("import math\nx = 1.5\ny = float(3)\n", encoding="utf-8")
    res = vzf.check_ast_zero_float(bad)
    assert tuple(res["tuple"]) == (1, 1, 1)


def test_exact_polynomial_identities_and_d2_sign_characterization():
    res = vzf.verify_polynomial_identities()
    assert res["identities_exact"] is True
    assert res["grid_points_verified"] == 25

    # Positive check: at c = 3/4, a_II(3/4) = 3/2, so D''_{3/2, 3/4}(0) == 0
    D0 = vzf.compute_D_derivs_exact(Fraction(3, 2), Fraction(3, 4), 2)
    assert D0[2] == 0

    # Negative control: slightly above a_II(3/4) gives D''(0) > 0; slightly below gives D''(0) < 0
    assert vzf.compute_D_derivs_exact(Fraction(151, 100), Fraction(3, 4), 2)[2] > 0
    assert vzf.compute_D_derivs_exact(Fraction(149, 100), Fraction(3, 4), 2)[2] < 0


def test_exact_taylor_witnesses_and_adversarial_negative_controls():
    # Positive certification: all 6 staircase witnesses strictly negative
    res = vzf.verify_staircase_and_regimes()
    assert res["all_passed"] is True
    assert len(res["witnesses"]) == 6

    # Adversarial negative control 1: admissible parameter a = 229/100 < alpha_* at c = 0
    # MUST have D(t) > 0 at t = 527/100 (cannot falsely certify D < 0!)
    s, tail, up = vzf.eval_D_taylor_exact(Fraction(229, 100), Fraction(0), Fraction(527, 100), N=40)
    assert s - tail > 0 and up > 0

    # Adversarial negative control 2: admissible parameter on sufficient line a = 11/10 at c = 1/2
    s2, tail2, up2 = vzf.eval_D_taylor_exact(Fraction(11, 10), Fraction(1, 2), Fraction(542, 100), N=40)
    assert s2 - tail2 > 0 and up2 > 0

    # Adversarial negative control 3: out-of-range a + c >= 3 must raise AssertionError
    with pytest.raises(AssertionError):
        vzf.eval_D_taylor_exact(Fraction(5, 2), Fraction(1, 2), Fraction(5), N=40)

    # Adversarial negative control 4: t >= N + 2 violates geometric tail |y| < 1
    with pytest.raises(AssertionError):
        vzf.eval_D_taylor_exact(Fraction(2), Fraction(0), Fraction(10), N=8)


def test_bernstein_regime3_and_adversarial_oversized_box():
    # Positive: all 3 Regime III boxes have Bernstein min > l3_rat
    for c0, c1, a0, a1 in [
        (Fraction(0, 100), Fraction(12, 100), Fraction(196, 100), Fraction(230, 100)),
        (Fraction(12, 100), Fraction(24, 100), Fraction(191, 100), Fraction(215, 100)),
        (Fraction(24, 100), Fraction(30, 100), Fraction(188, 100), Fraction(196, 100)),
    ]:
        bmin, _ = vzf.bernstein_min_d3_on_box(a0, a1, c0, c1)
        assert bmin > 0

    # Adversarial negative control: on an oversized box up to a = 4, c = 1,
    # D'''(0) becomes strictly negative (leading term -15*a^4/5760), so Bernstein min MUST be < 0
    bmin_bad, _ = vzf.bernstein_min_d3_on_box(
        Fraction(2), Fraction(4), Fraction(0), Fraction(1)
    )
    assert bmin_bad < 0


def test_analytic_tail_algebraic_boundary():
    # 4c^2 - 3c >= 0 holds iff c >= 3/4 on [0, 1)
    assert 4 * Fraction(3, 4) ** 2 - 3 * Fraction(3, 4) == 0
    assert 4 * Fraction(4, 5) ** 2 - 3 * Fraction(4, 5) > 0
    # Adversarial negative control: c = 7/10 < 3/4 fails the inequality
    assert 4 * Fraction(7, 10) ** 2 - 3 * Fraction(7, 10) < 0


def test_certificate_integrity_and_sha256():
    assert CERT_PATH.exists(), "verify/certificate.json missing; run verify_zero_float.py first"
    cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    recorded_sha = cert.pop("sha256")
    recomputed_sha = hashlib.sha256(
        json.dumps(cert, sort_keys=True, indent=2).encode("utf-8")
    ).hexdigest()
    assert recorded_sha == recomputed_sha
    assert cert["ast_audit"]["tuple"] == [0, 0, 0]
    assert cert["theorem1_staircase"]["all_passed"] is True
    assert len(cert["theorem4_mesh"]) == 10
    assert cert["theorem4_thresholds"]["certified"] is True


def test_unimodality_criterion_negative_control_in_arb():
    """Adversarial negative control: above alpha_* (a = 23/10, c = 0),
    D(t) drops negative near t = 5.27, so the lower-bound convexity criterion
    MUST fail.
    """
    a_bad = arb(23) / arb(10)
    c0 = arb(0)
    t1 = arb(526) / arb(100)
    t2 = arb(528) / arb(100)
    D1, Dt1, _, _, _, _ = vzf.eval_D_arb_certified(a_bad, c0, t1, N=100)
    assert D1 + (t2 - t1) * Dt1 < arb(0)
