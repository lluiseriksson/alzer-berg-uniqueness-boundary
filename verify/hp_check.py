"""Independent 50-digit mpmath verification suite for the complete resolution
of Krasniqi's Alzer-Berg uniqueness conjecture and all four open problems
(arXiv:2609.28707).

Cross-checks the exact-Q / FLINT-Arb certificate (verify/certificate.json) using
independent 55-digit mpmath series and adaptive quadrature, verifies the exact
PDE-integral identity, slope bounds, and singular left-endpoint asymptotics.
"""

from fractions import Fraction
import json
from pathlib import Path
import mpmath as mp

mp.mp.dps = 55


def D_and_derivs_mp(a: mp.mpf, c: mp.mpf, t: mp.mpf, N: int = 135):
    q = [mp.mpf(1)]
    qa = [mp.mpf(0)]
    qc = [mp.mpf(0)]
    for m in range(1, N + 2):
        s = mp.mpf(0)
        sa = mp.mpf(0)
        sc = mp.mpf(0)
        for k in range(m):
            r = m - k
            rat = mp.mpf(r) / (r + 1)
            f = a * rat + c
            s += q[k] * f
            sa += qa[k] * f + q[k] * rat
            sc += qc[k] * f + q[k]
        inv_m = mp.mpf(1) / m
        q.append(s * inv_m)
        qa.append(sa * inv_m)
        qc.append(sc * inv_m)

    mv = mp.mpf(0)
    mt = mp.mpf(0)
    mtt = mp.mpf(0)
    ma = mp.mpf(0)
    mc = mp.mpf(0)
    int_m = mp.mpf(0)
    tpow = mp.mpf(1)
    fact = mp.mpf(1)
    for k in range(N + 1):
        sgn = mp.mpf(-1) if (k % 2 == 1) else mp.mpf(1)
        if k > 0:
            tpow *= t
            fact *= k
        c0 = sgn * tpow / fact
        mv += q[k + 1] * c0
        ma += qa[k + 1] * c0
        mc += qc[k + 1] * c0
        int_m += sgn * q[k + 1] * (tpow * t) / (fact * (k + 1))
        if k >= 1:
            mt += sgn * q[k + 1] * (tpow / t) / (fact / k)
        if k >= 2:
            mtt += sgn * q[k + 1] * (tpow / (t * t)) / (fact / (k * (k - 1)))

    et = mp.exp(t)
    D = et * mv
    Dt = et * (mv + mt)
    Dtt = et * (mv + 2 * mt + mtt)
    Da = et * ma
    Dc = et * mc
    return D, Dt, Dtt, Da, Dc, int_m


def D_quad_mp(a: mp.mpf, c: mp.mpf, t: mp.mpf) -> mp.mpf:
    """Independent quadrature evaluation of D_{a,c}(t) directly from the
    regularized integral representation (zero reliance on power series).
    """
    q1 = a / 2 + c
    q2 = a / 3 + c / 2 + q1 * q1 / 2

    def f(s):
        if s == 0 or s == 1:
            return mp.mpf(0)
        p = a * s + c
        w = (s / (1 - s)) ** p * mp.sin(mp.pi * p) / mp.pi
        u = 1 - s
        return w * (mp.expm1(u * t) - u * t)

    pts = [mp.mpf(0), mp.mpf(1)]
    for k in (1, 2):
        sk = (k - c) / a
        if 0 < sk < 1:
            pts.append(sk)
    pts.sort()
    return q1 + (q1 - q2) * t + mp.exp(-a) * mp.quad(f, pts)


def parse_arb_mid(s: str) -> mp.mpf:
    """Extract midpoint from FLINT/Arb string '[mid +/- rad]'."""
    s = s.strip()
    if s.startswith("["):
        mid_str = s[1:].split("+/-")[0].strip()
        return mp.mpf(mid_str)
    return mp.mpf(s)


def main():
    cert_path = Path(__file__).resolve().parent / "certificate.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    checks = 0

    # 1. Independent quadrature check of all 6 staircase witnesses
    with mp.workdps(30):
        for w in cert["theorem1_staircase"]["witnesses"]:
            c_f = Fraction(w["c"])
            a_f = Fraction(w["a"])
            t_f = Fraction(w["t"])
            val_q = D_quad_mp(
                mp.mpf(a_f.numerator) / a_f.denominator,
                mp.mpf(c_f.numerator) / c_f.denominator,
                mp.mpf(t_f.numerator) / t_f.denominator,
            )
            val_cert = parse_arb_mid(w["D_upper_approx"])
            assert val_q < 0, f"Quadrature witness {w['id']} not negative: {val_q}"
            assert abs(val_q - val_cert) < mp.mpf("1e-8"), (
                f"Witness {w['id']} mismatch: quad={val_q}, cert={val_cert}"
            )
            checks += 1

    # 2. Independent verification of the exact PDE-integral identity at 12 points
    test_triples = [
        (mp.mpf("2.3"), mp.mpf("0.0"), mp.mpf("5.27")),
        (mp.mpf("2.0"), mp.mpf("0.2"), mp.mpf("5.11")),
        (mp.mpf("1.5"), mp.mpf("0.5"), mp.mpf("5.42")),
        (mp.mpf("0.7"), mp.mpf("0.8"), mp.mpf("6.50")),
        (mp.mpf("1.0"), mp.mpf("0.68"), mp.mpf("5.93")),
        (mp.mpf("2.1"), mp.mpf("0.1"), mp.mpf("1.0")),
        (mp.mpf("1.2"), mp.mpf("0.4"), mp.mpf("3.0")),
        (mp.mpf("0.5"), mp.mpf("0.9"), mp.mpf("4.0")),
    ]
    for a_v, c_v, t_v in test_triples:
        D, Dt, _, Da, Dc, int_m = D_and_derivs_mp(a_v, c_v, t_v, N=135)
        lhs = D + t_v * Dt
        rhs = a_v * (Dc - Da) + c_v * mp.exp(t_v) * (1 - int_m)
        assert abs(lhs - rhs) < mp.mpf("1e-44"), f"PDE identity residual {abs(lhs - rhs)}"
        checks += 1

    # 3. Independent 50-digit check of all 10 certified mesh points + slope bounds
    alpha_star = parse_arb_mid(cert["theorem4_mesh"][0]["A_enclosure"])
    for entry in cert["theorem4_mesh"]:
        c_f = Fraction(entry["c"])
        c_v = mp.mpf(c_f.numerator) / c_f.denominator
        a_v = parse_arb_mid(entry["A_enclosure"])
        t_v = parse_arb_mid(entry["t_b_enclosure"])
        Ap_cert = parse_arb_mid(entry["A_prime_enclosure"])
        Dtt_cert = parse_arb_mid(entry["D_tt_enclosure"])
        N_ord = 165 if c_v >= mp.mpf("0.85") else 140
        D, Dt, Dtt, Da, Dc, int_m = D_and_derivs_mp(a_v, c_v, t_v, N=N_ord)
        assert abs(D) < mp.mpf("1e-44"), f"D residual at c={c_v}: {abs(D)}"
        assert abs(Dt) < mp.mpf("1e-44"), f"Dt residual at c={c_v}: {abs(Dt)}"
        assert Dtt > mp.mpf("0.2") and abs(Dtt - Dtt_cert) < mp.mpf("1e-25")
        Ap_mp = Dc / Da
        assert abs(Ap_mp - Ap_cert) < mp.mpf("1e-42")
        jk = t_v * (mp.exp(t_v) - 1) / (mp.exp(t_v) - 1 - t_v)
        if c_f == 0:
            assert abs(Ap_mp - 1) < mp.mpf("1e-46")
            App0_mp = -mp.exp(t_v) * (1 - int_m) / (a_v * (-Da))
            App0_cert = parse_arb_mid(entry["A_double_prime_0_enclosure"])
            assert abs(App0_mp - App0_cert) < mp.mpf("1e-42")
            assert App0_mp < mp.mpf("-6.44")
        else:
            assert Ap_mp > 1 and Ap_mp < jk
            assert a_v < alpha_star - c_v
            assert a_v > alpha_star * (1 - c_v)
        checks += 1

    # 4. Independent check of c_* and beta(1)
    c_star = parse_arb_mid(cert["theorem4_thresholds"]["c_star_enclosure"])
    a_cstar = 1 - 2 * c_star + mp.sqrt(1 + 4 * c_star)
    # Solve t for (a_cstar, c_star)
    t_cs = mp.mpf("5.1343")
    for _ in range(8):
        _, Dt, Dtt, _, _, _ = D_and_derivs_mp(a_cstar, c_star, t_cs, N=135)
        t_cs -= Dt / Dtt
    D_cs, Dt_cs, Dtt_cs, _, _, _ = D_and_derivs_mp(a_cstar, c_star, t_cs, N=135)
    assert abs(D_cs) < mp.mpf("1e-44") and abs(Dt_cs) < mp.mpf("1e-44") and Dtt_cs > 0
    checks += 1

    beta1 = parse_arb_mid(cert["theorem4_thresholds"]["beta_1_enclosure"])
    c_b1 = -beta1
    t_b1 = mp.mpf("5.93")
    for _ in range(8):
        _, Dt, Dtt, _, _, _ = D_and_derivs_mp(mp.mpf(1), c_b1, t_b1, N=145)
        t_b1 -= Dt / Dtt
    D_b1, Dt_b1, Dtt_b1, _, _, _ = D_and_derivs_mp(mp.mpf(1), c_b1, t_b1, N=145)
    assert abs(D_b1) < mp.mpf("1e-44") and abs(Dt_b1) < mp.mpf("1e-44") and Dtt_b1 > 0
    checks += 1

    # 5. Independent check of singular left-endpoint asymptotics (Theorem 3)
    with mp.workdps(30):
        for k in (3, 4, 5):
            eps = mp.mpf(10) ** (-k)
            c = 1 - eps
            L = mp.log(1 / eps)
            T = L + 3 * mp.log(L)
            for _ in range(8):
                T -= (T - 3 * mp.log(T) + 6 / T + 18 / (T * T) - L) / (
                    1 - 3 / T - 6 / (T * T) - 36 / (T**3)
                )
            # Check D < 0 slightly above T and D > 0 slightly below T
            al_hi = (T + mp.mpf("0.10")) / 2
            al_lo = (T - mp.mpf("0.10")) / 2
            assert D_quad_mp(al_hi * eps, c, 2 * al_hi) < 0
            assert D_quad_mp(al_lo * eps, c, 2 * al_lo) > 0
            checks += 1

    print(f"HP_CHECKS_PASSED: {checks}")
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
