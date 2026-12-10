"""AST-audited zero-float exact-Q verification suite for Constant 23c
(Partial Hadamard Matrix Counting down to t >= 1024 n^2 log n).

All arithmetic uses exact Python int and fractions.Fraction with zero
floating-point literals, zero float() calls, and zero '/' division operators.
"""
from fractions import Fraction
from itertools import product
from math import comb


def check_telescoping_identities(max_n: int = 30) -> None:
    """Certify exact telescoping identities for all 1 <= n <= max_n."""
    for n in range(1, max_n + 1):
        # 1. Peak exponent: sum_{m=1}^{n-1} (2m - 1) = (n - 1)^2
        assert sum(2 * m - 1 for m in range(1, n)) == (n - 1) ** 2
        # 2. Quartic exponent: 6 * sum_{m=1}^{n-1} m^2 = n(n-1)(2n-1) = 12*C(n,3) + 6*C(n,2)
        s2 = sum(m * m for m in range(1, n))
        assert 6 * s2 == n * (n - 1) * (2 * n - 1)
        assert 6 * s2 == 12 * comb(n, 3) + 6 * comb(n, 2)
        # 3. Cubic step sum: 4 * sum_{m=1}^{n-1} m^3 = (n-1)^2 * n^2
        s3 = sum(m * m * m for m in range(1, n))
        assert 4 * s3 == (n - 1) ** 2 * n ** 2


def sylvester(k: int):
    H = [[1]]
    for _ in range(k):
        H = [r + r for r in H] + [r + [-x for x in r] for r in H]
    return H


def paley12():
    p = 11
    qr = set((x * x) % p for x in range(1, p))

    def chi(a: int) -> int:
        a %= p
        if a == 0:
            return 0
        return 1 if a in qr else -1

    H = [[1] * 12]
    for i in range(p):
        H.append([1] + [chi(j - i) - (1 if i == j else 0) for j in range(p)])
    return H


def is_partial_hadamard(H) -> bool:
    m = len(H)
    N = len(H[0])
    if N % 4 != 0:
        return False
    for i in range(m):
        for c in range(N):
            if H[i][c] not in (-1, 1):
                return False
        for j in range(m):
            ip = sum(H[i][c] * H[j][c] for c in range(N))
            if ip != (N if i == j else 0):
                return False
    return True


def verify_all_peaks_positive(H) -> int:
    """Exhaustively certify prod_c (-1)^{M_c} = +1 over all 2^{2m-1} peaks in Lambda_m.

    A peak lambda_j = k_j * (pi/2) with k_j in {0, 1, 2, -1} and |{j : k_j odd}| even
    has integer half-turn count M_c = (sum_j k_j v_{j,c}) // 2 for each column c.
    Exact condition: sum_j k_j v_{j,c} is even for every c, AND sum_c M_c is even.
    """
    m = len(H)
    N = len(H[0])
    assert is_partial_hadamard(H)
    count = 0
    for k in product((0, 1, 2, -1), repeat=m):
        odd_cnt = sum(1 for x in k if x in (1, -1))
        if odd_cnt % 2 != 0:
            continue
        total_M = 0
        for c in range(N):
            dot = sum(k[j] * H[j][c] for j in range(m))
            assert dot % 2 == 0
            total_M += dot // 2
        assert total_M % 2 == 0
        count += 1
    assert count == 2 ** (2 * m - 1)
    return count


def check_peak_parity_families() -> None:
    """Certify all-peak +1 sign lemma on Sylvester H4, H8 and Paley H12 (with adversarial column flips)."""
    cases = [
        ("H4", sylvester(2), []),
        ("H4_flipped", sylvester(2), [0, 2, 3]),
        ("H8_5", sylvester(3)[:5], [0, 1, 4]),
        ("H8_6_flipped", sylvester(3)[:6], [0, 2, 3]),
        ("Paley12_5_flipped", paley12()[:5], [0, 2, 3, 5, 7]),
    ]
    for name, base, flips in cases:
        Hm = [row[:] for row in base]
        for c in flips:
            for i in range(len(Hm)):
                Hm[i][c] *= -1
        cnt = verify_all_peaks_positive(Hm)
        assert cnt == 2 ** (2 * len(Hm) - 1), name


def check_gram_quartic_and_wick() -> None:
    """Certify exact Gram-quartic trace, Wick variance upper bound, and Sylvester cancellation."""
    for H in (sylvester(2), sylvester(3)[:5], paley12()[:6]):
        m = len(H)
        N = len(H[0])
        t = N // 4
        assert is_partial_hadamard(H)
        s2 = 0
        s4 = 0
        for c1 in range(N):
            for c2 in range(N):
                r = sum(H[j][c1] * H[j][c2] for j in range(m))
                s2 += r * r
                s4 += r ** 4
        assert s2 == 16 * t * t * m
        assert s4 <= 16 * t * t * (m ** 3)
        # Sylvester H4 full matrix achieves exact equality s4 = 16 t^2 m^3
        if m == 4 and N == 4:
            assert s4 == 16 * t * t * (m ** 3)

    # Exact m=3 (n=4) column-quartic sum and Wick-sextic coefficient -1/32
    H3 = sylvester(2)[:3]
    N = 4
    s4_3 = sum(
        (sum(H3[j][c1] * H3[j][c2] for j in range(3))) ** 4
        for c1 in range(N)
        for c2 in range(N)
    )
    assert s4_3 == 336  # 336 * t^2 at t=1
    wick_half_m3 = Fraction(27, 64) + Fraction(336, 3072)
    sextic_m3 = Fraction(1, 45) * Fraction(15 * 27, 16)
    assert wick_half_m3 == Fraction(17, 32)
    assert sextic_m3 == Fraction(18, 32)
    assert wick_half_m3 - sextic_m3 == Fraction(-1, 32)

    # Exact Sylvester cancellation: 1/64 + 1/192 - 1/48 = 0
    assert Fraction(1, 64) + Fraction(1, 192) - Fraction(1, 48) == Fraction(0, 1)

    # Typical fourth-order coefficient: sum_{m=1}^{n-1} (1/64 - 1/48) m^3 = -n^2(n-1)^2 / 768
    assert Fraction(1, 64) - Fraction(1, 48) == Fraction(-1, 192)
    assert Fraction(-1, 192) * Fraction(1, 4) == Fraction(-1, 768)


def check_analytic_rational_margins() -> None:
    """Certify every exact rational inequality used in Theorem 1."""
    # 1. Sextic Taylor remainder bound for |u| <= 1/2:
    #    1/60 - 1/64 - 1/307200 > 0
    assert Fraction(1, 60) - Fraction(1, 64) - Fraction(1, 307200) > Fraction(0, 1)

    # 2. One-sided nonnegative Bernstein rate (L=6, mu >= 22/27, M2 <= 3, thr=1/2, lambda=1/10):
    mu_lb = Fraction(1, 1) - Fraction(15, 81)
    assert mu_lb == Fraction(22, 27)
    lam = Fraction(1, 10)
    rate_bern = -4 * ((Fraction(1, 2) - mu_lb) * lam + Fraction(3, 2) * lam * lam)
    assert rate_bern == Fraction(89, 1350)
    assert rate_bern > Fraction(1, 16)

    # 3. Far minor-arc decay at delta = 1/4:
    #    e^{-1/8} <= 1 - 1/8 + 1/128 = 113/128
    #    (1 + 113/128)/2 = 241/256 = 1 - 15/256 <= exp(-15/256)
    #    (phi^2)^{2t} <= exp(-15/128 * t) <= exp(-t/9)
    phi2_ub = (Fraction(1, 1) + Fraction(113, 128)) * Fraction(1, 2)
    assert phi2_ub == Fraction(241, 256)
    far_rate = 2 * (Fraction(1, 1) - phi2_ub)
    assert far_rate == Fraction(15, 128)
    assert far_rate > Fraction(1, 9)

    # 4. Lower bound on t at C0 = 1024, n >= 2 (using log 2 > 11/16):
    #    Check log 2 > 11/16 via (1 + 1/2 + ...) or 2 > (1 + 11/16 + ...);
    #    exact rational lower bound: sum_{k=1}^6 (1/3)^{2k-1} * 2/(2k-1) < log 2
    #    since log 2 = 2 * atanh(1/3) = 2 * (1/3 + 1/(3*27) + 1/(5*243) + ...)
    log2_lb = 2 * (Fraction(1, 3) + Fraction(1, 81) + Fraction(1, 1215))
    assert log2_lb > Fraction(11, 16)
    t_min_lb = 1024 * 4 * Fraction(11, 16)
    assert t_min_lb == Fraction(2816, 1)

    # 5. Analytic dominance at C0 = 1024 (using log 2 > 11/16):
    #    Cond A2: (256/(2*log2) + 1280/(4*log2) + 768/4) < 1024
    cond_a2 = Fraction(256, 2) * Fraction(16, 11) + Fraction(1280, 4) * Fraction(16, 11) + Fraction(768, 4)
    assert cond_a2 < Fraction(1024, 1)
    #    Cond A1: (64/log2 + 384/(2*log2) + 192/2) < 1024
    cond_a1 = Fraction(64, 1) * Fraction(16, 11) + Fraction(384, 2) * Fraction(16, 11) + Fraction(192, 2)
    assert cond_a1 < Fraction(1024, 1)
    #    Cond B/C/D: (5/2)/log2 + 3/4 + (53/10)/(2*log2) + 1/4 + 1/1000 + 36/(4*log2) + 18/4 < 64
    cond_bcd = (
        Fraction(5, 2) * Fraction(16, 11)
        + Fraction(3, 4)
        + Fraction(53, 20) * Fraction(16, 11)
        + Fraction(1, 4)
        + Fraction(1, 1000)
        + Fraction(9, 1) * Fraction(16, 11)
        + Fraction(9, 2)
    )
    assert cond_bcd < Fraction(64, 1)

    # 6. Core & inductive step margins at t >= 2816:
    assert Fraction(3, 128) + Fraction(4, 2816 ** 14) < Fraction(1, 42)
    assert Fraction(1, 47) + Fraction(6, 2816 ** 4) < Fraction(1, 45)
    assert Fraction(1, 42) + Fraction(20, 2816 ** 4) < Fraction(1, 40)


def check_sylvester_dichotomy_exhaustive() -> None:
    """Exhaustively enumerate orthogonal 5th rows for repeated H4 at K=2 (even) and K=3 (odd)."""
    H4 = sylvester(2)

    # K = 2 (4t = 8, 256 candidate rows): exact count = comb(2,1)^4 = 16
    H4_K2 = [row * 2 for row in H4]
    assert is_partial_hadamard(H4_K2)
    ext_k2 = 0
    for y in product((-1, 1), repeat=8):
        if all(sum(H4_K2[i][c] * y[c] for c in range(8)) == 0 for i in range(4)):
            ext_k2 += 1
    assert ext_k2 == comb(2, 1) ** 4 == 16

    # K = 3 (4t = 12, 4096 candidate rows): exact count = 0 (maximal partial Hadamard matrix!)
    H4_K3 = [row * 3 for row in H4]
    assert is_partial_hadamard(H4_K3)
    ext_k3 = 0
    for y in product((-1, 1), repeat=12):
        if all(sum(H4_K3[i][c] * y[c] for c in range(12)) == 0 for i in range(4)):
            ext_k3 += 1
    assert ext_k3 == 0

    # Extra peak witness at theta = (pi/4, pi/4, pi/4, pi/4): H4^T (1,1,1,1) = (4, 0, 0, 0)
    dots = [sum(H4[i][c] for i in range(4)) for c in range(4)]
    assert dots == [4, 0, 0, 0]
    # Dual-lattice peak count on (Z/8Z)^4 for H4: {a in (Z/8Z)^4 : H4^T a == 0 mod 4}
    # Since theta_j = a_j * pi/4, theta . v_c in pi*Z <=> (H4^T a)_c == 0 mod 4
    dual_peaks = 0
    for a in product(range(8), repeat=4):
        if all(sum(H4[i][c] * a[i] for i in range(4)) % 4 == 0 for c in range(4)):
            dual_peaks += 1
    assert dual_peaks == 256 == 2 * (2 ** 7)


def check_exact_small_counts() -> None:
    """Brute-force verify N_{n, 4} for n = 1, 2, 3, 4 against closed formulas."""
    rows = list(product((-1, 1), repeat=4))
    assert len(rows) == 16  # N_{1, 4} = 2^4 = 16
    n2 = sum(1 for r1 in rows for r2 in rows if sum(a * b for a, b in zip(r1, r2)) == 0)
    assert n2 == 16 * comb(4, 2) == 96
    n3 = 0
    for r1 in rows:
        orth1 = [r for r in rows if sum(a * b for a, b in zip(r1, r)) == 0]
        for r2 in orth1:
            orth12 = [r for r in orth1 if sum(a * b for a, b in zip(r2, r)) == 0]
            n3 += len(orth12)
    assert n3 == 16 * comb(4, 2) * (comb(2, 1) ** 2) == 384
    n4 = 0
    for r1 in rows:
        orth1 = [r for r in rows if sum(a * b for a, b in zip(r1, r)) == 0]
        for r2 in orth1:
            orth12 = [r for r in orth1 if sum(a * b for a, b in zip(r2, r)) == 0]
            for r3 in orth12:
                orth123 = [r for r in orth12 if sum(a * b for a, b in zip(r3, r)) == 0]
                n4 += len(orth123)
    assert n4 == 16 * comb(4, 2) * (comb(2, 1) ** 2) * sum(comb(1, k) ** 4 for k in range(2)) == 768


def check_negative_controls() -> None:
    """Adversarial negative controls proving hypotheses are genuinely binding."""
    # Control 1: Flip a single entry of H4 -> breaks orthogonality AND produces -1 peak sign
    H_bad = [row[:] for row in sylvester(2)]
    H_bad[1][0] *= -1
    assert not is_partial_hadamard(H_bad)
    neg_counts = [sum(1 for x in row if x == -1) for row in H_bad]
    assert neg_counts[0] % 2 != neg_counts[1] % 2
    # Peak k = (1, 1, 0, 0) gives odd sum_c M_c (product = -1 instead of +1!)
    total_M = sum((H_bad[0][c] + H_bad[1][c]) // 2 for c in range(4))
    assert total_M % 2 == 1

    # Control 2: Odd-parity point k = (1, 0, 0, 0) has odd dot product => cos(pi/2 * odd) = 0
    H4 = sylvester(2)
    dots_odd = [H4[0][c] for c in range(4)]
    assert all(d % 2 == 1 for d in dots_odd)


def main() -> None:
    check_telescoping_identities(30)
    check_peak_parity_families()
    check_gram_quartic_and_wick()
    check_analytic_rational_margins()
    check_sylvester_dichotomy_exhaustive()
    check_exact_small_counts()
    check_negative_controls()
    print("ALL ZERO-FLOAT EXACT-Q CERTIFICATES PASSED (7/7 SUITES).")


if __name__ == "__main__":
    main()
