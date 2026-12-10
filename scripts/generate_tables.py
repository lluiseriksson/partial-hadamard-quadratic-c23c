import math
from fractions import Fraction
from math import comb

# 1. Exact counts N_{n, 4t} for n = 2, 3, 4
def A_n_4t(n, t):
    return (2 ** (4 * n * t + (n - 1) ** 2)) * ((8 * math.pi * t) ** (-n * (n - 1) / 4))

def M_n_4t(n, t):
    return A_n_4t(n, t) * math.exp(-n * (n - 1) * (2 * n - 1) / (96 * t))

def exact_N(n, t):
    if n == 2:
        return (2 ** (4 * t)) * comb(4 * t, 2 * t)
    if n == 3:
        return (2 ** (4 * t)) * comb(4 * t, 2 * t) * (comb(2 * t, t) ** 2)
    if n == 4:
        # From de Launey-Levin / direct counting:
        # Row 1: 2^{4t}
        # Row 2: comb(4t, 2t)
        # Row 3: comb(2t, t)^2 (splits 4t into 4 blocks of size t: (++), (+-), (-+), (--))
        # Row 4: choose a_1, a_2, a_3, a_4 in [0..t] number of +1s in each block such that:
        #   a1+a2+a3+a4 = 2t, a1+a2-a3-a4 = 0, a1-a2+a3-a4 = 0
        #   => a1+a2 = t, a3+a4 = t, a1+a3 = t => a2 = t-a1, a3 = t-a1, a4 = a1!
        # So row 4 count = sum_{k=0}^t comb(t, k)^4!
        return (2 ** (4 * t)) * comb(4 * t, 2 * t) * (comb(2 * t, t) ** 2) * sum(comb(t, k) ** 4 for k in range(t + 1))
    raise ValueError(n)

print("=== TABLE 1: Exact N_{n, 4t} vs A_{n, 4t} and M_{n, 4t} (n=2,3,4) ===")
for n in [2, 3, 4]:
    for t in [10, 50, 200, 1000]:
        N = exact_N(n, t)
        # compute log(N / A) and log(N / M) accurately via lgamma to avoid overflow
        if n == 2:
            logN = 4 * t * math.log(2) + math.lgamma(4*t+1) - 2*math.lgamma(2*t+1)
        elif n == 3:
            logN = (4 * t * math.log(2) + math.lgamma(4*t+1) - 2*math.lgamma(2*t+1)
                    + 2*(math.lgamma(2*t+1) - 2*math.lgamma(t+1)))
        else:
            s4 = sum(comb(t, k) ** 4 for k in range(t + 1))
            logN = (4 * t * math.log(2) + math.lgamma(4*t+1) - 2*math.lgamma(2*t+1)
                    + 2*(math.lgamma(2*t+1) - 2*math.lgamma(t+1)) + math.log(s4))
        logA = (4*n*t + (n-1)**2)*math.log(2) - (n*(n-1)/4)*math.log(8*math.pi*t)
        logM = logA - n*(n-1)*(2*n-1)/(96*t)
        diff_A = math.exp(logN - logA) - 1.0
        diff_M = math.exp(logN - logM) - 1.0
        t2_scaled = (logN - logM) * (t ** 2)
        print(f"n={n}, t={t:4d}: N/A - 1 = {diff_A:+.6e}, N/M - 1 = {diff_M:+.6e}, t^2 * log(N/M) = {t2_scaled:+.6f}")

# 2. Exact Sylvester H_4 and H_8 extension-excess table
print("\n=== TABLE 2: Sylvester Repeated-Hadamard Extension Excess ===")
for m in [4, 8]:
    for K in [2, 3, 4, 6, 8, 20]:
        t = (K * m) // 4
        if K % 2 == 1:
            ratio = 0.0
        else:
            log_p_rep = m * (math.lgamma(K+1) - 2*math.lgamma(K//2 + 1) - K*math.log(2))
            log_p_gen = (2*m - 1)*math.log(2) - (m/2)*math.log(8*math.pi*t) - m*m/(16*t)
            ratio = math.exp(log_p_rep - log_p_gen)
        pred = 2 * ((m / 4) ** (m / 2)) if K % 2 == 0 else 0.0
        print(f"m={m}, K={K:2d}, t={t:2d}: p_rep / p_gen = {ratio:.8f} (limit = {pred:.1f})")

# 3. Verify Paley H_12 and Sylvester H_4, H_8, H_16 orthogonality & exact all-peak +1 parity
def sylvester(k):
    H = [[1]]
    for _ in range(k):
        H = [r + r for r in H] + [r + [-x for x in r] for r in H]
    return H

def paley12():
    p = 11
    qr = set((x * x) % p for x in range(1, p))
    def chi(a):
        a %= p
        if a == 0: return 0
        return 1 if a in qr else -1
    # Standard Paley type I (p = 3 mod 4):
    # H = [[1, 1...1], [-1...1^T, Q - I]] Wait: check row 0 . row i:
    # row 0 = (1, 1, ..., 1); row i (i>=1) = (c, Q_{i-1, j} - delta_{i-1,j})
    # sum_j (Q_{ij} - delta_{ij}) = 0 - 1 = -1, so we need c = +1 so 1*1 + (-1) = 0!
    # Check row i . row k (i != k >= 1):
    # 1*1 + sum_j (Q_{ij} - delta_{ij})(Q_{kj} - delta_{kj})
    # = 1 + (sum_j Q_{ij}Q_{kj}) - Q_{ik} - Q_{ki}
    # Since Q is skew-symmetric (p = 3 mod 4), Q_{ik} + Q_{ki} = 0, and Q Q^T = p I - J => (Q Q^T)_{ik} = -1!
    # So 1 + (-1) - 0 = 0!
    H = [[1] * 12]
    for i in range(p):
        row = [1] + [chi(j - i) - (1 if i == j else 0) for j in range(p)]
        H.append(row)
    return H

def check_ortho(H):
    m, N = len(H), len(H[0])
    for i in range(m):
        for j in range(m):
            ip = sum(H[i][c] * H[j][c] for c in range(N))
            assert ip == (N if i == j else 0), f"Ortho fail at ({i},{j}): {ip}"

for name, H in [("H4", sylvester(2)), ("H8", sylvester(3)), ("Paley12", paley12()), ("H16", sylvester(4))]:
    check_ortho(H)
    # Check all-peak parity on first min(m, 6) rows + arbitrary column flips
    m = min(len(H), 6)
    Hm = [row[:] for row in H[:m]]
    # Flip columns 0, 2, 3 to break row-1 = all-1s!
    for c in [0, 2, 3]:
        for i in range(m):
            Hm[i][c] *= -1
    check_ortho(Hm)
    A = [sum(1 for x in row if x == -1) for row in Hm]
    parities = set(a % 2 for a in A)
    assert len(parities) == 1, f"Parity fail for {name}: {A}"
    print(f"{name} (m={m}, 4t={len(Hm[0])}, col-flipped): ortho=OK, neg_counts={A}, common_parity={parities}")
