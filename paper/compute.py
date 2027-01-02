"""Hermetic pure-stdlib exact rational and empirical verifier for DOC PPT-squared criteria."""

from __future__ import annotations

# Standard Library
import cmath
from fractions import Fraction
from itertools import combinations
import math
import random

# First Party
from ouropen_emit import Emitter


def exact_det(mat: list[list[Fraction]]) -> Fraction:
    """Exact determinant over Fraction for small rational matrices."""
    n = len(mat)
    if n == 0:
        return Fraction(1)
    if n == 1:
        return mat[0][0]
    if n == 2:
        return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
    total = Fraction(0)
    for col in range(n):
        if mat[0][col] == 0:
            continue
        sub = [row[:col] + row[col + 1:] for row in mat[1:]]
        sign = 1 if col % 2 == 0 else -1
        total += sign * mat[0][col] * exact_det(sub)
    return total


def doc_choi_exact(
    a_mat: list[list[Fraction]],
    b_mat: list[list[Fraction]],
    c_mat: list[list[Fraction]],
) -> list[list[Fraction]]:
    """Build exact d^2 x d^2 Choi matrix matching DOCQuantumChannels.docChoi."""
    d = len(a_mat)
    choi = [[Fraction(0) for _ in range(d * d)] for _ in range(d * d)]
    for i in range(d):
        for j in range(d):
            for k in range(d):
                for l in range(d):
                    val = Fraction(0)
                    if i == k and j == l:
                        val = a_mat[j][i]
                    elif i == j and k == l and i != k:
                        val = b_mat[i][k]
                    elif i == l and j == k and i != k:
                        val = c_mat[i][k]
                    choi[i * d + j][k * d + l] = val
    return choi


def partial_transpose_exact(choi: list[list[Fraction]], d: int) -> list[list[Fraction]]:
    """Compute output partial transpose C^Gamma((i,j),(k,l)) = C((i,l),(k,j))."""
    out = [[Fraction(0) for _ in range(d * d)] for _ in range(d * d)]
    for i in range(d):
        for j in range(d):
            for k in range(d):
                for l in range(d):
                    out[i * d + j][k * d + l] = choi[i * d + l][k * d + j]
    return out


def choi_compose_exact(
    c_psi: list[list[Fraction]],
    c_phi: list[list[Fraction]],
    d: int,
) -> list[list[Fraction]]:
    """Compose two Choi matrices matching DOCQuantumChannels.choiCompose."""
    out = [[Fraction(0) for _ in range(d * d)] for _ in range(d * d)]
    for i in range(d):
        for j in range(d):
            for k in range(d):
                for l in range(d):
                    acc = Fraction(0)
                    for a in range(d):
                        for b in range(d):
                            acc += c_phi[i * d + a][k * d + b] * c_psi[a * d + j][b * d + l]
                    out[i * d + j][k * d + l] = acc
    return out


def exact_ldlt_pivots(mat: list[list[Fraction]]) -> list[Fraction]:
    """Compute exact rational LDL^T diagonal pivots of a symmetric matrix."""
    n = len(mat)
    l_mat = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    pivots = [Fraction(0) for _ in range(n)]
    for j in range(n):
        s = mat[j][j]
        for k in range(j):
            s -= l_mat[j][k] * l_mat[j][k] * pivots[k]
        pivots[j] = s
        l_mat[j][j] = Fraction(1)
        for i in range(j + 1, n):
            t = mat[i][j]
            for k in range(j):
                t -= l_mat[i][k] * l_mat[j][k] * pivots[k]
            l_mat[i][j] = t / pivots[j]
    return pivots


def is_hermitian_psd(mat: list[list[complex]], tol: float = 1e-11) -> bool:
    """Fast O(n^3) LDL* check whether Hermitian matrix + tol*I is positive definite."""
    n = len(mat)
    l_mat = [[0.0j] * n for _ in range(n)]
    pivots = [0.0] * n
    for j in range(n):
        s = float(mat[j][j].real) + tol
        for k in range(j):
            ljk = l_mat[j][k]
            s -= (ljk.real * ljk.real + ljk.imag * ljk.imag) * pivots[k]
        if s <= 0.0:
            return False
        pivots[j] = s
        l_mat[j][j] = 1.0 + 0.0j
        for i in range(j + 1, n):
            t = mat[i][j]
            for k in range(j):
                t -= l_mat[i][k] * l_mat[j][k].conjugate() * pivots[k]
            l_mat[i][j] = t / s
    return True


def is_real_sym_psd(mat: list[list[float]], tol: float = 1e-11) -> bool:
    """Fast O(n^3) LDL^T check whether real symmetric matrix + tol*I is positive definite."""
    n = len(mat)
    l_mat = [[0.0] * n for _ in range(n)]
    pivots = [0.0] * n
    for j in range(n):
        s = mat[j][j] + tol
        for k in range(j):
            s -= l_mat[j][k] * l_mat[j][k] * pivots[k]
        if s <= 0.0:
            return False
        pivots[j] = s
        l_mat[j][j] = 1.0
        for i in range(j + 1, n):
            t = 0.5 * (mat[i][j] + mat[j][i])
            for k in range(j):
                t -= l_mat[i][k] * l_mat[j][k] * pivots[k]
            l_mat[i][j] = t / s
    return True


def dominant_hermitian_vec(mat: list[list[complex]], iters: int = 18) -> list[complex]:
    """Compute dominant eigenvector of a PSD Hermitian matrix via power iteration."""
    n = len(mat)
    v = [complex(1.0 / math.sqrt(n), 0.1 * ((i + 1) % 3 - 1)) for i in range(n)]
    norm = math.sqrt(sum(abs(x) ** 2 for x in v))
    v = [x / norm for x in v]
    for _ in range(iters):
        w = [sum(mat[i][j] * v[j] for j in range(n)) for i in range(n)]
        nw = math.sqrt(sum(abs(x) ** 2 for x in w))
        if nw <= 1e-15:
            break
        v = [x / nw for x in w]
    return v


def sample_ppt_boundary(d: int, rng: random.Random, sparsity: float = 0.45):
    """Sample a PPT DOC triple numerically.

    Form two unit-diagonal Gram bases from randomly damped complex Gaussian
    vectors. Apply reciprocal tilts to the first base's moduli and normalize
    columns to get A. Clip the second base's off-diagonal moduli to the first's
    and shrink toward the identity if needed for the PSD test. Apply the same
    diagonal congruence with diag(sqrt(A_ii)) to both bases to obtain B and C.
    Then |B_ij|^2 = A_ij A_ji up to roundoff for the benchmark draws.
    """
    r = 2 if d <= 5 else 3

    def rand_corr_base():
        z = [[complex(rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0)) for _ in range(r)] for _ in range(d)]
        for i in range(d):
            row_mask = [rng.random() > sparsity for _ in range(r)]
            if not any(row_mask):
                row_mask[rng.randrange(r)] = True
            for j in range(r):
                if not row_mask[j]:
                    z[i][j] *= 0.05
        m = [[sum(z[i][k] * z[j][k].conjugate() for k in range(r)) for j in range(d)] for i in range(d)]
        inv = [1.0 / math.sqrt(max(m[i][i].real, 1e-12)) for i in range(d)]
        return [[m[i][j] * inv[i] * inv[j] for j in range(d)] for i in range(d)]

    m = rand_corr_base()
    a = [[abs(m[i][j]) for j in range(d)] for i in range(d)]
    for i in range(d):
        for j in range(i + 1, d):
            ratio = rng.uniform(0.5, 2.0)
            a[i][j] *= ratio
            a[j][i] /= ratio
    col_sums = [sum(a[i][j] for i in range(d)) for j in range(d)]
    a_tp = [[a[i][j] / col_sums[j] for j in range(d)] for i in range(d)]
    sd = [math.sqrt(a_tp[i][i]) for i in range(d)]
    b_tp = [[m[i][j] * sd[i] * sd[j] for j in range(d)] for i in range(d)]

    m2 = rand_corr_base()
    m2_off = [
        [0.0 + 0.0j if i == j else m2[i][j] * min(1.0, abs(m[i][j]) / max(abs(m2[i][j]), 1e-15)) for j in range(d)]
        for i in range(d)
    ]
    mat2 = [[(1.0 + 0.0j if i == j else 0.0j) + m2_off[i][j] for j in range(d)] for i in range(d)]
    if not is_hermitian_psd(mat2, tol=1e-12):
        lo, hi = 0.0, 1.0
        for _ in range(20):
            mid = 0.5 * (lo + hi)
            test = [[(1.0 + 0.0j if i == j else 0.0j) + mid * m2_off[i][j] for j in range(d)] for i in range(d)]
            if is_hermitian_psd(test, tol=1e-12):
                lo = mid
            else:
                hi = mid
        mat2 = [[(1.0 + 0.0j if i == j else 0.0j) + lo * m2_off[i][j] for j in range(d)] for i in range(d)]
    c_tp = [[mat2[i][j] * sd[i] * sd[j] for j in range(d)] for i in range(d)]
    return a_tp, b_tp, c_tp


def eval_doc_pair(t1, t2) -> tuple[bool, bool, bool, bool, bool]:
    """Evaluate MG, NP, L1, Envelope-PSD, and a hybrid search over a finite family of cores (Lean Part 5, paper Theorem 31) on one DOC pair."""
    a, b, c = t1
    d_mat, e, f = t2
    dim = len(a)
    g = [[sum(a[i][m] * d_mat[m][j] for m in range(dim)) for j in range(dim)] for i in range(dim)]
    h = [
        [
            complex(g[i][i], 0.0) if i == j else b[i][j] * e[i][j] + c[j][i] * f[i][j]
            for j in range(dim)
        ]
        for i in range(dim)
    ]
    k = [
        [
            complex(g[i][i], 0.0) if i == j else c[i][j] * e[i][j] + b[j][i] * f[i][j]
            for j in range(dim)
        ]
        for i in range(dim)
    ]

    m_off = [[0.0 if i == j else max(abs(h[i][j]), abs(k[i][j])) for j in range(dim)] for i in range(dim)]
    m_env = [[g[i][i] if i == j else -m_off[i][j] for j in range(dim)] for i in range(dim)]
    env_psd = is_real_sym_psd(m_env, tol=1e-11)

    s_vec = [sum(m_off[i]) for i in range(dim)]
    l1_ok = True
    for i in range(dim):
        for j in range(i + 1, dim):
            if m_off[i][j] > 1e-12 and s_vec[i] * s_vec[j] > g[i][i] * g[j][j] + 1e-11:
                l1_ok = False
                break
        if not l1_ok:
            break

    np_ok = True
    for i in range(dim):
        for j in range(i + 1, dim):
            lhs = (
                (a[i][i] * d_mat[i][i] / (dim - 1) + a[i][j] * d_mat[j][i])
                * (a[j][j] * d_mat[j][j] / (dim - 1) + a[j][i] * d_mat[i][j])
            )
            if lhs + 1e-11 < m_off[i][j] ** 2:
                np_ok = False
                break
        if not np_ok:
            break

    m_fl = math.isqrt(dim)
    mg_ok = True
    for i in range(dim):
        for j in range(dim):
            if g[i][j] + 1e-11 < 2.0 * m_fl * math.sqrt(a[i][i] * a[j][j] * d_mat[i][i] * d_mat[j][j]):
                mg_ok = False
                break
        if not mg_ok:
            break

    hybrid_ok = env_psd
    if not hybrid_ok:
        u_h = dominant_hermitian_vec(h)
        u_k = dominant_hermitian_vec(k)
        v_ph = [cmath.exp(0.5j * (cmath.phase(u_h[i]) + cmath.phase(u_k[i]))) for i in range(dim)]
        w_ph = [cmath.exp(0.5j * (cmath.phase(u_h[i]) - cmath.phase(u_k[i]))) for i in range(dim)]
        mag = [math.sqrt(max(0.5 * (abs(u_h[i]) + abs(u_k[i])), 1e-8)) for i in range(dim)]
        cand_mags = (
            [1.0] * dim,
            mag,
            [math.sqrt(max(g[i][i], 1e-12)) for i in range(dim)],
        )
        for p_mag in cand_mags:
            g0 = [[(p_mag[i] ** 2) * (p_mag[j] ** 2) for j in range(dim)] for i in range(dim)]
            alpha_max = min(g[i][j] / max(g0[i][j], 1e-15) for i in range(dim) for j in range(dim))
            v = [p_mag[i] * v_ph[i] for i in range(dim)]
            w = [p_mag[i] * w_ph[i] for i in range(dim)]
            vw = [v[i] * w[i] for i in range(dim)]
            vwc = [v[i] * w[i].conjugate() for i in range(dim)]
            h0 = [[vw[i] * vw[j].conjugate() for j in range(dim)] for i in range(dim)]
            k0 = [[vwc[i] * vwc[j].conjugate() for j in range(dim)] for i in range(dim)]
            for step in range(1, 21):
                al = (step / 20.0) * alpha_max
                g1 = [[g[i][j] - al * g0[i][j] for j in range(dim)] for i in range(dim)]
                if min(g1[i][j] for i in range(dim) for j in range(dim)) < -1e-11:
                    continue
                h1 = [[h[i][j] - al * h0[i][j] for j in range(dim)] for i in range(dim)]
                k1 = [[k[i][j] - al * k0[i][j] for j in range(dim)] for i in range(dim)]
                m1_off = [
                    [0.0 if i == j else max(abs(h1[i][j]), abs(k1[i][j])) for j in range(dim)]
                    for i in range(dim)
                ]
                if any(g1[i][j] * g1[j][i] + 1e-11 < m1_off[i][j] ** 2 for i in range(dim) for j in range(i + 1, dim)):
                    continue
                m1_env = [[g1[i][i] if i == j else -m1_off[i][j] for j in range(dim)] for i in range(dim)]
                if is_real_sym_psd(m1_env, tol=1e-11):
                    hybrid_ok = True
                    break
            if hybrid_ok:
                break

    return mg_ok, np_ok, l1_ok, env_psd, hybrid_ok


def verify_d5_horn_snippet() -> bool:
    """Execute the exact verbatim rational check shown in Box 1."""
    from fractions import Fraction
    d, diag, off = 5, 5, 3
    den = diag + 2 * off
    A = [[Fraction(diag if i == j else
          (off if (i - j) % d in (1, d - 1) else 0), den)
          for j in range(d)] for i in range(d)]
    G = [[sum(A[i][m] * A[m][j] for m in range(d))
          for j in range(d)] for i in range(d)]
    H = [[G[i][i] if i == k else 2 * A[i][k] ** 2
          for k in range(d)] for i in range(d)]
    assert G[0][2] < 4 * A[0][0] * A[2][2]
    assert (A[0][0] ** 2 / 4 + A[0][1] * A[1][0]) ** 2 < H[0][1] ** 2
    assert sum(H[0]) - H[0][0] < G[0][0]
    return True


def verify_d5_horn(e: Emitter) -> None:
    """Verify all exact d = 5 Horn DOC channel quantities over Fraction."""
    e.check("d5_box1_snippet", verify_d5_horn_snippet())
    a5_raw = [
        [Fraction(5 if i == j else (3 if (j - i) % 5 in (1, 4) else 0), 11) for j in range(5)]
        for i in range(5)
    ]
    pivots = exact_ldlt_pivots(a5_raw)
    e.check("d5_a5_pivots_positive", all(p > 0 for p in pivots))
    e.check(
        "d5_a5_exact_pivots",
        pivots == [Fraction(5, 11), Fraction(16, 55), Fraction(35, 176), Fraction(31, 385), Fraction(11, 341)],
    )
    c5 = doc_choi_exact(a5_raw, a5_raw, a5_raw)
    e.check("d5_pt_self_dual", partial_transpose_exact(c5, 5) == c5)

    w_val = Fraction(0)
    for i in range(5):
        ip1 = (i + 1) % 5
        ip2 = (i + 2) % 5
        w_val += (
            c5[i * 5 + i][i * 5 + i]
            + c5[i * 5 + ip2][i * 5 + ip2]
            + c5[ip2 * 5 + i][ip2 * 5 + i]
            - c5[i * 5 + i][ip1 * 5 + ip1]
            - c5[ip1 * 5 + ip1][i * 5 + i]
        )
    e.check("d5_horn_witness_eq_minus_5_11", w_val == Fraction(-5, 11))

    g5 = [[sum(a5_raw[i][k] * a5_raw[k][j] for k in range(5)) for j in range(5)] for i in range(5)]
    h5 = [
        [g5[i][i] if i == j else 2 * a5_raw[i][j] * a5_raw[i][j] for j in range(5)]
        for i in range(5)
    ]
    c5_sq = choi_compose_exact(c5, c5, 5)
    e.check("d5_compose_exact", c5_sq == doc_choi_exact(g5, h5, h5))

    s_row = sum(h5[0][j] for j in range(1, 5))
    e.check("d5_row_l1_36_121", s_row == Fraction(36, 121))
    e.check("d5_g5_diag_43_121", g5[0][0] == Fraction(43, 121))
    e.check("d5_g5_01_30_121", g5[0][1] == Fraction(30, 121))
    e.check("d5_g5_02_9_121", g5[0][2] == Fraction(9, 121))
    e.check("d5_h5_01_18_121", h5[0][1] == Fraction(18, 121))

    mg_rhs = 4 * a5_raw[0][0] * a5_raw[2][2]
    np_base = a5_raw[0][0] * a5_raw[0][0] / 4 + a5_raw[0][1] * a5_raw[1][0]
    np_lhs = np_base ** 2
    np_rhs = h5[0][1] ** 2
    e.check("d5_mg_fails", g5[0][2] < mg_rhs and mg_rhs == Fraction(100, 121))
    e.check("d5_np_fails", np_lhs < np_rhs and np_lhs == Fraction(3721, 234256) and np_rhs == Fraction(324, 14641))

    recon = [[Fraction(0) for _ in range(25)] for _ in range(25)]
    twirl_slots = 0
    class_slots = 0
    w_edge = Fraction(18, 121)
    for i in range(5):
        j = (i + 1) % 5
        for sign in (1, -1):
            vec = [Fraction(0) for _ in range(5)]
            vec[i] = Fraction(1)
            vec[j] = Fraction(sign)
            for r1 in range(5):
                for r2 in range(5):
                    for c1 in range(5):
                        for c2 in range(5):
                            recon[r1 * 5 + r2][c1 * 5 + c2] += (
                                Fraction(1, 2) * w_edge * vec[r1] * vec[c1] * vec[r2] * vec[c2]
                            )
            twirl_slots += 1
    res_mat = [[Fraction(0) for _ in range(5)] for _ in range(5)]
    for i in range(5):
        for j in range(5):
            res = c5_sq[i * 5 + j][i * 5 + j] - recon[i * 5 + j][i * 5 + j]
            assert res > 0
            res_mat[i][j] = res
            recon[i * 5 + j][i * 5 + j] += res
            class_slots += 1
    total_slots = twirl_slots + class_slots
    e.check("d5_35_slot_exact_recon", recon == c5_sq and total_slots == 35)

    # Corollary 2 normalized correlation matrix R = S is diagonally congruent to A_5 o A_5
    # whose 121 * (A_5 o A_5) = circ(25, 9, 0, 0, 9) is strictly diagonally dominant (rank 5)
    b5_sq = [[a5_raw[i][j] * a5_raw[i][j] for j in range(5)] for i in range(5)]
    e.check(
        "d5_schur_sdd_rank5",
        all(b5_sq[i][i] > sum(b5_sq[i][j] for j in range(5) if j != i) for i in range(5))
        and exact_det(b5_sq) > 0,
    )

    # Floating-point values of the eigenvalue formulas of the 5x5 circulants A_5 and M_env(C_{Horn,5}^2)
    a5_eigs = [
        (float(a5_raw[0][0]) + 2.0 * float(a5_raw[0][1]) * math.cos(2.0 * math.pi * m / 5.0))
        for m in range(5)
    ]
    menv5_eigs = [
        (float(g5[0][0]) - 2.0 * float(h5[0][1]) * math.cos(2.0 * math.pi * m / 5.0))
        for m in range(5)
    ]
    a5_min_eig = min(a5_eigs)
    menv5_min_eig = min(menv5_eigs)
    g5_scale = g5[0][0].denominator
    a5_scale = a5_raw[0][0].denominator

    e.emit("d5_dim", len(a5_raw), note="Dimension of Horn DOC witness C_{Horn,5}")
    e.emit("horn_wit_abs_num", abs(w_val.numerator), note="Numerator of |W_Horn(C_{Horn,5})|")
    e.emit("horn_wit_abs_den", w_val.denominator, note="Denominator of |W_Horn(C_{Horn,5})|")
    e.emit("d5_a5_off_num", a5_raw[0][1].numerator, note="Numerator of off-diagonal (A_5)_{0,1}")
    e.emit("d5_a5_twice_off_num", int(2 * a5_raw[0][1] * a5_scale), note="Numerator of 2 (A_5)_{0,1}")
    e.emit("d5_a5_diag_sq_num", int(a5_raw[0][0].numerator ** 2), note="Numerator of (5^2) in (A_5)_{0,0}^2")
    for idx_p in range(1, 5):
        e.emit(f"d5_piv{idx_p}_num", pivots[idx_p].numerator, note=f"Numerator of A_5 LDL^T pivot {idx_p}")
        e.emit(f"d5_piv{idx_p}_den", pivots[idx_p].denominator, note=f"Denominator of A_5 LDL^T pivot {idx_p}")
    e.emit("d5_res_diag_num", int(res_mat[0][0] * g5_scale), note="Residual slot numerator at diagonal (0,0)")
    e.emit("d5_res_adj_num", int(res_mat[0][1] * g5_scale), note="Residual slot numerator at adjacent (0,1)")
    e.emit("d5_res_nonadj_num", int(res_mat[0][2] * g5_scale), note="Residual slot numerator at distance-2 (0,2)")
    e.emit("horn_slots", total_slots, note="Rank-one product decomposition slot count for C_{Horn,5}^2")
    e.emit("horn_twirl_slots", twirl_slots, note="Edge-twirled rank-one product slots for C_{Horn,5}^2")
    e.emit("horn_class_slots", class_slots, note="Classical diagonal residual slots for C_{Horn,5}^2")
    e.emit("d5_g_diag_num", g5[0][0].numerator, note="Numerator of (G_5)_{ii}")
    e.emit("d5_g_adj_num", g5[0][1].numerator, note="Numerator of (G_5)_{i,i+1}")
    e.emit("d5_g_nonadj_num", g5[0][2].numerator, note="Numerator of (G_5)_{i,i+2}")
    e.emit("d5_h_adj_num", h5[0][1].numerator, note="Numerator of (H_5)_{i,i+1}")
    e.emit("d5_row_l1_num", s_row.numerator, note="Numerator of S_i")
    e.emit("d5_den", g5_scale, note="Common denominator of G_5 and H_5")
    e.emit("d5_mg_rhs_num", mg_rhs.numerator, note="Numerator of Marquez Gonzalez threshold")
    e.emit("d5_np_lhs_num", np_lhs.numerator, note="Numerator of Nechita-Park LHS")
    e.emit("d5_np_lhs_den", np_lhs.denominator, note="Denominator of Nechita-Park LHS")
    e.emit("d5_np_rhs_num", np_rhs.numerator, note="Numerator of Nechita-Park RHS")
    e.emit("d5_np_rhs_den", np_rhs.denominator, note="Denominator of Nechita-Park RHS")
    e.emit("d5_env_ratio", round(float(g5[0][0] / s_row), 3), fmt=".3f", note="Ratio (G_5)_{ii}/S_i on C_{Horn,5}^2")
    e.emit("d5_np_ratio", round(float(np_lhs / np_rhs), 2), fmt=".2f", note="NP threshold ratio on C_{Horn,5}^2")
    e.emit("d5_a5_min_eig", round(a5_min_eig, 4), fmt=".4f", note="Minimum eigenvalue of A_5")
    e.emit("d5_menv_min_eig", round(menv5_min_eig, 4), fmt=".4f", note="Minimum eigenvalue of M_env(C_{Horn,5}^2)")


def verify_d4_witness(e: Emitter) -> None:
    """Verify all exact d = 4 DOC channel quantities over Fraction."""
    a4_int = [
        [2, 4, 1, 2],
        [1, 2, 4, 2],
        [4, 1, 2, 2],
        [2, 2, 2, 3],
    ]
    b4_int = [
        [2, 2, 2, 2],
        [2, 2, 2, 2],
        [2, 2, 2, 2],
        [2, 2, 2, 3],
    ]
    a4 = [[Fraction(a4_int[i][j], 9) for j in range(4)] for i in range(4)]
    b4 = [[Fraction(b4_int[i][j], 9) for j in range(4)] for i in range(4)]

    c4 = doc_choi_exact(a4, b4, b4)
    e.check("d4_pt_self_dual", partial_transpose_exact(c4, 4) == c4)
    e.check("d4_bistochastic", all(sum(a4[i]) == 1 for i in range(4)) and all(sum(a4[r][j] for r in range(4)) == 1 for j in range(4)))

    g4 = [[sum(a4[i][k] * a4[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
    h4 = [[g4[i][i] if i == j else 2 * b4[i][j] * b4[i][j] for j in range(4)] for i in range(4)]
    c4_sq = choi_compose_exact(c4, c4, 4)
    e.check("d4_compose_exact", c4_sq == doc_choi_exact(g4, h4, h4))

    m_env_quad = sum(g4[i][i] if i == j else -h4[i][j] for i in range(4) for j in range(4))
    e.check("d4_menv_quad_minus_one_third", m_env_quad == Fraction(-1, 3))

    e.check("d4_mg_33_fails", g4[3][3] == Fraction(7, 27) and 4 * a4[3][3] * a4[3][3] == Fraction(4, 9))
    e.check("d4_mg_03_fails", g4[0][3] == Fraction(20, 81) and 4 * a4[0][0] * a4[3][3] == Fraction(24, 81))
    w01 = a4[0][0] * a4[0][0] / 3 + a4[0][1] * a4[1][0]
    w10 = a4[1][1] * a4[1][1] / 3 + a4[1][0] * a4[0][1]
    np4_lhs = w01 * w10
    np4_rhs = h4[0][1] ** 2
    e.check("d4_np_fails", np4_lhs < np4_rhs and np4_lhs == Fraction(256, 59049) and np4_rhs == Fraction(64, 6561))

    recon = [[Fraction(0) for _ in range(16)] for _ in range(16)]
    core_slots = 0
    res_slots = 0
    core_w = Fraction(8, 81)
    for s1 in (1, -1):
        for s2 in (1, -1):
            for s3 in (1, -1):
                svec = [Fraction(1), Fraction(s1), Fraction(s2), Fraction(s3)]
                for r1 in range(4):
                    for r2 in range(4):
                        for c1 in range(4):
                            for c2 in range(4):
                                recon[r1 * 4 + r2][c1 * 4 + c2] += (
                                    Fraction(1, 8) * core_w * svec[r1] * svec[c1] * svec[r2] * svec[c2]
                                )
                core_slots += 1
    for i in range(4):
        for j in range(4):
            res = c4_sq[i * 4 + j][i * 4 + j] - recon[i * 4 + j][i * 4 + j]
            assert res >= 0
            recon[i * 4 + j][i * 4 + j] += res
            res_slots += 1
    total_slots = core_slots + res_slots
    e.check("d4_24_slot_exact_recon", recon == c4_sq and total_slots == 24)

    # Exact eigenvalues of 9 B_4 = 2 J_4 + E_33 on span{(1,1,1,0)/sqrt(3), e_3}:
    # 2x2 block [[6, 2 sqrt(3)], [2 sqrt(3), 3]] has trace 9 and det 6.
    b4_scale = b4[0][0].denominator
    tr_b4 = 3 * int(b4[0][0] * b4_scale) + int(b4[3][3] * b4_scale)
    det_b4 = 3 * int(b4[0][0] * b4_scale) * int(b4[3][3] * b4_scale) - 3 * int(b4[0][3] * b4_scale) ** 2
    disc_b4 = tr_b4 * tr_b4 - 4 * det_b4
    b4_min_pos_eig = (tr_b4 - math.sqrt(disc_b4)) / (2.0 * b4_scale)
    b4_max_eig = (tr_b4 + math.sqrt(disc_b4)) / (2.0 * b4_scale)
    # Cross-check against 4x4 B_4 matrix positivity and exact Hadamard-square rank 2
    b4_float = [[float(x) for x in row] for row in b4]
    e.check("d4_b4_psd", is_real_sym_psd(b4_float, tol=1e-12))
    b4_sq = [[b4[i][j] * b4[i][j] for j in range(4)] for i in range(4)]
    minors3 = [
        exact_det([[b4_sq[r][c] for c in cols] for r in rows])
        for rows in combinations(range(4), 3)
        for cols in combinations(range(4), 3)
    ]
    minor2_03 = exact_det([[b4_sq[r][c] for c in (0, 3)] for r in (0, 3)])
    e.check("d4_schur_rank2", all(m == 0 for m in minors3) and minor2_03 != 0)

    # Exact min eigenvalue of 81 M_env(C_4^2) has 2x2 block [[0, -8 sqrt(3)], [-8 sqrt(3), 21]]
    g4_scale = g4[0][0].denominator
    tr_env4 = int(g4[3][3] * g4_scale)
    off_env4 = int(h4[0][3] * g4_scale)
    menv4_min_eig = (tr_env4 - math.sqrt(tr_env4 * tr_env4 + 12.0 * off_env4 * off_env4)) / (2.0 * g4_scale)

    mg_33_rhs = 4 * a4[3][3] * a4[3][3]
    mg_03_rhs = 4 * a4[0][0] * a4[3][3]

    e.emit("d4_dim", len(a4_int), note="Dimension of witness C_4")
    e.emit("d4_off_pairs", len(a4_int) * (len(a4_int) - 1), note="Count of off-diagonal pairs in d=4")
    e.emit("d4_quad_81_num", int(abs(m_env_quad) * g4_scale), note="Magnitude over 81 of e^T M_env(C_4^2) e")
    e.emit("d4_a4_den", b4_scale, note="Common denominator of A_4 and B_4")
    e.emit("d4_a4_off_hi", int(a4[0][1] * b4_scale), note="Numerator of 3-cycle A_4 forward edge 4/9")
    e.emit("d4_a4_off_lo", int(a4[1][0] * b4_scale), note="Numerator of 3-cycle A_4 reverse edge 1/9")
    e.emit("d4_a4_off_mid", int(b4[0][1] * b4_scale), note="Numerator of B_4 uniform off-diagonal 2/9")
    e.emit("d4_a4_diag33", int(b4[3][3] * b4_scale), note="Numerator of A_4(3,3)=B_4(3,3)=3/9")
    e.emit("d4_rigid_lhs_num", int((b4[0][1] + b4[1][2] + b4[2][0]) * b4_scale), note="Numerator over 9 of rigidity lower bound 6/9")
    e.emit("d4_rigid_rhs_num", int((a4[0][0] + a4[1][1] + a4[2][2]) * b4_scale // 2), note="Numerator over 9 of rigidity upper bound 3/9")
    e.emit("d4_np_base_num", int(w01.numerator), note="Numerator of d=4 NP split W_01 = 16/243")
    e.emit("d4_np_base_den", int(w01.denominator), note="Denominator of d=4 NP split W_01 = 16/243")
    e.emit("d4_quad_neg_den", m_env_quad.denominator, note="Denominator of e^T M_env(C_4^2) e = -1/3")
    e.emit("d4_slots", total_slots, note="Rank-one product decomposition slot count for C_4^2")
    e.emit("d4_core_slots", core_slots, note="Sign-twirled all-ones core slots for C_4^2")
    e.emit("d4_res_slots", res_slots, note="Classical diagonal residual slots for C_4^2")
    e.emit("d4_den", g4_scale, note="Common denominator of G_4 and H_4")
    e.emit("d4_g_diag_00_num", int(g4[0][0] * g4_scale), note="Entry of 81 G_4 at (0,0)")
    e.emit("d4_g_21_num", int(g4[0][1] * g4_scale), note="Entry of 81 G_4 at (0,1)")
    e.emit("d4_g_24_num", int(g4[0][2] * g4_scale), note="Entry of 81 G_4 at (0,2)")
    e.emit("d4_g_20_num", int(g4[0][3] * g4_scale), note="Entry of 81 G_4 at (0,3)")
    e.emit("d4_g_33_81_num", int(g4[3][3] * g4_scale), note="Entry of 81 G_4 at (3,3)")
    e.emit("d4_h_off_81_num", int(h4[0][1] * g4_scale), note="Off-diagonal entry of 81 H_4")
    e.emit("d4_g_33_num", g4[3][3].numerator, note="Numerator of (G_4)_{33}")
    e.emit("d4_g_33_den", g4[3][3].denominator, note="Denominator of (G_4)_{33}")
    e.emit("d4_mg_33_rhs_num", mg_33_rhs.numerator, note="Numerator of 4 (A_4)_{33}^2")
    e.emit("d4_mg_33_rhs_den", mg_33_rhs.denominator, note="Denominator of 4 (A_4)_{33}^2")
    e.emit("d4_mg_03_rhs_81_num", int(mg_03_rhs * g4_scale), note="Numerator over 81 of 4 (A_4)_{00}(A_4)_{33}")
    e.emit("d4_np_lhs_num", np4_lhs.numerator, note="Numerator of d=4 Nechita-Park LHS")
    e.emit("d4_np_lhs_den", np4_lhs.denominator, note="Denominator of d=4 Nechita-Park LHS")
    e.emit("d4_np_rhs_num", np4_rhs.numerator, note="Numerator of d=4 Nechita-Park RHS")
    e.emit("d4_np_rhs_den", np4_rhs.denominator, note="Denominator of d=4 Nechita-Park RHS")
    e.emit("d4_b4_min_pos_eig", round(b4_min_pos_eig, 4), fmt=".4f", note="Smallest nonzero eigenvalue of B_4")
    e.emit("d4_b4_max_eig", round(b4_max_eig, 4), fmt=".4f", note="Largest eigenvalue of B_4")
    e.emit("d4_menv_min_eig", round(menv4_min_eig, 4), fmt=".4f", note="Minimum eigenvalue of M_env(C_4^2)")


def run_benchmark(e: Emitter) -> None:
    """Run deterministic 1,500-pair saturated-PPT benchmark across d = 4..8."""
    rng = random.Random(20261203)
    tot_mg = tot_np = tot_l1 = tot_env = tot_hyb = 0
    bench_total = 0
    n_per_dim = 300
    for dim in (4, 5, 6, 7, 8):
        c_mg = c_np = c_l1 = c_env = c_hyb = 0
        for _ in range(n_per_dim):
            t1 = sample_ppt_boundary(dim, rng)
            t2 = sample_ppt_boundary(dim, rng)
            mg_ok, np_ok, l1_ok, env_ok, hyb_ok = eval_doc_pair(t1, t2)
            c_mg += int(mg_ok)
            c_np += int(np_ok)
            c_l1 += int(l1_ok)
            c_env += int(env_ok)
            c_hyb += int(hyb_ok)
            bench_total += 1
        tot_mg += c_mg
        tot_np += c_np
        tot_l1 += c_l1
        tot_env += c_env
        tot_hyb += c_hyb
        e.emit(f"bench_d{dim}_mg", c_mg, note=f"MG Theorem 1 pass count at d={dim}")
        e.emit(f"bench_d{dim}_np", c_np, note=f"Nechita-Park Prop 6.2 pass count at d={dim}")
        e.emit(f"bench_d{dim}_l1", c_l1, note=f"Theorem 4(2) l1 pass count at d={dim}")
        e.emit(f"bench_d{dim}_env", c_env, note=f"Theorem 4(1) M_env pass count at d={dim}")
        e.emit(f"bench_d{dim}_hyb", c_hyb, note=f"Theorem 5 hybrid pass count at d={dim}")

    e.check("bench_aggregate_counts_ordered", tot_mg <= tot_np <= tot_l1 <= tot_env <= tot_hyb <= bench_total)
    e.emit("bench_per_dim", n_per_dim, note="input_param: Pairs sampled per dimension d=4..8")
    e.emit("bench_total", bench_total, note="Total saturated-PPT DOC pairs tested across d=4..8")
    e.emit("bench_mg", tot_mg, note="Total MG Theorem 1 passes across 1500 pairs")
    e.emit("bench_np", tot_np, note="Total Nechita-Park Prop 6.2 passes across 1500 pairs")
    e.emit("bench_l1", tot_l1, note="Total Theorem 4(2) l1 passes across 1500 pairs")
    e.emit("bench_env", tot_env, note="Total Theorem 4(1) M_env passes across 1500 pairs")
    e.emit("bench_hyb", tot_hyb, note="Total passes across 1500 pairs in the hybrid search over finitely many cores (Lean Part 5, paper Theorem 31)")
    e.emit("bench_np_pct", round(100.0 * tot_np / bench_total, 1), fmt=".1f", note="NP detection rate %")
    e.emit("bench_l1_pct", round(100.0 * tot_l1 / bench_total, 1), fmt=".1f", note="l1 detection rate %")
    e.emit("bench_env_pct", round(100.0 * tot_env / bench_total, 1), fmt=".1f", note="M_env detection rate %")
    e.emit("bench_hyb_pct", round(100.0 * tot_hyb / bench_total, 1), fmt=".1f", note="Detection rate (%) for the hybrid search over finitely many cores (Lean Part 5, paper Theorem 31)")


def verify_mg_incomparable(e: Emitter) -> None:
    """Verify Marquez Gonzalez (2026, Sec. V, a=2, Z=J_4) passes his Thm. 1 yet has e^T M_env e = -74/361."""
    a_par = Fraction(2)
    r_par = (a_par + Fraction(1, a_par)) / 2
    scale = Fraction(1, 1 + 3 * r_par)
    m2 = [
        [Fraction(1), a_par, Fraction(1, a_par), r_par],
        [Fraction(1, a_par), Fraction(1), a_par, r_par],
        [a_par, Fraction(1, a_par), Fraction(1), r_par],
        [r_par, r_par, r_par, Fraction(1)],
    ]
    a_mg = [[m2[i][j] * scale for j in range(4)] for i in range(4)]
    b_mg = [[scale for _ in range(4)] for _ in range(4)]
    e.check("mg_cex_bistochastic", all(sum(r) == 1 for r in a_mg) and all(sum(a_mg[r][c] for r in range(4)) == 1 for c in range(4)))
    e.check("mg_cex_ppt_pair", all(a_mg[i][j] * a_mg[j][i] >= b_mg[i][j] ** 2 for i in range(4) for j in range(4) if i != j))
    g_mg = [[sum(a_mg[i][k] * a_mg[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
    h_mg = [[g_mg[i][i] if i == j else 2 * b_mg[i][j] ** 2 for j in range(4)] for i in range(4)]
    min_g = min(x for row in g_mg for x in row)
    thresh_mg = 4 * (a_mg[0][0] ** 2)
    env_quad_mg = sum(g_mg[i][i] if i == j else -h_mg[i][j] for i in range(4) for j in range(4))
    e.check("mg_cex_passes_mg_escapes_env", min_g == Fraction(73, 361) and min_g > thresh_mg and env_quad_mg == Fraction(-74, 361))
    e.emit("mg_cex_min_num", min_g.numerator, note="Minimum numerator over 361 of G for MG Sec. V a=2")
    e.emit("mg_cex_thresh_num", thresh_mg.numerator, note="MG Thm. 1 threshold numerator over 361 computed from 4*A_{00}^2")
    e.emit("mg_cex_den", min_g.denominator, note="Common denominator 361 for MG Sec. V a=2")
    e.emit("mg_cex_quad_num", abs(env_quad_mg.numerator), note="Magnitude over 361 of e^T M_env e for MG Sec. V a=2")
    e.emit("mg_cex_scale_num", scale.numerator, note="Numerator of normalized scale 1/s_2 = 4/19 of MG Sec. V a=2")
    e.emit("mg_cex_scale_den", scale.denominator, note="Denominator of normalized scale 1/s_2 = 4/19 of MG Sec. V a=2")


def main() -> None:
    e = Emitter()
    verify_d5_horn(e)
    verify_d4_witness(e)
    verify_mg_incomparable(e)
    run_benchmark(e)
    e.save()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
