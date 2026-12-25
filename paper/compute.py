#!/usr/bin/env python3
"""Hermetic exact-arithmetic verification for sublinear-excess treewidth edge coloring."""

from __future__ import annotations

from fractions import Fraction
from itertools import combinations, permutations
import math
from math import isqrt
from random import Random
from typing import Dict, List, Set, Tuple

from ouropen_emit import Emitter


def d_min(k: int) -> int:
    """Exact smallest integer D >= k with 4*(D - k)^3 >= 27*D^2."""
    d = max(0, k)
    while 4 * (d - k) ** 3 < 27 * d * d:
        d += 1
    return d


def icbrt_floor(n: int) -> int:
    """Exact integer cube root floor: largest r >= 0 with r^3 <= n."""
    if n <= 0:
        return 0
    lo, hi = 0, 1
    while hi**3 <= n:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def lead_tenth_floor(k: int) -> Tuple[int, int]:
    """Exact outward lower tenth of k + 3*(k/2)^(2/3): returns (whole, tenth)."""
    # Largest integer a >= 0 with a/10 <= 3*(k/2)^(2/3) <=> 4*a^3 <= 27000*k^2.
    a = icbrt_floor((27000 * k * k) // 4)
    assert 4 * a**3 <= 27000 * k * k < 4 * (a + 1) ** 3
    return k + a // 10, a % 10


def explicit_upper_bracket(k: int, scale: int = 10**6) -> Tuple[int, int, int, int]:
    """Exact integer-interval bracket for u=(k/2)^(1/3) and 3u^2+3u+7 at `scale`.

    Returns (u_lo, u_hi, num_lo, num_hi) where:
      u_lo / scale <= u <= u_hi / scale,
      num_lo / scale^2 <= 3*u^2 + 3*u + 7 <= num_hi / scale^2.
    """
    rhs = k * (scale**3)
    u_lo = icbrt_floor(rhs // 2)
    exact = 2 * (u_lo**3) == rhs
    u_hi = u_lo if exact else u_lo + 1
    assert 2 * (u_lo**3) <= rhs <= 2 * (u_hi**3)
    num_lo = 3 * u_lo * u_lo + 3 * scale * u_lo + 7 * scale * scale
    num_hi = 3 * u_hi * u_hi + 3 * scale * u_hi + 7 * scale * scale
    return u_lo, u_hi, num_lo, num_hi


def explicit_ceil_exact(k: int) -> int:
    """Exact integer ceiling ceil(k + 3*(k/2)^(2/3) + 3*(k/2)^(1/3) + 7)."""
    scale = 10**6
    while True:
        _, _, num_lo, num_hi = explicit_upper_bracket(k, scale)
        s2 = scale * scale
        c_lo = k + (num_lo + s2 - 1) // s2
        c_hi = k + (num_hi + s2 - 1) // s2
        if c_lo == c_hi:
            return c_lo
        scale *= 10


def q_star_scaled_lo(k: int, scale: int = 10**6) -> int:
    """For k >= 1, largest integer q_lo >= 0 with 4*q_lo^3 <= 27*scale*(k*scale + q_lo)^2.

    Guarantees q_lo / scale <= q_*(k) < (q_lo + 1) / scale with exact integer math.
    """
    if k < 1:
        raise ValueError(f"q_star_scaled_lo requires k >= 1, got {k}")
    lo, hi = 0, (2 * k + 20) * scale
    while 4 * (hi**3) < 27 * scale * ((k * scale + hi) ** 2):
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if 4 * (mid**3) <= 27 * scale * ((k * scale + mid) ** 2):
            lo = mid
        else:
            hi = mid
    assert 4 * (lo**3) <= 27 * scale * ((k * scale + lo) ** 2)
    assert 4 * ((lo + 1) ** 3) > 27 * scale * ((k * scale + lo + 1) ** 2)
    return lo


def poly_mul(*factors: List[int]) -> List[int]:
    """Multiply integer polynomials in ascending coefficient order."""
    out = [1]
    for factor in factors:
        nxt = [0] * (len(out) + len(factor) - 1)
        for i, a in enumerate(out):
            for j, b in enumerate(factor):
                nxt[i + j] += a * b
        out = nxt
    return out


def check_prefix(
    bags: List[Set[int]], depth: List[int], graph: List[Set[int]], k: int
) -> Tuple[int, bool]:
    top = [
        min((i for i, bag in enumerate(bags) if x in bag), key=depth.__getitem__)
        for x in range(len(graph))
    ]
    order = sorted(range(len(graph)), key=lambda x: (-depth[top[x]], x))
    before: Set[int] = set()
    checked = 0
    ok = True
    for v in order:
        bag = bags[top[v]]
        if not (graph[v] - before <= bag):
            ok = False
        prefix = before | {v}
        old = max((len(graph[x] & before) for x in before), default=0)
        new = max(len(graph[x] & prefix) for x in prefix)
        for m in range(max(2, old + 1), new + 1):
            centers = (
                [v]
                if len(graph[v] & before) >= m
                else [x for x in before if len(graph[x] & prefix) >= m]
            )
            if not centers:
                ok = False
            for x in centers:
                low = (graph[x] & prefix) | (graph[x] - bag)
                for t in low:
                    if len(graph[t] - bag) >= m or len(graph[t]) > k + m:
                        ok = False
                checked += 1
        before = prefix
    return checked, ok


def enum_colorings(
    edges: List[Tuple[int, int]], n: int, degree: int
) -> List[Tuple[int, ...]]:
    incident = [set() for _ in range(n)]
    colors: List[int] = []
    out: List[Tuple[int, ...]] = []

    def visit(i: int) -> None:
        if i == len(edges):
            out.append(tuple(colors))
            return
        x, y = edges[i]
        for c in range(degree):
            if c in incident[x] or c in incident[y]:
                continue
            incident[x].add(c)
            incident[y].add(c)
            colors.append(c)
            visit(i + 1)
            colors.pop()
            incident[x].remove(c)
            incident[y].remove(c)

    visit(0)
    return out


def kempe_component(
    t: int,
    edges: List[Tuple[int, int]],
    colors: Tuple[int, ...],
    alpha: int,
    beta: int,
) -> Tuple[Set[int], Set[int]]:
    adjacency: Dict[int, List[Tuple[int, int]]] = {}
    for i, ((x, y), c) in enumerate(zip(edges, colors)):
        if c in (alpha, beta):
            adjacency.setdefault(x, []).append((y, i))
            adjacency.setdefault(y, []).append((x, i))
    seen = {t}
    stack = [t]
    indices: Set[int] = set()
    while stack:
        cur = stack.pop()
        for y, i in adjacency.get(cur, []):
            indices.add(i)
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return seen, indices


def audit_coloring_space(
    edges: List[Tuple[int, int]],
    n: int,
    degree: int,
    states: Set[Tuple[int, ...]],
    critical: bool,
) -> Tuple[bool, int, int, int, int]:
    palette = set(range(degree))
    balance = [0] * n
    switches = 0
    marks = 0
    overlap = 0
    ok = len(states) > 0
    for colors in states:
        missing = [palette.copy() for _ in range(n)]
        for (x, y), c in zip(edges, colors):
            missing[x].remove(c)
            missing[y].remove(c)
        if not missing[0].isdisjoint(missing[1]):
            ok = False
        union = missing[0] | missing[1]
        common = palette - union
        plus = [0] * n
        minus = [0] * n
        for alpha in union:
            root = int(alpha in missing[1])
            for beta in common:
                path, _ = kempe_component(root, edges, colors, alpha, beta)
                ends = [
                    t
                    for t in range(2, n)
                    if (alpha in missing[t]) != (beta in missing[t])
                ]
                marked = path.intersection(ends)
                if len(marked) != 1:
                    ok = False
                for t in ends:
                    if t in marked:
                        if alpha in missing[t]:
                            minus[t] += 1
                        else:
                            plus[t] += 1
                        marks += 1
                    else:
                        _, indices = kempe_component(t, edges, colors, alpha, beta)
                        other = tuple(
                            alpha + beta - c if i in indices else c
                            for i, c in enumerate(colors)
                        )
                        if other not in states:
                            ok = False
                        switches += 1
        if sum(plus) + sum(minus) != len(union) * len(common):
            ok = False
        reached = {
            y for (x, y), c in zip(edges, colors) if x == 0 and c in missing[1]
        }
        for t in range(2, n):
            shared = len(missing[t] & union)
            if shared > overlap:
                overlap = shared
            balance[t] += (
                degree * shared - len(union) * len(missing[t]) + plus[t] - minus[t]
            )
            if critical:
                j = sum(
                    t in e and bool((set(e) - {t}) & reached) for e in edges
                )
                if minus[t] < j * (shared - 2):
                    ok = False
    if any(balance):
        ok = False
    return ok, len(states), marks, switches, overlap


def fmt_int(v: int) -> str:
    return f"{v:,}"


def main() -> None:
    emit = Emitter()

    # 1. Exact crossover vs Bruhn-Gellert-Lang (2k - 1, k >= 4) and Vizing (2k)
    bgl_worse = [k for k in range(4, 200) if d_min(k) > 2 * k - 1]
    bgl_ties = [(k, d_min(k)) for k in range(4, 200) if d_min(k) == 2 * k - 1]
    bgl_first_beat = next(
        (k, d_min(k)) for k in range(4, 200) if d_min(k) < 2 * k - 1
    )
    bgl_strict_range_ok = all(d_min(k) < 2 * k - 1 for k in range(31, 10001))
    emit.check("bgl_strictly_larger_4_to_28", bgl_worse == list(range(4, 29)))
    emit.check("bgl_exact_ties_29_30", bgl_ties == [(29, 57), (30, 59)])
    emit.check("bgl_first_strict_win_31", bgl_first_beat == (31, 60))
    emit.check("bgl_strict_win_31_to_10000", bgl_strict_range_ok)

    viz_ties = [(k, d_min(k)) for k in range(1, 35) if d_min(k) == 2 * k]
    viz_first_beat = next((k, d_min(k)) for k in range(1, 35) if d_min(k) < 2 * k)
    emit.check("vizing_exact_ties_27_28", viz_ties == [(27, 54), (28, 56)])
    emit.check("vizing_first_strict_win_29", viz_first_beat == (29, 57))
    emit.check("exact_equality_27_54", 4 * (54 - 27) ** 3 == 27 * 54**2 == 78732)

    # Exact cubic witnesses at boundary k = bgl_first_beat[0]
    k_win, d_win = bgl_first_beat
    d_below = d_win - 1
    lhs_31_60 = 4 * (d_win - k_win) ** 3
    rhs_31_60 = 27 * d_win**2
    lhs_31_59 = 4 * (d_below - k_win) ** 3
    rhs_31_59 = 27 * d_below**2
    eq_27_54_val = 4 * (viz_ties[0][1] - viz_ties[0][0]) ** 3
    emit.check("boundary_k31_d60_passes", lhs_31_60 >= rhs_31_60)
    emit.check("neg_control_k31_d59_fails", lhs_31_59 < rhs_31_59)
    emit.check(
        "neg_control_k28_exceeds_bgl",
        d_min(28) == 56 and 2 * 28 - 1 == 55 and d_min(28) > 2 * 28 - 1,
    )

    # Exact universal crossover polynomial identities:
    # F_2(31 + n) = 4*(29 + n)^3 - 27*(60 + 2n)^2 = 356 + 3612n + 240n^2 + 4n^3
    # F_1(29 + n) = 4*(28 + n)^3 - 27*(57 + 2n)^2 = 85 + 3252n + 228n^2 + 4n^3
    f2_lhs = [4 * c for c in poly_mul([29, 1], [29, 1], [29, 1])]
    f2_rhs = [27 * c for c in poly_mul([60, 2], [60, 2])] + [0]
    f2_poly = [a - b for a, b in zip(f2_lhs, f2_rhs)]
    f1_lhs = [4 * c for c in poly_mul([28, 1], [28, 1], [28, 1])]
    f1_rhs = [27 * c for c in poly_mul([57, 2], [57, 2])] + [0]
    f1_poly = [a - b for a, b in zip(f1_lhs, f1_rhs)]
    emit.check("poly_crossover_bgl_exact", f2_poly == [356, 3612, 240, 4])
    emit.check("poly_crossover_vizing_exact", f1_poly == [85, 3252, 228, 4])

    # Exact rational identity for real-root sharpness remark:
    # With t in (0, 1), h = 3/(2(1 - t^3)), u = t*h, q_* = 3*h^2, k = 2*u^3:
    # 4*q_*^3 == 27*(k + q_*)^2 and q_* - 3*u^2 - 3*u == (9/4)*(2t^2 + 4t + 3)/(1 + t + t^2)^2.
    sharp_ok = True
    for num in range(1, 20):
        t = Fraction(num, 20)
        h_r = Fraction(3, 2) / (1 - t**3)
        u_r = t * h_r
        q_r = 3 * h_r**2
        k_r = 2 * u_r**3
        if 4 * q_r**3 != 27 * (k_r + q_r) ** 2:
            sharp_ok = False
        lhs_rem = q_r - 3 * u_r**2 - 3 * u_r
        rhs_rem = Fraction(9, 4) * (2 * t**2 + 4 * t + 3) / ((1 + t + t**2) ** 2)
        if lhs_rem != rhs_rem:
            sharp_ok = False
    emit.check("real_root_sharpness_rational_identity", sharp_ok)

    # Concrete worked example at first strict win (k = 31, D = 60)
    walk_q = d_win - k_win
    walk_m = (walk_q + 2) // 3
    walk_s = walk_q - walk_m
    walk_w = walk_m - 1
    walk_u_min = walk_s + 2
    walk_c0_max = d_win - walk_u_min
    # Conservative integral lower bound J = floor(s + 1 - c0_max / s) = 17 <= ceil(s + 1 - c0_max / s) = 18
    walk_j = walk_s + 1 - (walk_c0_max // walk_s + (1 if walk_c0_max % walk_s else 0))
    # Multiply (4) by the fixed constant walk_u_min = 21 throughout (not variable u):
    #   21 * |W| * J * (s - 2*D/u) >= walk_lhs_scaled > walk_rhs_scaled >= 21 * (D - J) * c0
    # holds for every integer u in [walk_u_min, d_win] with c0 = d_win - u <= walk_c0_max.
    walk_lhs_scaled = walk_w * walk_j * (walk_s * walk_u_min - 2 * d_win)
    walk_rhs_scaled = walk_u_min * (d_win - walk_j) * walk_c0_max
    walk_all_u_ok = walk_lhs_scaled > walk_rhs_scaled
    for u_val in range(walk_u_min, d_win + 1):
        c0_val = d_win - u_val
        var_floor = walk_s + 1 - (c0_val // walk_s + (1 if c0_val % walk_s else 0))
        lhs_u = Fraction(walk_u_min * walk_w * walk_j) * (walk_s - Fraction(2 * d_win, u_val))
        rhs_u = Fraction(walk_u_min * (d_win - walk_j) * c0_val)
        if not (var_floor >= walk_j and lhs_u >= walk_lhs_scaled > walk_rhs_scaled >= rhs_u):
            walk_all_u_ok = False
    emit.check("worked_example_k31_d60_violates_averaging", walk_all_u_ok)

    # 2. Exact integer-interval checks for explicit Lean two-sided bounds on 0 <= k <= 5000
    scale = 10**6
    s2 = scale * scale
    explicit_ok = True
    max_slack_hi_num = 0
    explicit_checked_ks: List[int] = []
    for k in range(0, 5001):
        explicit_checked_ks.append(k)
        dm = d_min(k)
        # Necessary bound D >= k + 3*(k/2)^(2/3) <=> 4*(D - k)^3 >= 27*k^2 (exact integer)
        d_up = explicit_ceil_exact(k)
        if 4 * (dm - k) ** 3 < 27 * k * k or dm > d_up:
            explicit_ok = False
        if 4 * (d_up - k) ** 3 < 27 * d_up * d_up:
            explicit_ok = False
        if k >= 1:
            _, _, _, num_hi = explicit_upper_bracket(k, scale)
            q_lo = q_star_scaled_lo(k, scale)
            slack_hi_num = num_hi - scale * q_lo
            if slack_hi_num > max_slack_hi_num:
                max_slack_hi_num = slack_hi_num
    # Certified outward upward rounding to hundredths (never understates upper bound)
    max_slack_upper_cents = (max_slack_hi_num * 100 + s2 - 1) // s2
    emit.check("explicit_lean_bounds_0_to_5000", explicit_ok)

    # 3. Exact integer polynomial expansions for cubic_threshold_strict & sufficient_excess_explicit
    h_poly = [3, 1]
    h2 = poly_mul(h_poly, h_poly)
    h3 = poly_mul(h_poly, h_poly, h_poly)

    def eval_h(a: int, b: int, c: int, d: int) -> List[int]:
        return [
            a * x + b * y + c * z + d * t
            for x, y, z, t in zip(h3, h2 + [0], h_poly + [0, 0], [1, 0, 0, 0])
        ]

    rhs_poly = poly_mul(eval_h(2, -2, 1, 0), eval_h(2, -2, 0, -1))
    exp_b0 = [171, 345, 282, 116, 24, 2]
    exp_b1 = [120, 286, 259, 113, 24, 2]
    lhs_b0 = poly_mul(eval_h(0, 1, 0, -1), eval_h(0, 2, -1, 1), eval_h(0, 2, -2, 0))
    lhs_b1 = poly_mul(eval_h(0, 1, 0, 0), eval_h(0, 2, -1, 0), eval_h(0, 2, -2, -1))
    diff_b0 = [x - y for x, y in zip(lhs_b0, rhs_poly + [0] * 3)]
    diff_b1 = [x - y for x, y in zip(lhs_b1, rhs_poly + [0] * 3)]
    emit.check("poly_diff_b0_exact", diff_b0 == exp_b0 + [0] * 4)
    emit.check("poly_diff_b1_exact", diff_b1 == exp_b1 + [0] * 4)

    chord_ok = True
    for h_num in range(31, 41):
        h = Fraction(h_num, 10)

        def f_lhs(x: Fraction) -> Fraction:
            return (h**2 + x - 1) * (2 * h**2 - x + 1 - h) * (2 * h**2 - x - 2 * h)

        f_rhs = (2 * h**3 - 2 * h**2 + h) * (2 * h**3 - 2 * h**2 - 1)
        for b_num in range(0, 11):
            b = Fraction(b_num, 10)
            excess = f_lhs(b) - ((1 - b) * f_lhs(Fraction(0)) + b * f_lhs(Fraction(1)))
            if excess != b * (1 - b) * (3 * h**2 - 3 * h + 1 - b) or excess < 0:
                chord_ok = False
            if not (f_lhs(b) > f_rhs):
                chord_ok = False
    emit.check("chord_concavity_identity_rational_grid", chord_ok)

    # Negative control: cubic_threshold_strict fails below h = 3 (e.g. h = 3/2, b = 1)
    h_neg = Fraction(3, 2)
    b_neg = Fraction(1)
    lhs_neg = (h_neg**2 + b_neg - 1) * (2 * h_neg**2 - b_neg + 1 - h_neg) * (2 * h_neg**2 - b_neg - 2 * h_neg)
    rhs_neg = (2 * h_neg**3 - 2 * h_neg**2 + h_neg) * (2 * h_neg**3 - 2 * h_neg**2 - 1)
    emit.check("neg_control_cubic_small_h_fails", lhs_neg < rhs_neg)

    # Explicit sufficient_excess_explicit polynomial identity check
    suff_poly_ok = True
    for u_num in range(0, 10):
        for r_num in range(0, 5):
            u = Fraction(u_num, 3)
            r = Fraction(r_num, 2)
            k_f = 2 * u**3
            q_f = 3 * u**2 + 3 * u + 7 + r
            d_f = k_f + q_f
            expected = (
                4 * r**3
                + (36 * u**2 + 36 * u + 57) * r**2
                + (108 * u**4 + 108 * u**3 + 450 * u**2 + 342 * u + 210) * r
                + (513 * u**4 + 378 * u**3 + 1143 * u**2 + 630 * u + 49)
            )
            if 4 * q_f**3 - 27 * d_f**2 != expected:
                suff_poly_ok = False
    emit.check("sufficient_excess_poly_identity", suff_poly_ok)

    # 4. Unsimplified averaging inequality (4) sweep across 1 <= q <= 100000
    q_sweep_last = 0
    q_sweep_nontrivial = 0
    q_sweep_ok = True
    for q in range(1, 100001):
        q_sweep_last = q
        deg = isqrt(4 * q**3 // 27)
        if deg <= 2 * q:
            continue
        m = (q + 2) // 3
        s = q - m
        u_i = s + 2
        c_i = deg - u_i
        num = s * (s + 1) - c_i
        if not (2 <= m < q and 0 < 2 * num <= s * deg):
            q_sweep_ok = False
        lhs_i = (m - 1) * num * (s * u_i - 2 * deg)
        rhs_i = (deg * s - num) * c_i * u_i
        if not (lhs_i > rhs_i):
            q_sweep_ok = False
        q_sweep_nontrivial += 1
    emit.check("unsimplified_averaging_sweep_100k", q_sweep_ok and q_sweep_nontrivial > 0)

    # 5. Generated tree-decomposition prefix center probe (560 decompositions)
    rng = Random(160305018)
    decomp_trials = 0
    prefix_centers_checked = 0
    prefix_all_ok = True
    for k in range(1, 8):
        for trial in range(80):
            decomp_trials += 1
            bags = [set(range(k + 1))]
            depth = [0]
            for i in range(1, 19):
                parent = (i - 1, 0, rng.randrange(i))[trial % 3]
                bag = bags[parent].copy()
                bag.remove(rng.choice(sorted(bag)))
                bag.add(k + i)
                bags.append(bag)
                depth.append(1 + depth[parent])
            graph = [set() for _ in range(len(bags) + k)]
            possible = set()
            for bag in bags:
                possible.update(combinations(sorted(bag), 2))
            for x, y in sorted(possible):
                if rng.randrange(4) <= trial % 4:
                    graph[x].add(y)
                    graph[y].add(x)
            cnt, ok_p = check_prefix(bags, depth, graph, k)
            prefix_centers_checked += cnt
            if not ok_p:
                prefix_all_ok = False
    emit.check(
        "prefix_decompositions_560_trials",
        prefix_all_ok and decomp_trials == 560 and prefix_centers_checked > 0,
    )

    # 6. Exact coloring-space Kempe exchange audits
    k5_edges = [e for e in combinations(range(5), 2) if e not in ((0, 1), (3, 4))]
    k5_states = set(enum_colorings(k5_edges, 5, 4))
    k5_ok, k5_cols, k5_marks, k5_sw, k5_ov = audit_coloring_space(
        k5_edges, 5, 4, k5_states, critical=True
    )
    emit.check("kempe_space_k5_minus_2e", k5_ok and k5_cols > 0)

    petersen = [
        (0, 1), (0, 4), (0, 5), (1, 2), (1, 6), (2, 3),
        (2, 7), (3, 4), (3, 8), (5, 7), (5, 8), (6, 8),
    ]
    pet_noncol = len(enum_colorings(petersen, 9, 3)) == 0
    pet_crit = all(
        len(enum_colorings([e for e in petersen if e != rm], 9, 3)) > 0
        for rm in petersen
    )
    emit.check("neg_control_petersen_minus_v_critical", pet_noncol and pet_crit)
    pet_states = set(enum_colorings(petersen[1:], 9, 3))
    pet_ok, pet_cols, pet_marks, pet_sw, pet_ov = audit_coloring_space(
        petersen[1:], 9, 3, pet_states, critical=True
    )
    emit.check("kempe_space_petersen_minus_v", pet_ok and pet_sw > 0)

    twostar_edges = [(0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (8, 9)]
    twostar_states = {
        left + right + (c,)
        for left in permutations((0, 1, 2))
        for right in permutations((2, 3, 4))
        for c in range(5)
    }
    ts_ok, ts_cols, ts_marks, ts_sw, ts_ov = audit_coloring_space(
        twostar_edges, 10, 5, twostar_states, critical=False
    )
    emit.check("kempe_space_twostar_high_overlap", ts_ok and ts_sw > 0 and ts_ov >= 3)

    neg_controls_count = sum(
        1 for c in emit.checks if c["name"].startswith("neg_control_") and c["ok"]
    )
    recorded_checks_total = sum(1 for c in emit.checks if c["ok"])

    # Emit exact LaTeX values (all derived from computation, zero pasted literals)
    bgl_strict_max = max(k for k in range(31, 10001) if d_min(k) < 2 * k - 1)
    emit.emit("k_tie_vizing_1", viz_ties[0][0], note="First k where D_min(k) ties Vizing 2k")
    emit.emit("d_tie_vizing_1", viz_ties[0][1], note="D_min(27) = 54 = 2*27")
    emit.emit("k_tie_vizing_2", viz_ties[1][0], note="Second k where D_min(k) ties Vizing 2k")
    emit.emit("d_tie_vizing_2", viz_ties[1][1], note="D_min(28) = 56 = 2*28")
    emit.emit("eq_27_54", eq_27_54_val, note="Exact equality 4*27^3 = 27*54^2 = 78732")

    emit.emit("k_last_larger_bgl", bgl_worse[-1], note="Largest k where D_min(k) > 2k - 1")
    emit.emit("k_tie_bgl_1", bgl_ties[0][0], note="First k where D_min(k) = 2k - 1")
    emit.emit("d_tie_bgl_1", bgl_ties[0][1], note="D_min(29) = 57 = 2*29 - 1")
    emit.emit("k_tie_bgl_2", bgl_ties[1][0], note="Second k where D_min(k) = 2k - 1")
    emit.emit("d_tie_bgl_2", bgl_ties[1][1], note="D_min(30) = 59 = 2*30 - 1")
    emit.emit("k_first_beat_bgl", k_win, note="Smallest k where D_min(k) < 2k - 1")
    emit.emit("d_first_beat_bgl", d_win, note="D_min(31) = 60")
    emit.emit("bgl_at_31", 2 * k_win - 1, note="Bruhn-Gellert-Lang bound 2*31 - 1 = 61")
    emit.emit("lhs_31_60", lhs_31_60, note="4*(60 - 31)^3 at k = 31, D = 60")
    emit.emit("rhs_31_60", rhs_31_60, note="27*60^2 at k = 31, D = 60")
    emit.emit("lhs_31_59", lhs_31_59, note="4*(59 - 31)^3 at k = 31, D = 59")
    emit.emit("rhs_31_59", rhs_31_59, note="27*59^2 at k = 31, D = 59")

    emit.emit("crossover_check_max_k", bgl_strict_max, note="Maximum k verified for D_min(k) < 2k - 1")
    emit.emit("explicit_check_max_k", max(explicit_checked_ks), note="Maximum k verified for explicit Lean bounds")
    emit.emit(
        "max_explicit_slack",
        f"{max_slack_upper_cents // 100}.{max_slack_upper_cents % 100:02d}",
        note="Certified upward-rounded upper bound on (3u^2 + 3u + 7) - q_*(k) over 1 <= k <= 5000",
    )

    emit.emit("q_sweep_max", q_sweep_last, note="Maximum q in unsimplified averaging inequality sweep")
    emit.emit("q_sweep_nontrivial", q_sweep_nontrivial, note="Nontrivial upper endpoints with D > 2q checked for q <= 100000")
    emit.emit("decomp_trials", decomp_trials, note="Generated tree decompositions tested for prefix center properties")
    emit.emit("prefix_centers_checked", prefix_centers_checked, note="Total prefix center instances checked across 560 decompositions")

    emit.emit("k5_colorings", k5_cols, note="Proper 4-edge-colorings of K_5 - e1 - e2")
    emit.emit("k5_marks", k5_marks, note="Total Kempe marks in K_5 - e1 - e2", auxiliary=True)
    emit.emit("k5_switches", k5_sw, note="Unmarked Kempe switches in K_5 - e1 - e2", auxiliary=True)
    emit.emit("pet_colorings", pet_cols, note="Proper 3-edge-colorings of Petersen - v - e")
    emit.emit("pet_marks", pet_marks, note="Total Kempe marks in Petersen - v - e", auxiliary=True)
    emit.emit("pet_switches", pet_sw, note="Unmarked Kempe switches in Petersen - v - e", auxiliary=True)
    emit.emit("twostar_colorings", ts_cols, note="Colorings in two-star high-overlap control")
    emit.emit("twostar_marks", ts_marks, note="Total Kempe marks in two-star control", auxiliary=True)
    emit.emit("twostar_switches", ts_sw, note="Unmarked Kempe switches in two-star control", auxiliary=True)
    emit.emit("twostar_max_overlap", ts_ov, note="Maximum overlap T_t in two-star control")

    emit.emit("neg_controls_count", neg_controls_count, note="Independent negative controls verified")
    emit.emit("recorded_checks_total", recorded_checks_total, note="Total emit.check verification invariants passed")

    emit.emit("walk_q", walk_q, note="Excess q = D - k at worked example k = 31, D = 60")
    emit.emit("walk_m", walk_m, note="Prefix parameter m = ceil(q/3) at k = 31, D = 60")
    emit.emit("walk_s", walk_s, note="Deficit s = q - m at k = 31, D = 60")
    emit.emit("walk_w", walk_w, note="Fixed set size |W| = m - 1 at k = 31, D = 60")
    emit.emit("walk_u_min", walk_u_min, note="Minimum |U| = s + 2 at k = 31, D = 60")
    emit.emit("walk_c0_max", walk_c0_max, note="Maximum |C| = D - u_min at k = 31, D = 60")
    emit.emit("walk_j", walk_j, note="Integral reached-neighbor lower bound J at k = 31, D = 60")
    emit.emit("walk_lhs_scaled", walk_lhs_scaled, note="Fixed-factor u_min=21 scaled LHS lower bound of (4) at k = 31, D = 60")
    emit.emit("walk_rhs_scaled", walk_rhs_scaled, note="Fixed-factor u_min=21 scaled RHS upper bound of (4) at k = 31, D = 60")

    # Key benchmark values for prose references
    for k in (100, 1000, 10000):
        dm = d_min(k)
        bgl = 2 * k - 1
        emit.emit(f"dmin_k{k}", dm, note=f"Exact D_min({k})")
        emit.emit(f"bgl_k{k}", bgl, note=f"Bruhn-Gellert-Lang bound 2k - 1 at k = {k}")
        emit.emit(f"saving_k{k}", bgl - dm, note=f"Degree saving (2k - 1) - D_min(k) at k = {k}")

    # Emit exact LaTeX benchmark table rows (outward lower tenths for Lead)
    bench_ks = [4, 27, 28, 29, 30, 31, 50, 100, 500, 1000, 10000]
    bench_lines: List[str] = []
    for k in bench_ks:
        dm = d_min(k)
        bgl = 2 * k - 1
        lead_w, lead_t = lead_tenth_floor(k)
        lead_str = f"{fmt_int(lead_w)}.{lead_t}"
        explicit_up = explicit_ceil_exact(k)
        conj = k + math.isqrt(k - 1) + 1
        sav = bgl - dm
        sav_str = f"$+{fmt_int(sav)}$" if sav > 0 else (f"${sav}$" if sav < 0 else "$0$")
        bench_lines.append(
            f"${fmt_int(k)}$ & ${fmt_int(bgl)}$ & ${fmt_int(dm)}$ & "
            f"${fmt_int(dm - k)}$ & ${lead_str}$ & ${fmt_int(explicit_up)}$ & "
            f"${fmt_int(conj)}$ & {sav_str} \\\\"
        )
    emit.emit_table("benchmark_table_rows", "\n".join(bench_lines))

    # Emit exact coloring-space diagnostic table rows
    diag_lines = [
        f"$K_5 - 34 - 01$ ($D=4$, crit.) & {fmt_int(k5_cols)} & {fmt_int(k5_marks)} & {fmt_int(k5_sw)} & ${k5_ov}$ & $0$ \\\\",
        f"Petersen $- v_9 - 01$ ($D=3$, crit.) & {fmt_int(pet_cols)} & {fmt_int(pet_marks)} & {fmt_int(pet_sw)} & ${pet_ov}$ & $0$ \\\\",
        f"Two stars $+ K_2$ (fixed pal., $D=5$) & {fmt_int(ts_cols)} & {fmt_int(ts_marks)} & {fmt_int(ts_sw)} & ${ts_ov}$ & $0$ \\\\",
    ]
    emit.emit_table("exchange_diag_table_rows", "\n".join(diag_lines))

    emit.save()
    print(
        f"OK: {recorded_checks_total} checks; q_sweep_nontrivial={q_sweep_nontrivial}; "
        f"prefix_centers={prefix_centers_checked}; k5={k5_cols}, pet={pet_cols}, ts={ts_cols}"
    )


if __name__ == "__main__":
    main()
