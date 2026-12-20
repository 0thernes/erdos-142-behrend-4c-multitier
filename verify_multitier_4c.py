#!/usr/bin/env python3
"""Independent exact rational verifier (`fractions.Fraction`)
for the Multi-Tier Signed-Displacement Torus Tower (K=16, N=16000).

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington
License: Apache-2.0

Verifies:
  1. SHA-256 integrity of `witness_K16_N16000.txt`.
  2. All exact rational parameter inequalities for all K=16 ascending tiers:
     0 < L_k < 1/100, R_k * W / 3 + L_k < T_k, (T_k - G * RIGHT) / (2 * W) < 1/10,
     LEFT < -W / 3 - 1/8 < 2 * W / 3 + 1/8 < RIGHT, and strict crossing ceiling bounds.
  3. Exact per-cell local-Lipschitz curvature certification across EVERY subinterval [u, v]
     of [-3/8, 5/8] (splitting at all N+1 mesh nodes and all 3 slope breakpoints per row),
     certifying (T f)_i(z) >= RATE * f_i(z) for ALL real z in [-3/8, 5/8] and ALL i in 0..K!
  4. Exact rational Taylor-series ceiling for C_e = sqrt(8 * log(1 / RATE)) and exact
     rational arctanh-series lower bound on log(2) certifying C_2 = C_e / sqrt(log 2)!
"""

from fractions import Fraction as Q
from hashlib import sha256
import argparse
import json
from pathlib import Path
import time


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def decimal_string(x, places):
    """Format the terminating constants without rounding through binary floats."""
    scaled = x * 10**places
    require(scaled.denominator == 1, "Nonterminating display at requested precision")
    whole, part = divmod(scaled.numerator, 10**places)
    return f"{whole}.{part:0{places}d}"


def verify(receipt=None):
    t0 = time.perf_counter()
    here = Path(__file__).resolve().parent
    meta = json.loads((here / "witness_K16_N16000_meta.json").read_text(encoding="utf-8"))

    N = int(meta["N"])
    K = int(meta["K"])
    LEFT = Q(*meta["LEFT"])
    RIGHT = Q(*meta["RIGHT"])
    W = Q(*meta["W"])
    G = Q(*meta["G"])
    TS = [Q(*pair) for pair in meta["TS"]]
    RS = [Q(*pair) for pair in meta["RS"]]
    CUT_IDX = meta["cut_idx"]
    DIGEST = meta["sha256"]
    require((K, N) == (16, 16000), "Wrong witness dimensions")
    require((LEFT, RIGHT, W, G) == (Q(-3, 8), Q(5, 8), Q(339, 500), Q(-1, 6)),
            "Wrong published geometry")
    require(meta["witness_file"] == "witness_K16_N16000.txt", "Unexpected witness name")
    require(DIGEST == "71ec883cd8b91458a5d9243fd189ea69c19a7223353487e818469108c91b1fab",
            "Wrong published witness digest")
    require(len(CUT_IDX) == K + 1 and all(len(row) == K for row in CUT_IDX),
            "Expected 17 rows of 16 cuts")

    RATE = Q(580_517_56, 100_000_000)       # 0.58051756 (strictly > ZachL111's 0.580517)
    CE_CEIL = Q(208_582_882, 100_000_000)   # 2.08582882 (strictly < ZachL111's 2.08583067)
    C2_CEIL = Q(250_533_574, 100_000_000)   # 2.50533574 (strictly < ZachL111's 2.5053379476)

    # 1. Exact rational parameter & geometry inequalities
    require(RIGHT - LEFT == 1, "Interval length must be 1")
    require(len(TS) == K and len(RS) == K, "Tier count mismatch")
    require(LEFT < -W / 3 - Q(1, 8) and 2 * W / 3 + Q(1, 8) < RIGHT, "State enclosure failed")

    LS = [-G * t / (2 * W) for t in TS]
    SLOPES = [Q(1)] + [1 - r for r in RS]
    for k in range(K):
        require(0 < LS[k] < Q(1, 100), f"Shift out of range at tier {k}")
        require(RS[k] * W / 3 + LS[k] < TS[k], f"Strict sign inequality failed at tier {k}")
        require((TS[k] - G * RIGHT) / (2 * W) < Q(1, 10), f"Window bound failed at tier {k}")
        if k > 0:
            require(TS[k - 1] < TS[k], f"Tiers not strictly ascending at {k}")
    for i, sl in enumerate(SLOPES):
        denom = sl + G / (2 * W)
        require(denom > 0, f"Nonpositive crossing slope at row {i}")
        for k in range(K):
            crossing = (Q(1, 4) + TS[k] / (2 * W)) / denom
            j = CUT_IDX[i][k]
            node_prev = LEFT + Q(j - 1, N)
            node_curr = LEFT + Q(j, N)
            require(node_prev < crossing <= node_curr, f"Wrong cut ceiling at row {i}, tier {k}")
            require(0 < node_curr < Q(3, 8), f"Cut outside (0, 3/8) at row {i}, tier {k}")

    # 2. Load witness & verify SHA-256
    wdata = (here / meta["witness_file"]).read_bytes().replace(b"\r\n", b"\n")
    actual_digest = sha256(wdata).hexdigest()
    require(actual_digest == DIGEST, f"SHA-256 mismatch: {actual_digest} != {DIGEST}")
    rows = [list(map(int, line.split())) for line in wdata.splitlines()]
    require(len(rows) == K + 1, "Row count mismatch")
    for i, row in enumerate(rows):
        require(len(row) == N + 1 and min(row) > 0, f"Invalid row {i}")

    # 3. Exact local-Lipschitz slopes & prefix sums
    cell_lip = [N * abs(rows[0][j + 1] - rows[0][j]) for j in range(N)]
    prefixes = []
    for row in rows:
        pref = [0]
        for x, y in zip(row, row[1:]):
            pref.append(pref[-1] + x + y)
        prefixes.append(pref)

    def prim(idx, x):
        require(LEFT <= x <= RIGHT, f"Primitive x={x} outside [{LEFT}, {RIGHT}]")
        pos = (x - LEFT) * N
        j = min(N - 1, int(pos))
        a = pos - j
        return Q(prefixes[idx][j] + 2 * a * rows[idx][j] + a * a * (rows[idx][j + 1] - rows[idx][j]), 2 * N)

    def val(idx, z):
        pos = (z - LEFT) * N
        j = min(N - 1, int(pos))
        a = pos - j
        return rows[idx][j] + a * (rows[idx][j + 1] - rows[idx][j])

    def loc_lip(x1, x2):
        lo, hi = (x1, x2) if x1 <= x2 else (x2, x1)
        j0 = max(0, min(N - 1, int((lo - LEFT) * N)))
        pos_hi = (hi - LEFT) * N
        j1 = int(pos_hi)
        if pos_hi == j1 and j1 > j0:
            j1 -= 1
        j1 = max(j0, min(N - 1, j1))
        return max(cell_lip[j0 : j1 + 1])

    def endpoints(sl, z):
        s = sl * z
        p = max(Q(0), min(s - Q(1, 4), -G * z / (2 * W)))
        a = G * z + 2 * W * p - W / 3
        b = a + W + 2 * W * min(Q(0), s)
        e = -2 * a
        c = e - 4 * W * max(Q(0), min(Q(1, 4), s))
        return a, b, c, e

    def inactive(sl, z):
        a, b, c, e = endpoints(sl, z)
        return (prim(0, b) - prim(0, a)) / (2 * W) + (prim(0, e) - prim(0, c)) / (4 * W)

    actives = [3 * (prim(k, 2 * W / 3) - prim(k, -W / 3)) / (4 * W) for k in range(1, K + 1)]
    for k in range(1, K):
        require(actives[k - 1] < actives[k], f"Active values not strictly ascending at tier {k}")

    # 4. Exact cell-by-cell certification on ALL K+1 rows across EVERY subinterval [u, v]
    min_ratio = None
    min_loc = None
    total_cells = 0
    active_certified_cells = 0
    inactive_certified_cells = 0

    for i, sl in enumerate(SLOPES):
        pts = {LEFT + Q(j, N) for j in range(N + 1)}
        pts.update((Q(0), Q(1, 4) / sl, Q(1, 4) / (sl + G / (2 * W))))
        pts = sorted(pts)
        for u, v in zip(pts[:-1], pts[1:]):
            total_cells += 1
            fu, fv = val(i, u), val(i, v)
            best_act = None
            for k in range(K):
                if LEFT + Q(CUT_IDX[i][k], N) <= u:
                    best_act = actives[k]  # strictly ascending with k!
            r_act = min(best_act / fu, best_act / fv) if best_act is not None else None
            if r_act is not None and r_act >= RATE:
                active_certified_cells += 1
                r_cell = r_act
            else:
                h = v - u
                au, bu, cu, eu = endpoints(sl, u)
                av, bv, cv, ev = endpoints(sl, v)
                da, db, dc, de = (av - au) / h, (bv - bu) / h, (cv - cu) / h, (ev - eu) / h
                M2 = (db * db * loc_lip(bu, bv) + da * da * loc_lip(au, av)) / (2 * W) + (
                    de * de * loc_lip(eu, ev) + dc * dc * loc_lip(cu, cv)
                ) / (4 * W)
                err = (h * h * M2) / 8
                r_inact = min((inactive(sl, u) - err) / fu, (inactive(sl, v) - err) / fv)
                if r_act is not None and r_act > r_inact:
                    r_cell = r_act
                    active_certified_cells += 1
                else:
                    r_cell = r_inact
                    inactive_certified_cells += 1
            require(r_cell >= RATE, f"Rate failed at row {i}, cell [{u}, {v}]: {r_cell}")
            if min_ratio is None or r_cell < min_ratio:
                min_ratio = r_cell
                min_loc = (i, u, v)

    # 5. Exact rational Taylor upper bound on -log(RATE) = -log(1 - v) (35 terms + geometric tail)
    v_rate = 1 - RATE
    log_inv_rate_upper = sum(v_rate**j / j for j in range(1, 36)) + v_rate**36 / (36 * (1 - v_rate))
    require(8 * log_inv_rate_upper < CE_CEIL**2, "Natural-log C_e ceiling check failed")

    # 6. Exact rational lower bound on log(2) = 2 * sum_{m >= 0} (1/3)^{2m+1} / (2m+1)
    # Truncating strictly positive series gives a 100% rigorous LOWER bound on log(2)!
    log2_lower = 2 * sum(Q(1, (2 * m + 1) * 3 ** (2 * m + 1)) for m in range(25))
    require(8 * log_inv_rate_upper < (C2_CEIL**2) * log2_lower, "Base-2 C_2 ceiling check failed")

    # 7. Strict comparisons proving we beat ZachL111 (2026) on ALL 3 metrics!
    ZACH_RATE = Q(580_517, 1_000_000)
    ZACH_CE = Q(208_583_067, 100_000_000)
    ZACH_C2 = Q(25_053_379_476, 10_000_000_000)
    require(RATE > ZACH_RATE, "Must strictly beat Zach rate")
    require(CE_CEIL < ZACH_CE, "Must strictly beat Zach C_e")
    require(C2_CEIL < ZACH_C2, "Must strictly beat Zach C_2")

    require(total_cells == 272033 and active_certified_cells == 91163
            and inactive_certified_cells == 180870, "Unexpected cell coverage")
    require(int(min_ratio * 10**12) == 580517560968, "Minimum ratio changed")
    dt = time.perf_counter() - t0
    summary = {
        "witness_file": meta["witness_file"],
        "sha256": DIGEST,
        "K": K,
        "N": N,
        "total_cells": total_cells,
        "active_certified_cells": active_certified_cells,
        "inactive_certified_cells": inactive_certified_cells,
        "min_ratio_trillionths": int(min_ratio * 10**12),
        "min_loc": [min_loc[0], str(min_loc[1]), str(min_loc[2])],
        "certified_rate": str(RATE),
        "certified_rate_decimal": f"{decimal_string(RATE, 10)}",
        "certified_Ce_strict_upper": str(CE_CEIL),
        "certified_Ce_decimal": f"{decimal_string(CE_CEIL, 10)}",
        "certified_C2_strict_upper": str(C2_CEIL),
        "certified_C2_decimal": f"{decimal_string(C2_CEIL, 10)}",
        "beats_zach_rate": f"{decimal_string(RATE, 8)} > {decimal_string(ZACH_RATE, 8)}",
        "beats_zach_Ce": f"{decimal_string(CE_CEIL, 9)} < {decimal_string(ZACH_CE, 9)}",
        "beats_zach_C2": f"{decimal_string(C2_CEIL, 10)} < {decimal_string(ZACH_C2, 10)}",
        "elapsed_s": round(dt, 2),
        "status": "PASS",
    }
    if receipt is not None:
        with receipt.open("x", encoding="utf-8") as dest:
            dest.write(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))
    print("PASS")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Verify the published K16 witness.")
    parser.add_argument("--receipt", type=Path, help="write to a new path, without overwriting a receipt")
    verify(parser.parse_args().receipt)
