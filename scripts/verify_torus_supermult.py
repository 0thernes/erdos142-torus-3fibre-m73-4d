#!/usr/bin/env python3
"""
Independent Pure-Stdlib Python Verification Oracle for Pillar 21:
  `21_torus_3fibre_supermult_and_m73` (`TorusSupermult`)
Zero third-party dependencies (runs natively on Ubuntu GitHub Actions CI).
Independently parses all reverse-peeling witnesses directly from `TorusSupermult/Witnesses.lean`,
re-verifies every peeling step in O(r^2) exact arithmetic, AND runs adversarial negative controls.
"""
import os
import re
import sys


def parse_list_def(src: str, name: str):
    m = re.search(rf"def\s+{re.escape(name)}\s*:\s*List Nat\s*:=\s*\[([^\]]+)\]", src)
    assert m, f"Could not find `def {name}` in Witnesses.lean"
    return [int(tok.strip()) for tok in m.group(1).split(",") if tok.strip()]


def refl_torus(m: int, d: int, c: int, p: int) -> int:
    res = 0
    mult = 1
    for _ in range(d):
        rc = (2 * (c % m) + m - (p % m)) % m
        res += rc * mult
        mult *= m
        c //= m
        p //= m
    return res


def refl_3fibre(c: int, p: int) -> int:
    fc, xy_c = divmod(c, 49)
    yc, xc = divmod(xy_c, 7)
    fp, xy_p = divmod(p, 49)
    yp, xp = divmod(xy_p, 7)
    rf = (2 * fc + 3 - fp) % 3
    rx = (2 * xc + 7 - xp) % 7
    ry = (2 * yc + 7 - yp) % 7
    return 49 * rf + (rx + 7 * ry)


def verify_peel(n: int, refl_fn, order):
    if len(order) != len(set(order)):
        return False
    pres = set()
    for c in order:
        if not (0 <= c < n) or c in pres:
            return False
        for p in pres:
            if refl_fn(c, p) in pres:
                return False
        pres.add(c)
    return True


def main():
    here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    wit_path = os.path.join(here, "TorusSupermult", "Witnesses.lean")
    with open(wit_path, encoding="utf-8") as fh:
        src = fh.read()

    checks = [
        ("wit3Fibre51", 51, 147, refl_3fibre, 38),
        ("witM33", 9, 27, lambda c, p: refl_torus(3, 3, c, p), 0),
        ("witM34", 20, 81, lambda c, p: refl_torus(3, 4, c, p), 0),
        ("witM52", 10, 25, lambda c, p: refl_torus(5, 2, c, p), 9),
        ("witM53", 33, 125, lambda c, p: refl_torus(5, 3, c, p), 30),
        ("witM73", 77, 343, lambda c, p: refl_torus(7, 3, c, p), 76),
        ("witM54", 103, 625, lambda c, p: refl_torus(5, 4, c, p), 100),
        ("witM92", 27, 81, lambda c, p: refl_torus(9, 2, c, p), 25),
        ("witM112", 38, 121, lambda c, p: refl_torus(11, 2, c, p), 36),
        ("witM132", 51, 169, lambda c, p: refl_torus(13, 2, c, p), 49),
    ]

    for name, exp_len, n, rfn, prod_lb in checks:
        xs = parse_list_def(src, name)
        assert len(xs) == exp_len, f"{name}: len={len(xs)} != {exp_len}"
        assert verify_peel(n, rfn, xs), f"{name}: FAILED independent reverse-peeling check!"
        assert len(xs) > prod_lb, f"{name}: did not beat {prod_lb}"
        # Also verify the set is literally reducible from the FULL set via greedy peeling!
        S = set(xs)
        while S:
            free = [c for c in S if all(rfn(c, p) not in S for p in S if p != c)]
            assert free, f"{name}: stuck in forward peeling!"
            S.remove(free[0])
        print(f"[PASS] {name:12s}: |S|={len(xs):3d}/{n:3d} (> product {prod_lb:3d}) verified in BOTH build & forward-peel directions")

    # Verify F_3^4 20-cap is literally 3-AP-free (3-torsion collapse!)
    cap20 = parse_list_def(src, "witM34")
    cap20_set = set(cap20)
    for i, a in enumerate(cap20):
        for b in cap20[i + 1:]:
            c = refl_torus(3, 4, a, b)  # in F_3^4, 2a - b = -a - b = third point on line!
            assert c not in cap20_set, f"3-AP found in witM34: ({a}, {b}, {c})"

    # Verify exact 3-fibre profile (17, 16, 18)
    w51 = parse_list_def(src, "wit3Fibre51")
    prof = tuple(sum(1 for v in w51 if v // 49 == f) for f in range(3))
    assert prof == (17, 16, 18), f"Unexpected 3-fibre profile: {prof}"

    # Adversarial negative controls:
    # 1. Full Z_5 (5 pts) is NOT reducible (every point is a midpoint)
    assert not verify_peel(5, lambda c, p: refl_torus(5, 1, c, p), [0, 1, 2, 3, 4])
    # 2. Corrupting wit3Fibre51 by appending a blocked point (e.g. a midpoint of two existing points) fails!
    found_corrupt = False
    w51_set = set(w51)
    for extra in range(147):
        if extra not in w51_set:
            if not verify_peel(147, refl_3fibre, w51 + [extra]):
                found_corrupt = True
                break
    assert found_corrupt, "Negative control failed to reject blocked 52nd point!"
    print("[PASS] 3-torsion F_3^4 20-cap check, (17,16,18) profile, and adversarial negative controls passed!")
    print("ALL PILLAR 21 INDEPENDENT ORACLE CHECKS PASSED 100%!")


if __name__ == "__main__":
    main()
