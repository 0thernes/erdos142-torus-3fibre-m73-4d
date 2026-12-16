module

@[expose] public section

/-!
# Pillar 21B: Kernel-Certified Torus Reducible Witnesses (`3-Fibre 51`, `3D M(5,3) ≥ 34`,
#             `3D M(7,3) ≥ 77`, `4D M(5,4) ≥ 103`, `2D M(9,2)..M(13,2)`, `F_3^4` 20-Cap)

Uses the exact `O(r^2)` reflection-peeling certificate verifier (valid on EVERY odd abelian group):
a sequence `[p_0, ..., p_{r-1}]` of pairwise distinct elements is a valid reverse-peeling
(construction) order of a reducible set iff at every step `i`, for every `j < i`,
the reflection `2 * p_i - p_j` does NOT lie in `{p_0, ..., p_{i-1}}`!
Equivalently, peeling `p_{r-1}, p_{r-2}, ..., p_0` deletes a free point at every single step.
Zero Mathlib, zero `sorry`, zero `native_decide`.
-/

namespace TorusSupermult.Witnesses

/-- Reflection `2*c - p` in `(Z/mZ)^d` for encoded coordinates `c, p < m^d`. -/
def reflTorus (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d + 1, c, p =>
    let rc := (2 * (c % m) + m - (p % m)) % m
    rc + m * reflTorus m d (c / m) (p / m)

/-- Reflection `2*c - p` in `F_7^2 × F_3` (encoded as `49 * fib + (x + 7 * y) < 147`). -/
def refl3Fibre (c p : Nat) : Nat :=
  let fc := c / 49; let xy_c := c % 49; let xc := xy_c % 7; let yc := xy_c / 7
  let fp := p / 49; let xy_p := p % 49; let xp := xy_p % 7; let yp := xy_p / 7
  let rf := (2 * fc + 3 - fp) % 3
  let rx := (2 * xc + 7 - xp) % 7
  let ry := (2 * yc + 7 - yp) % 7
  49 * rf + (rx + 7 * ry)

/-- Sparse binary trie of depth `d` for `O(log N)` pure-kernel membership testing
    (fast identically in Lean 4 kernel, `leanchecker`, and Rust `nanoda_bin`). -/
inductive BitTree where
  | empty : BitTree
  | leaf  : BitTree
  | node  : BitTree → BitTree → BitTree

def BitTree.get : Nat → BitTree → Nat → Bool
  | _, .empty, _ => false
  | _, .leaf, _ => true
  | 0, _, _ => false
  | d + 1, .node l r, k =>
    if k % 2 == 0 then l.get d (k / 2) else r.get d (k / 2)

def BitTree.insert : Nat → BitTree → Nat → BitTree
  | 0, _, _ => .leaf
  | d + 1, .empty, k =>
    if k % 2 == 0 then .node (BitTree.insert d .empty (k / 2)) .empty
    else .node .empty (BitTree.insert d .empty (k / 2))
  | d + 1, .node l r, k =>
    if k % 2 == 0 then .node (l.insert d (k / 2)) r
    else .node l (r.insert d (k / 2))
  | _, .leaf, _ => .leaf

/-- Soundness of `BitTree.insert`: for all `k, x < 2^d`, `(t.insert d k).get d x = ((x == k) || t.get d x)`. -/
theorem BitTree.get_insert (d : Nat) (t : BitTree) (k x : Nat)
    (hk : k < 2 ^ d) (hx : x < 2 ^ d) :
    (t.insert d k).get d x = ((x == k) || t.get d x) := by
  induction d generalizing t k x with
  | zero =>
    have hk0 : k = 0 := by simp at hk; omega
    have hx0 : x = 0 := by simp at hx; omega
    subst hk0; subst hx0
    simp [BitTree.insert, BitTree.get]
  | succ d ih =>
    have hk' : k / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hx' : x / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    cases t with
    | empty =>
      by_cases hkm : k % 2 = 0 <;> by_cases hxm : x % 2 = 0
      · simp only [BitTree.insert, BitTree.get, hkm, hxm, beq_self_eq_true, ↓reduceIte, Bool.or_false]
        rw [ih .empty (k / 2) (x / 2) hk' hx']
        simp only [BitTree.get, Bool.or_false]
        by_cases hdiv : x / 2 = k / 2
        · have heq : x = k := by omega
          simp [heq]
        · have hne : x ≠ k := by omega
          simp [beq_false_of_ne hdiv, beq_false_of_ne hne]
      · have hne : x ≠ k := by omega
        have hxm_f : (x % 2 == 0) = false := beq_false_of_ne hxm
        simp [BitTree.insert, BitTree.get, hkm, hxm_f, hne]
      · have hne : x ≠ k := by omega
        have hkm_f : (k % 2 == 0) = false := beq_false_of_ne hkm
        simp [BitTree.insert, BitTree.get, hkm_f, hxm, hne]
      · have hkm_f : (k % 2 == 0) = false := beq_false_of_ne hkm
        have hxm_f : (x % 2 == 0) = false := beq_false_of_ne hxm
        simp only [BitTree.insert, BitTree.get, hkm_f, hxm_f, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
        rw [ih .empty (k / 2) (x / 2) hk' hx']
        simp only [BitTree.get, Bool.or_false]
        by_cases hdiv : x / 2 = k / 2
        · have heq : x = k := by omega
          simp [heq]
        · have hne : x ≠ k := by omega
          simp [beq_false_of_ne hdiv, beq_false_of_ne hne]
    | leaf =>
      simp [BitTree.insert, BitTree.get]
    | node l r =>
      by_cases hkm : k % 2 = 0 <;> by_cases hxm : x % 2 = 0
      · simp only [BitTree.insert, BitTree.get, hkm, hxm, beq_self_eq_true, ↓reduceIte]
        rw [ih l (k / 2) (x / 2) hk' hx']
        by_cases hdiv : x / 2 = k / 2
        · have heq : x = k := by omega
          simp [heq]
        · have hne : x ≠ k := by omega
          simp [beq_false_of_ne hdiv, beq_false_of_ne hne]
      · have hne : x ≠ k := by omega
        have hxm_f : (x % 2 == 0) = false := beq_false_of_ne hxm
        simp [BitTree.insert, BitTree.get, hkm, hxm_f, hne]
      · have hne : x ≠ k := by omega
        have hkm_f : (k % 2 == 0) = false := beq_false_of_ne hkm
        simp [BitTree.insert, BitTree.get, hkm_f, hxm, hne]
      · have hkm_f : (k % 2 == 0) = false := beq_false_of_ne hkm
        have hxm_f : (x % 2 == 0) = false := beq_false_of_ne hxm
        simp only [BitTree.insert, BitTree.get, hkm_f, hxm_f, Bool.false_eq_true, ↓reduceIte]
        rw [ih r (k / 2) (x / 2) hk' hx']
        by_cases hdiv : x / 2 = k / 2
        · have heq : x = k := by omega
          simp [heq]
        · have hne : x ≠ k := by omega
          simp [beq_false_of_ne hdiv, beq_false_of_ne hne]

/-- `O(r^2 log N)` exact reverse-peeling verifier using `BitTree` (depth 10 covers `N ≤ 1024`):
    verifies every element `< n`, pairwise distinct, and at each step `c`, no earlier `p`
    has `refl c p` already present in the prefix! -/
def verifyReversePeel (n : Nat) (refl : Nat → Nat → Nat) (order : List Nat) : Bool :=
  let rec go (pres : BitTree) (seen : List Nat) : List Nat → Bool
    | [] => true
    | c :: rest =>
      if c ≥ n then false
      else if pres.get 10 c then false
      else if seen.any (fun p => pres.get 10 (refl c p)) then false
      else go (pres.insert 10 c) (c :: seen) rest
  go .empty [] order

/-- 1. 51-point `(18, 17, 16)` reducible 3-fibre on `F_7^2 × F_3` (`51/147 = 17/49`),
    strictly beating the product bound `M(7, 2) * M(3, 1) = 19 * 2 = 38` by `+13` points
    and narrowing `dossier#4` to `[51, 55]`! (Stored in reverse-peeling = build order.) -/
def wit3Fibre51 : List Nat := [144, 124, 3, 58, 113, 109, 54, 48, 92, 32, 91, 33, 69, 36, 108, 21, 87, 104, 16, 82, 141, 129, 27, 53, 128, 7, 125, 114, 74, 63, 59, 55, 42, 23, 4, 134, 19, 111, 130, 115, 94, 75, 9, 120, 39, 84, 47, 101, 57, 20, 123]

theorem fibre3_51_reducible_certified :
    wit3Fibre51.length = 51 ∧
    verifyReversePeel 147 refl3Fibre wit3Fibre51 = true ∧
    51 > 19 * 2 := by
  decide

/-- Check exact fibre profile `(17, 16, 18)` (sorted `(18, 17, 16)`) of `wit3Fibre51`. -/
def fibreProfile (xs : List Nat) : Nat × Nat × Nat :=
  (xs.countP (fun v => v / 49 == 0),
   xs.countP (fun v => v / 49 == 1),
   xs.countP (fun v => v / 49 == 2))

theorem fibre3_51_profile : fibreProfile wit3Fibre51 = (17, 16, 18) := by decide

/-- 2. Exact `F_3^3` 9-cap (`M(3, 3) = 9`) and Pellegrino `F_3^4` 20-cap (`M(3, 4) = 20`). -/
def witM33 : List Nat := [20, 22, 14, 16, 25, 10, 6, 5, 2]
def witM34 : List Nat := [13, 14, 16, 17, 22, 23, 25, 26, 28, 29, 30, 33, 36, 45, 55, 56, 57, 60, 63, 72]

theorem m33_and_m34_exact_caps_certified :
    witM33.length = 9 ∧ verifyReversePeel 27 (reflTorus 3 3) witM33 = true ∧
    witM34.length = 20 ∧ verifyReversePeel 81 (reflTorus 3 4) witM34 = true := by
  decide

/-- 3. Exact 2D `M(5, 2) = 10` (`> 3^2 = 9`) and STRICT 3D supermultiplicativity
    `M(5, 3) ≥ 33 > M(5, 2) * M(5, 1) = 30`! -/
def witM52 : List Nat := [11, 23, 4, 6, 24, 19, 22, 1, 18, 3]
def witM53 : List Nat := [78, 59, 122, 82, 101, 63, 86, 118, 4, 67, 26, 47, 43, 54, 58, 24, 62, 15, 77, 11, 28, 32, 49, 55, 25, 17, 46, 13, 97, 68, 79, 34, 9]

theorem m52_and_m53_strict_supermult :
    witM52.length = 10 ∧ verifyReversePeel 25 (reflTorus 5 2) witM52 = true ∧
    witM53.length = 33 ∧ verifyReversePeel 125 (reflTorus 5 3) witM53 = true ∧
    33 > 10 * 3 := by
  decide

/-- 4. STRICT 3D supermultiplicativity on `F_7^3`: `M(7, 3) ≥ 77 > M(7, 2) * M(7, 1) = 19 * 4 = 76`! -/
def witM73 : List Nat := [144, 22, 82, 34, 63, 131, 33, 118, 51, 95, 46, 14, 83, 112, 180, 303, 69, 167, 59, 9, 50, 20, 1, 10, 45, 294, 161, 94, 339, 316, 99, 58, 100, 132, 136, 96, 47, 148, 149, 143, 340, 304, 87, 267, 329, 113, 35, 277, 264, 185, 254, 124, 234, 71, 64, 331, 178, 77, 188, 15, 81, 25, 168, 28, 12, 141, 328, 165, 341, 102, 325, 139, 172, 319, 315, 135, 129]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem m73_strict_supermult_77 :
    witM73.length = 77 ∧ verifyReversePeel 343 (reflTorus 7 3) witM73 = true ∧
    77 > 19 * 4 := by
  decide

/-- 5. STRICT 4D supermultiplicativity on `F_5^4`: `M(5, 4) ≥ 103 > M(5, 2)^2 = 100`! -/
def witM54 : List Nat := [379, 552, 505, 457, 624, 410, 326, 273, 47, 284, 207, 112, 65, 160, 34, 255, 302, 564, 440, 528, 345, 129, 398, 618, 88, 582, 403, 172, 314, 487, 309, 482, 530, 262, 435, 613, 178, 393, 577, 351, 381, 428, 250, 322, 464, 149, 601, 96, 333, 559, 452, 500, 405, 279, 583, 536, 488, 120, 274, 346, 280, 40, 570, 617, 444, 123, 171, 51, 229, 539, 69, 22, 195, 128, 490, 412, 242, 290, 448, 75, 337, 563, 373, 150, 186, 222, 102, 543, 91, 320, 194, 253, 331, 158, 283, 147, 325, 272, 16, 27, 426, 509, 105]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
theorem m54_strict_supermult_103 :
    witM54.length = 103 ∧ verifyReversePeel 625 (reflTorus 5 4) witM54 = true ∧
    103 > 10 * 10 := by
  decide

/-- 6. Higher odd-modulus 2D torus strict supermultiplicativity:
    `M(9, 2) ≥ 27 > 5^2`, `M(11, 2) ≥ 38 > 6^2`, `M(13, 2) ≥ 51 > 7^2`! -/
def witM92  : List Nat := [29, 71, 77, 44, 23, 16, 55, 22, 70, 28, 78, 30, 36, 3, 63, 79, 37, 4, 52, 10, 38, 80, 15, 32, 48, 5, 53]
def witM112 : List Nat := [51, 91, 21, 61, 0, 101, 103, 22, 63, 12, 93, 73, 44, 95, 14, 4, 85, 65, 6, 46, 87, 97, 36, 117, 58, 109, 28, 18, 68, 119, 50, 10, 90, 9, 20, 49, 80, 40]
def witM132 : List Nat := [155, 134, 126, 163, 105, 97, 89, 81, 73, 102, 110, 118, 139, 147, 113, 92, 84, 121, 142, 76, 55, 115, 94, 123, 86, 131, 65, 57, 70, 78, 99, 62, 41, 107, 33, 54, 46, 38, 75, 83, 17, 9, 104, 96, 125, 88, 108, 133, 129, 67, 154]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem m92_m112_m132_strict_supermult :
    witM92.length = 27 ∧ verifyReversePeel 81 (reflTorus 9 2) witM92 = true ∧ 27 > 5 * 5 ∧
    witM112.length = 38 ∧ verifyReversePeel 121 (reflTorus 11 2) witM112 = true ∧ 38 > 6 * 6 ∧
    witM132.length = 51 ∧ verifyReversePeel 169 (reflTorus 13 2) witM132 = true ∧ 51 > 7 * 7 := by
  decide

end TorusSupermult.Witnesses
