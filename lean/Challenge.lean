module
public import TorusSupermult

@[expose] public section


namespace Challenge

open TorusSupermult.Theory
open TorusSupermult.Witnesses

/-- 1. Universal 3-Torsion Collapse (`M(3, d) = cap(F_3^d)` for ALL `d : Nat`) and
    Universal Odd-Group Supermultiplicativity (`A × B` reducible for ALL odd abelian `G_1, G_2`)! -/
theorem universal_reducible_theory :
    (∀ (d : Nat) (S : (Fin d → Fin 3) → Prop),
      IsReducible (char3Vec d).toOddAbGroup S ↔ Is3APFree (char3Vec d).toOddAbGroup S) ∧
    (∀ {G1 G2 : Type} (g1 : OddAbGroup G1) (g2 : OddAbGroup G2)
      (A : G1 → Prop) (B : G2 → Prop),
      IsReducible g1 A → IsReducible g2 B →
      IsReducible (prodOddGroup g1 g2) (fun p => A p.1 ∧ B p.2)) := by
  sorry

/-- 2. Certified Torus Strict-Supermultiplicativity Witnesses:
    51-pt `(18, 17, 16)` 3-fibre on `F_7^2 × F_3` (`> 38`), `M(3,4) = 20`, `M(5,3) ≥ 33 > 30`,
    `M(7,3) ≥ 77 > 76`, `M(5,4) ≥ 103 > 100`, `M(9,2) ≥ 27`, `M(11,2) ≥ 38`, `M(13,2) ≥ 51`! -/
theorem torus_strict_supermult_witnesses :
    (wit3Fibre51.length = 51 ∧ verifyReversePeel 147 refl3Fibre wit3Fibre51 = true ∧ 51 > 19 * 2) ∧
    (witM34.length = 20 ∧ verifyReversePeel 81 (reflTorus 3 4) witM34 = true) ∧
    (witM53.length = 33 ∧ verifyReversePeel 125 (reflTorus 5 3) witM53 = true ∧ 33 > 10 * 3) ∧
    (witM73.length = 77 ∧ verifyReversePeel 343 (reflTorus 7 3) witM73 = true ∧ 77 > 19 * 4) ∧
    (witM54.length = 103 ∧ verifyReversePeel 625 (reflTorus 5 4) witM54 = true ∧ 103 > 10 * 10) := by
  sorry

end Challenge
