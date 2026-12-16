module
public import TorusSupermult

@[expose] public section


namespace Challenge

open TorusSupermult.Theory
open TorusSupermult.Witnesses

theorem universal_reducible_theory :
    (∀ (d : Nat) (S : (Fin d → Fin 3) → Prop),
      IsReducible (char3Vec d).toOddAbGroup S ↔ Is3APFree (char3Vec d).toOddAbGroup S) ∧
    (∀ {G1 G2 : Type} (g1 : OddAbGroup G1) (g2 : OddAbGroup G2)
      (A : G1 → Prop) (B : G2 → Prop),
      IsReducible g1 A → IsReducible g2 B →
      IsReducible (prodOddGroup g1 g2) (fun p => A p.1 ∧ B p.2)) := by
  exact ⟨f3_pow_d_reducible_iff_cap, fun g1 g2 A B hA hB => odd_group_product_reducible g1 g2 A B hA hB⟩

theorem torus_strict_supermult_witnesses :
    (wit3Fibre51.length = 51 ∧ verifyReversePeel 147 refl3Fibre wit3Fibre51 = true ∧ 51 > 19 * 2) ∧
    (witM34.length = 20 ∧ verifyReversePeel 81 (reflTorus 3 4) witM34 = true) ∧
    (witM53.length = 33 ∧ verifyReversePeel 125 (reflTorus 5 3) witM53 = true ∧ 33 > 10 * 3) ∧
    (witM73.length = 77 ∧ verifyReversePeel 343 (reflTorus 7 3) witM73 = true ∧ 77 > 19 * 4) ∧
    (witM54.length = 103 ∧ verifyReversePeel 625 (reflTorus 5 4) witM54 = true ∧ 103 > 10 * 10) := by
  exact ⟨fibre3_51_reducible_certified,
         ⟨m33_and_m34_exact_caps_certified.2.2.1, m33_and_m34_exact_caps_certified.2.2.2⟩,
         ⟨m52_and_m53_strict_supermult.2.2.1, m52_and_m53_strict_supermult.2.2.2.1, m52_and_m53_strict_supermult.2.2.2.2⟩,
         m73_strict_supermult_77,
         m54_strict_supermult_103⟩

end Challenge
