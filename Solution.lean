/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
ORCID: 0009-0006-8168-9648

PALOMAR SOLUTION FILE (`Solution.lean`) — TorusSupermult.
Discharges all 3 universal targets from `Challenge.lean` with byte-exact signatures,
zero `sorry`, zero `admit`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/
module

public import TorusSupermult

@[expose] public section

namespace TorusSupermult.Palomar

structure OddAbGroup (G : Type) where
  add : G → G → G
  add_comm : ∀ x y, add x y = add y x
  two_cancel : ∀ x y, add x x = add y y → x = y

def IsFree {G : Type} (grp : OddAbGroup G) (S : G → Prop) (p : G) : Prop :=
  ∀ x y, S x → S y → x ≠ y → grp.add x y ≠ grp.add p p

def IsReducible {G : Type} (grp : OddAbGroup G) (S : G → Prop) : Prop :=
  ∀ T : G → Prop, (∀ x, T x → S x) → (∃ x, T x) → ∃ p, T p ∧ IsFree grp T p

def Is3APFree {G : Type} (grp : OddAbGroup G) (S : G → Prop) : Prop :=
  ∀ x y p, S x → S y → S p → x ≠ y → grp.add x y ≠ grp.add p p

structure Char3Group (G : Type) extends OddAbGroup G where
  sym_mid : ∀ x y p, add x y = add p p ↔ add x p = add y y

def prodOddGroup {G1 G2 : Type} (g1 : OddAbGroup G1) (g2 : OddAbGroup G2) :
    OddAbGroup (G1 × G2) where
  add p q := (g1.add p.1 q.1, g2.add p.2 q.2)
  add_comm p q := by simp [g1.add_comm, g2.add_comm]
  two_cancel p q h := by
    have h1 : g1.add p.1 p.1 = g1.add q.1 q.1 := congrArg Prod.fst h
    have h2 : g2.add p.2 p.2 = g2.add q.2 q.2 := congrArg Prod.snd h
    exact Prod.ext (g1.two_cancel p.1 q.1 h1) (g2.two_cancel p.2 q.2 h2)

def vecAddMod3 (d : Nat) (x y : Fin d → Fin 3) : Fin d → Fin 3 :=
  fun i => ⟨((x i).val + (y i).val) % 3, Nat.mod_lt _ (by decide)⟩

def char3Vec (d : Nat) : Char3Group (Fin d → Fin 3) where
  add := vecAddMod3 d
  add_comm x y := by
    funext i; unfold vecAddMod3; apply Fin.ext; simp [Nat.add_comm]
  two_cancel x y h := by
    funext i
    have hi := congrFun h i
    have hv := congrArg Fin.val hi
    simp only [vecAddMod3] at hv
    apply Fin.ext
    have hx := (x i).isLt; have hy := (y i).isLt
    omega
  sym_mid x y p := by
    constructor <;> intro h <;> funext i <;>
    · have hi := congrFun h i
      have hv := congrArg Fin.val hi
      apply Fin.ext
      simp only [vecAddMod3] at hv ⊢
      have hx := (x i).isLt; have hy := (y i).isLt; have hp := (p i).isLt
      omega

private def toCoreOdd {G : Type} (g : OddAbGroup G) : TorusSupermult.Theory.OddAbGroup G where
  add := g.add
  add_comm := g.add_comm
  two_cancel := g.two_cancel

private def toCoreChar3 {G : Type} (g : Char3Group G) : TorusSupermult.Theory.Char3Group G where
  add := g.add
  add_comm := g.add_comm
  two_cancel := g.two_cancel
  sym_mid := g.sym_mid

theorem target_three_torsion_collapse {G : Type} (grp : Char3Group G) (S : G → Prop) :
    IsReducible grp.toOddAbGroup S ↔ Is3APFree grp.toOddAbGroup S :=
  TorusSupermult.Theory.three_torsion_reducible_iff_3ap_free (toCoreChar3 grp) S

theorem target_f3_pow_d_reducible_iff_cap (d : Nat) (S : (Fin d → Fin 3) → Prop) :
    IsReducible (char3Vec d).toOddAbGroup S ↔ Is3APFree (char3Vec d).toOddAbGroup S :=
  target_three_torsion_collapse (char3Vec d) S

theorem target_odd_group_product_reducible {G1 G2 : Type}
    (g1 : OddAbGroup G1) (g2 : OddAbGroup G2)
    (A : G1 → Prop) (B : G2 → Prop) (hA : IsReducible g1 A) (hB : IsReducible g2 B) :
    IsReducible (prodOddGroup g1 g2) (fun p => A p.1 ∧ B p.2) :=
  TorusSupermult.Theory.odd_group_product_reducible (toCoreOdd g1) (toCoreOdd g2) A B hA hB

end TorusSupermult.Palomar
