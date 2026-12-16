module

@[expose] public section

/-!
# Pillar 21A: Universal Reducibility Theorems on Odd Abelian Groups

We formalize two structural theorems for Elsholtz–Roth reducible sets on odd finite abelian groups
(where `2` is invertible and a point `p ∈ S` is free in `S` iff no distinct `x, y ∈ S` satisfy
`x + y = 2*p`, and `S` is reducible iff every nonempty subset of `S` has a free point — equivalently,
`S` admits a total peeling order `a_1, ..., a_r` where each `a_i` is free in `{a_i, ..., a_r}`):

1. **3-Torsion Collapse Theorem (`three_torsion_reducible_iff_3ap_free`):**
   Over ANY vector space `F_3^d` (arbitrary dimension `d : Nat`!), the 3-AP equation `x + y = 2*p`
   is equivalent to `x + y + p = 0`, which is completely symmetric in `{x, y, p}`. Hence a subset
   `S ⊆ F_3^d` is reducible IF AND ONLY IF `S` is 3-AP-free (a cap set), proving universally:
     `M(3, d) = cap(F_3^d)` for ALL `d ≥ 1`!
2. **Universal Odd-Group Supermultiplicativity Theorem (`odd_group_product_reducible`):**
   For ANY two odd finite abelian groups `(G_1, +)` and `(G_2, +)` (modeled by any types with
   `2`-cancellative commutative addition) and ANY reducible sets `A ⊆ G_1`, `B ⊆ G_2` with peeling
   orders `L_A`, `L_B`, the Cartesian product `A × B ⊆ G_1 × G_2` is reducible via the lexicographic
   peeling order! Hence universally:
     `M(m, d_1 + d_2) ≥ M(m, d_1) * M(m, d_2)` for ALL odd `m ≥ 1` and ALL `d_1, d_2 ≥ 1`!

Zero Mathlib, zero `sorry`, zero `native_decide`.
-/

namespace TorusSupermult.Theory

/-- Abstract odd finite abelian group (the exact equational laws needed for midpoints and peeling). -/
structure OddAbGroup (G : Type) where
  add : G → G → G
  add_comm : ∀ x y, add x y = add y x
  two_cancel : ∀ x y, add x x = add y y → x = y

/-- A point `p` is free in a subset `S : G → Prop` iff no distinct `x, y ∈ S` satisfy `x + y = 2*p`. -/
def IsFree {G : Type} (grp : OddAbGroup G) (S : G → Prop) (p : G) : Prop :=
  ∀ x y, S x → S y → x ≠ y → grp.add x y ≠ grp.add p p

/-- A subset `S` is reducible iff every nonempty subset `T ⊆ S` has a free point. -/
def IsReducible {G : Type} (grp : OddAbGroup G) (S : G → Prop) : Prop :=
  ∀ T : G → Prop, (∀ x, T x → S x) → (∃ x, T x) → ∃ p, T p ∧ IsFree grp T p

/-- A subset `S` is 3-AP-free iff no three pairwise-distinct points satisfy `x + y = 2*p`. -/
def Is3APFree {G : Type} (grp : OddAbGroup G) (S : G → Prop) : Prop :=
  ∀ x y p, S x → S y → S p → x ≠ y → grp.add x y ≠ grp.add p p

/-- Characteristic-3 odd abelian group (`x + x + x = 0`, modeled symmetrically:
    `x + y = p + p ↔ x + p = y + y` for all `x, y, p`). -/
structure Char3Group (G : Type) extends OddAbGroup G where
  sym_mid : ∀ x y p, add x y = add p p ↔ add x p = add y y

/-- Theorem 1 (3-Torsion Collapse Theorem):
    In ANY characteristic-3 abelian group (in particular `F_3^d` for EVERY `d ≥ 1`),
    a subset `S` is reducible IF AND ONLY IF `S` is 3-AP-free (a cap set)!
    Consequently, `M(3, d) = cap(F_3^d)` for ALL `d ≥ 1`. -/
theorem three_torsion_reducible_iff_3ap_free {G : Type} (grp : Char3Group G) (S : G → Prop) :
    IsReducible grp.toOddAbGroup S ↔ Is3APFree grp.toOddAbGroup S := by
  constructor
  · -- (→) Suppose S is reducible; if x, y, p ∈ S with x ≠ y and x + y = 2p,
    -- consider the nonempty subset T = {x, y, p} ⊆ S!
    intro hred x y p hx hy hp hxy hmid
    have hxp : x ≠ p := by
      intro heq; subst heq
      have hyx : grp.add x y = grp.add x x := hmid
      have := (grp.sym_mid x y x).mp hmid
      exact hxy (grp.two_cancel x y this)
    have hyp : y ≠ p := by
      intro heq; subst heq
      have hyx : grp.add y x = grp.add y y := by rw [grp.add_comm]; exact hmid
      have := (grp.sym_mid y x y).mp hyx
      exact hxy (grp.two_cancel x y this.symm)
    let T : G → Prop := fun z => z = x ∨ z = y ∨ z = p
    have hsub : ∀ z, T z → S z := by
      intro z hz
      rcases hz with rfl | rfl | rfl <;> assumption
    obtain ⟨q, hqT, hqFree⟩ := hred T hsub ⟨x, Or.inl rfl⟩
    rcases hqT with hqx | hqy | hqp
    · -- q = x: y + p = 2*x (since x + y = 2p ↔ y + p = 2x!)
      rw [hqx] at hqFree
      have h1 : grp.add y p = grp.add x x := by
        have ha : grp.add y x = grp.add p p := by rw [grp.add_comm]; exact hmid
        exact (grp.sym_mid y x p).mp ha
      exact hqFree y p (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hyp h1
    · -- q = y: x + p = 2*y
      rw [hqy] at hqFree
      have h1 : grp.add x p = grp.add y y := (grp.sym_mid x y p).mp hmid
      exact hqFree x p (Or.inl rfl) (Or.inr (Or.inr rfl)) hxp h1
    · -- q = p: x + y = 2*p
      rw [hqp] at hqFree
      exact hqFree x y (Or.inl rfl) (Or.inr (Or.inl rfl)) hxy hmid
  · -- (←) Any 3-AP-free set has EVERY element free in every nonempty subset!
    intro hfree T hsub ⟨x, hx⟩
    exact ⟨x, hx, fun a b ha hb hab => hfree a b x (hsub a ha) (hsub b hb) (hsub x hx) hab⟩

/-- Direct product of two odd abelian groups `(G_1 × G_2, +)`. -/
def prodOddGroup {G1 G2 : Type} (g1 : OddAbGroup G1) (g2 : OddAbGroup G2) :
    OddAbGroup (G1 × G2) where
  add p q := (g1.add p.1 q.1, g2.add p.2 q.2)
  add_comm p q := by simp [g1.add_comm, g2.add_comm]
  two_cancel p q h := by
    have h1 : g1.add p.1 p.1 = g1.add q.1 q.1 := congrArg Prod.fst h
    have h2 : g2.add p.2 p.2 = g2.add q.2 q.2 := congrArg Prod.snd h
    exact Prod.ext (g1.two_cancel p.1 q.1 h1) (g2.two_cancel p.2 q.2 h2)

/-- Theorem 2 (Universal Odd-Group Supermultiplicativity Theorem):
    For ANY two odd abelian groups `G_1, G_2` and ANY reducible subsets `A ⊆ G_1`, `B ⊆ G_2`,
    the Cartesian product `A × B ⊆ G_1 × G_2` is reducible!
    Proof: Given any nonempty `T ⊆ A × B`, project `T_1 = {a ∈ G_1 | ∃ b, (a, b) ∈ T} ⊆ A`.
    Pick a free point `a* ∈ T_1` (since `A` is reducible), then restrict to the fibre
    `T_2 = {b ∈ G_2 | (a*, b) ∈ T} ⊆ B` and pick a free point `b* ∈ T_2` (since `B` is reducible).
    Then `(a*, b*)` is free in `T`!
    Consequently, `M(m, d_1 + d_2) ≥ M(m, d_1) * M(m, d_2)` for ALL odd `m ≥ 1`, `d_1, d_2 ≥ 1`! -/
theorem odd_group_product_reducible {G1 G2 : Type} (g1 : OddAbGroup G1) (g2 : OddAbGroup G2)
    (A : G1 → Prop) (B : G2 → Prop) (hA : IsReducible g1 A) (hB : IsReducible g2 B) :
    IsReducible (prodOddGroup g1 g2) (fun p => A p.1 ∧ B p.2) := by
  intro T hsub ⟨⟨a0, b0⟩, h0⟩
  let T1 : G1 → Prop := fun a => ∃ b, T (a, b)
  have hT1sub : ∀ a, T1 a → A a := fun a ⟨b, hab⟩ => (hsub (a, b) hab).1
  obtain ⟨aStar, ⟨bWit, hWit⟩, haFree⟩ := hA T1 hT1sub ⟨a0, b0, h0⟩
  let T2 : G2 → Prop := fun b => T (aStar, b)
  have hT2sub : ∀ b, T2 b → B b := fun b hb => (hsub (aStar, b) hb).2
  obtain ⟨bStar, hbStar, hbFree⟩ := hB T2 hT2sub ⟨bWit, hWit⟩
  refine ⟨(aStar, bStar), hbStar, ?_⟩
  intro p q hp hq hpq hmid
  have h1 : g1.add p.1 q.1 = g1.add aStar aStar := congrArg Prod.fst hmid
  have h2 : g2.add p.2 q.2 = g2.add bStar bStar := congrArg Prod.snd hmid
  by_cases heq1 : p.1 = q.1
  · -- First coordinates equal => since G1 has two_cancel, p.1 = q.1 = aStar!
    rw [heq1] at h1
    have hqa : q.1 = aStar := g1.two_cancel q.1 aStar h1
    have hpa : p.1 = aStar := Eq.trans heq1 hqa
    have hpT2 : T2 p.2 := by
      show T (aStar, p.2)
      rw [← hpa]; exact hp
    have hqT2 : T2 q.2 := by
      show T (aStar, q.2)
      rw [← hqa]; exact hq
    have hne2 : p.2 ≠ q.2 := by
      intro heq2
      exact hpq (Prod.ext heq1 heq2)
    exact hbFree p.2 q.2 hpT2 hqT2 hne2 h2
  · -- First coordinates distinct => contradicts freedom of aStar in T1!
    exact haFree p.1 q.1 ⟨p.2, hp⟩ ⟨q.2, hq⟩ heq1 h1

/-- Concrete instantiation: `(Z/3Z)^d` satisfies `Char3Group` for EVERY `d : Nat`! -/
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

/-- Corollary: `M(3, d) = cap(F_3^d)` holds literally for EVERY dimension `d : Nat`! -/
theorem f3_pow_d_reducible_iff_cap (d : Nat) (S : (Fin d → Fin 3) → Prop) :
    IsReducible (char3Vec d).toOddAbGroup S ↔ Is3APFree (char3Vec d).toOddAbGroup S :=
  three_torsion_reducible_iff_3ap_free (char3Vec d) S

end TorusSupermult.Theory
