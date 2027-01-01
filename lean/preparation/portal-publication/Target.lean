import Mathlib

noncomputable def treeFamilyDegree {p : ℕ} (T : SimpleGraph (Fin p)) (x : Fin p) : ℕ :=
  Nat.card {y : Fin p // T.Adj x y}

abbrev treeFamilyCopy {p : ℕ} (T : SimpleGraph (Fin p)) :=
  Σ x : Fin p, Fin (3 - treeFamilyDegree T x)

abbrev treeFamilyVertex {p : ℕ} (T : SimpleGraph (Fin p)) :=
  Fin p ⊕ (treeFamilyCopy T × Fin 5)

-- The vertices a, b, c, d and s of J have indices 0 through 4 respectively.
def treeFamilyGadgetAdj (i j : Fin 5) : Prop :=
  (i.val < 4 ∧ j.val < 4 ∧ i ≠ j ∧ ¬ (i = 2 ∧ j = 3) ∧ ¬ (i = 3 ∧ j = 2)) ∨
    (i = 4 ∧ (j = 2 ∨ j = 3)) ∨ (j = 4 ∧ (i = 2 ∨ i = 3))

def treeFamilyAdj {p : ℕ} (T : SimpleGraph (Fin p)) :
    treeFamilyVertex T → treeFamilyVertex T → Prop
  | .inl x, .inl y => T.Adj x y
  | .inl x, .inr (copy, j) => x = copy.1 ∧ j = 4
  | .inr (copy, i), .inl y => y = copy.1 ∧ i = 4
  | .inr (copy, i), .inr (other, j) => copy = other ∧ treeFamilyGadgetAdj i j

def treeFamilyHasHostDegree {p : ℕ} (T : SimpleGraph (Fin p)) (degree : ℕ) : Prop :=
  ∃ (Γ : Type) (groupLaw : AddCommGroup Γ) (_ : Finite Γ),
    letI : AddCommGroup Γ := groupLaw
    ∃ (S : Set Γ) (label : treeFamilyVertex T ↪ Γ),
      0 ∉ S ∧ (∀ s : Γ, -s ∈ S ↔ s ∈ S) ∧ Nat.card ↥S = degree ∧
        ∀ u v, u ≠ v → (treeFamilyAdj T u v ↔ label u - label v ∈ S)

def treeFamilyIsMinimumHostDegree {p : ℕ} (T : SimpleGraph (Fin p)) (degree : ℕ) : Prop :=
  treeFamilyHasHostDegree T degree ∧
    ∀ other : ℕ, treeFamilyHasHostDegree T other → degree ≤ other

-- Adapted from Lean4Human 6B7A (Apache-2.0), revision a99d583a798a789e4ba49d2818c131917f737746.
-- This version computes the answer from the graph before testing host minimality.
def wishpool_target_prop : Prop :=
  ∀ (p : ℕ) (T : SimpleGraph (Fin p)),
    1 ≤ p → T.Connected → T.IsAcyclic → (∀ x, treeFamilyDegree T x ≤ 3) →
    let V := treeFamilyVertex T
    let edge : V → V → Prop := treeFamilyAdj T
    let D : V → V → (V → ℤ) := fun u v w =>
      (if w = u then (1 : ℤ) else 0) - (if w = v then (1 : ℤ) else 0)
    let counts : Set ℕ := { n | ∃ c : V → V → V × V,
      let L := AddSubgroup.closure { z : V → ℤ | ∃ a b x y : V,
        edge a b ∧ edge x y ∧ c a b = c x y ∧ z = D a b - D x y }
      (∀ a b : V, a ≠ b → D a b ∉ L) ∧
      (∀ a b x y : V, a ≠ b → ¬ edge a b → edge x y → D a b - D x y ∉ L) ∧
      (∀ a b x y : V, edge a b → edge x y → c a b ≠ c x y → D a b - D x y ∉ L) ∧
      n = Nat.card { color : V × V // ∃ a b : V, edge a b ∧ c a b = color } }
    counts.Nonempty ∧ treeFamilyIsMinimumHostDegree T (sInf counts)
