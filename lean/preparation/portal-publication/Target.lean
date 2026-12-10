import Mathlib

open scoped BigOperators
open Finset

abbrev LVFunctionField (F : Type*) [Field F] (n : ℕ) :=
  FractionRing (MvPolynomial (Fin n) F)

private noncomputable def lvCoordPoly (F : Type*) [Field F] (n i : ℕ) :
    MvPolynomial (Fin n) F :=
  if h : i < n then MvPolynomial.X ⟨i, h⟩ else 0

-- Coordinate indices start at zero. Integral indices start at one.
noncomputable def lvCoord (F : Type*) [Field F] (n i : ℕ) : LVFunctionField F n :=
  algebraMap _ _ (lvCoordPoly F n i)

noncomputable def lvPartialSum (F : Type*) [Field F] (n i : ℕ) : LVFunctionField F n :=
  ∑ j ∈ range i, lvCoord F n j

def lvHalf (n : ℕ) : ℕ := (n + 1) / 2

noncomputable def lvForward (F : Type*) [Field F] (n k : ℕ) : LVFunctionField F n :=
  if n % 2 = 1 then
    lvPartialSum F n (2 * k - 1) *
      ∏ s ∈ Ico k (lvHalf n), lvCoord F n (2 * s) / lvCoord F n (2 * s - 1)
  else
    lvPartialSum F n (2 * k) *
      ∏ s ∈ Ico k (lvHalf n), lvCoord F n (2 * s + 1) / lvCoord F n (2 * s)

-- Reversing the variables gives a suffix sum and a reindexed prefix product.
noncomputable def lvReverse (F : Type*) [Field F] (n k : ℕ) : LVFunctionField F n :=
  (lvPartialSum F n n - lvPartialSum F n (2 * (lvHalf n - k))) *
    ∏ s ∈ range (lvHalf n - k), lvCoord F n (2 * s) / lvCoord F n (2 * s + 1)

noncomputable def lvIntegralGenerators (F : Type*) [Field F] (n : ℕ) :
    Set (LVFunctionField F n) :=
  {g | (∃ k : ℕ, 1 ≤ k ∧ k ≤ lvHalf n ∧ g = lvForward F n k) ∨
    (∃ k : ℕ, (if n % 2 = 1 then 2 else 1) ≤ k ∧ k < lvHalf n ∧ g = lvReverse F n k)}

/-- The first-integral field of the Hamiltonian in equation (10), with its flow from (11). -/
def wishpool_target_prop : Prop :=
  ∀ (F : Type*) [Field F] [CharZero F] (n : ℕ), 2 ≤ n →
    ∀ D : Derivation F (LVFunctionField F n) (LVFunctionField F n),
      (∀ i : Fin n, D (lvCoord F n i.val) = lvCoord F n i.val *
        (lvPartialSum F n n - lvPartialSum F n (i.val + 1) - lvPartialSum F n i.val)) →
      ∀ g : LVFunctionField F n,
        D g = 0 ↔ g ∈ IntermediateField.adjoin F (lvIntegralGenerators F n)
