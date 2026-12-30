/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.MatchedUnits
public import Nyll.NeukirchUchida.Local.EquivariantLimit
public import Nyll.NeukirchUchida.Local.FiniteLimit

/-! # Additive isometries of matched finite extensions -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory WithZero

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {E F : Type*} [Field E] [Field F] [Algebra K E] [Algebra L F]
    [FiniteDimensional K E] [FiniteDimensional L F]

/-- The normalized value in a finite extension, using the unique extension
of the local topology. -/
abbrev levelValue (K E : Type*) [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    Valuation E ℤᵐ⁰ := by
  let := finiteExtensionSpectralNormedField K E
  let := finiteExtensionSpectralValuativeRel K E
  have := finiteExtensionSpectralIsNonarchimedeanLocalField K E
  exact localIntegerValuation E

open GaloisLevel

variable {A B : Type*} [Field A] [Field B] [Algebra K A] [Algebra L B]
    [IsSepClosure K A] [IsSepClosure L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {D : FiniteGaloisIntermediateField K A} {C : FiniteGaloisIntermediateField L B}

/-- Recovery of addition and normalized values on any matched pair.
No compatibility between the choices for different pairs is required. -/
theorem FiniteUpper.matched_additive (h : FiniteUpper φ) (m : Matches φ D C) :
    ∃ e : D ≃+ C, e 1 = 1 ∧ (∀ x, levelValue L C (e x) = levelValue K D x) ∧
      ∀ (g : Gal(D/K)) (x : D), e (g x) = m.equiv g (e x) := by
  let := finiteExtensionSpectralNormedField K D
  let := finiteExtensionSpectralValuativeRel K D
  have := finiteExtensionSpectralIsNonarchimedeanLocalField K D
  let := finiteExtensionSpectralNormedField L C
  let := finiteExtensionSpectralValuativeRel L C
  have := finiteExtensionSpectralIsNonarchimedeanLocalField L C
  obtain ⟨θ, hθ, ha⟩ := h.matched_units m
  let := localFieldNontriviallyNormedField K
  have := localFieldIsUltrametricDist K
  let := spectralNorm.normedAlgebra K D
  exact additive_of_units θ hθ m.equiv (continuous_algebraMap K D) ha

end Nyll.NeukirchUchida.Local
