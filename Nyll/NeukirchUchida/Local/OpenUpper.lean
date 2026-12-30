/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Quotient

/-! # Upper ramification on arbitrary open subgroups -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory RamificationTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration
open GaloisLevel IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsGalois K A] [IsGalois L B]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {D : FiniteGaloisIntermediateField K A} {C : FiniteGaloisIntermediateField L B}

/-- The upper conditions on all finite Galois quotients of an arbitrary
Galois extension. -/
def FiniteUpper (φ : Gal(A/K) ≃ₜ* Gal(B/L)) : Prop :=
  ∀ {D : FiniteGaloisIntermediateField K A} {C : FiniteGaloisIntermediateField L B}
    (m : Matches φ D C), UpperAt m

variable {E : IntermediateField K A} {F : IntermediateField L B}
    [FiniteDimensional K E] [FiniteDimensional L F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The upper filtration is preserved by restriction to corresponding
open subgroups. The intermediate fields need not be normal over the
original bases. -/
theorem FiniteUpper.over [IsGalois E A] [IsGalois F B] (h : FiniteUpper φ)
    (ψ : Gal(A/E) ≃ₜ* Gal(B/F))
    (hψ : ∀ (g : Gal(A/E)) (x : B), ψ g x = φ (g.restrictScalars K) x) :
    FiniteUpper ψ := by
  intro X Y m
  let X₀ := X.toIntermediateField.restrictScalars K
  let Y₀ := Y.toIntermediateField.restrictScalars L
  have : FiniteDimensional K X₀ := FiniteDimensional.trans K E X
  have : FiniteDimensional L Y₀ := FiniteDimensional.trans L F Y
  obtain ⟨D, C, r, hx, hy⟩ := exists_match_above φ X₀ Y₀
  have hE : E ≤ D.toIntermediateField :=
    fun x h ↦ hx (X.toIntermediateField.algebraMap_mem (⟨x, h⟩ : E))
  have hF : F ≤ C.toIntermediateField :=
    fun y h ↦ hy (Y.toIntermediateField.algebraMap_mem (⟨y, h⟩ : F))
  exact ((h r).over ψ hψ hE hF).restrict m hx hy

end Nyll.NeukirchUchida.Local
