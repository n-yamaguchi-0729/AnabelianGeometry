/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.Algebra.Brauer.EmbeddedInflation
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.InfinitePlaceModel
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.LocalBlocks
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.NormApproximation.FinitePlaces
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Brauer.Localization
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Brauer.LocalTensorShapiro

/-! # From actual tensor-unit cohomology to place Brauer classes -/

@[expose] public section

open CategoryTheory AlgebraicNumberTheory.Valuations ContinuousCohomology
open IsDedekindDomain LocalClassFieldTheory NumberField
open scoped NumberField TensorProduct

noncomputable section
namespace ClassFieldTheory.Brauer

attribute [local instance] scalarTensorUnitsAction

section CompletedBase

variable {K L F : Type} [Field K] [Field L] [Field F] [Algebra K L] [Algebra K F]
  [FiniteDimensional K L] [IsGalois K L]
  (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial) (w : AbsoluteValueExtension vK L)

/-- Local tensor H² maps into the usual Brauer group of the completed base
by base transport, Shapiro, and actual local inflation. -/
def tensorH2ToCompletedBrauer (e : vK.Completion ≃ₐ[K] F) :
    groupCohomology (Rep.ofMulDistribMulAction Gal(L/K) (F ⊗[K] L)ˣ) 2 →+ Br F := by
  let M := LocalizedCompletion vK w
  let : Algebra vK.Completion M := localizedCompletionBaseAlgebra vK w
  let : FiniteDimensional vK.Completion M := localizedCompletionFiniteDimensional vK hvK w
  let : IsGalois vK.Completion M := localizedCompletionIsGalois vK w
  let t := (groupCohomology.functor ℤ (Gal(L/K)) 2).mapIso
    (tensorUnitsRepBaseAlgEquiv (L := L) e.symm)
  exact (embeddedRelativeToAbsolute (M := M) e).comp
    ((localTensorRelativeH2Equiv vK hvK w).toAddMonoidHom.comp t.hom.hom.toAddMonoidHom)

/-- The tensor cohomology map to the absolute local Brauer group is injective. -/
theorem tensorH2ToCompletedBrauer_injective (e : vK.Completion ≃ₐ[K] F) :
    Function.Injective (tensorH2ToCompletedBrauer vK hvK w e) := by
  let M := LocalizedCompletion vK w
  let : Algebra vK.Completion M := localizedCompletionBaseAlgebra vK w
  let : FiniteDimensional vK.Completion M := localizedCompletionFiniteDimensional vK hvK w
  let : IsGalois vK.Completion M := localizedCompletionIsGalois vK w
  let t := (groupCohomology.functor ℤ (Gal(L/K)) 2).mapIso
    (tensorUnitsRepBaseAlgEquiv (L := L) e.symm)
  exact (embeddedRelativeToAbsolute_injective (M := M) e).comp
    ((localTensorRelativeH2Equiv vK hvK w).injective.comp t.toLinearEquiv.injective)

/-- The class obtained by applying the tensor diagonal to a field-unit class. -/
abbrev tensorDiagonalH2Class (F : Type) [Field F] [Algebra K F]
    (x : continuousCohomology 2 (galoisUnitsRep K L)) :=
  groupCohomology.map (MonoidHom.id (Gal(L/K)))
    (tensorDiagonalRepHom (K := K) (L := L) F) 2
      (discreteOriginalH2Equiv (galoisUnitsRep K L) x)

private theorem tensorDiagonalRestriction
    (x : continuousCohomology 2 (galoisUnitsRep K L)) :
    let : Algebra vK.Completion (LocalizedCompletion vK w) := localizedCompletionBaseAlgebra vK w
    localTensorRelativeH2Equiv vK hvK w
      (groupCohomology.map (MonoidHom.id (Gal(L/K))) (localTensorDiagonalRepHom (L := L) vK) 2
        (discreteOriginalH2Equiv (galoisUnitsRep K L) x)) =
      localizedFieldRelativeRestriction vK w x := by
  intro alg
  obtain ⟨z, rfl⟩ := π_surjective (galoisUnitsRep K L) 2 x
  let d (a : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) :=
    groupCohomology.map (MonoidHom.id (Gal(L/K))) (localTensorDiagonalRepHom vK) 2 a
  have hz : discreteOriginalH2Equiv (galoisUnitsRep K L) (π (galoisUnitsRep K L) 2 z) =
      groupCohomology.H2π (Rep.ofAlgebraAutOnUnits K L)
        (dehomogenizeTwoOriginal (galoisUnitsRep K L) z) :=
    discreteOriginalH2Equiv_π _ z
  exact (congrArg (localTensorRelativeH2Equiv vK hvK w) (congrArg d hz)).trans
    (localTensorRelativeH2Equiv_diagonal vK hvK w z)

-- Use one algebra structure for both restriction and inflation.
private def restrictAndInflate {A M : Type} [Field A] [Field M] [Algebra K A]
    [Algebra K M] [Algebra A M] [IsScalarTower K A M] [IsGalois A M]
    (e : A ≃ₐ[K] F) (j : L →ₐ[K] M) (x : continuousCohomology 2 (galoisUnitsRep K L)) : Br F :=
  embeddedRelativeToAbsolute e (embeddedUnitsRestriction (A := A) j x)

private theorem completedTensorDiagonal (e : vK.Completion ≃ₐ[K] F)
    (x : continuousCohomology 2 (galoisUnitsRep K L)) :
    let M := LocalizedCompletion vK w
    let : Algebra vK.Completion M := localizedCompletionBaseAlgebra vK w
    let : FiniteDimensional vK.Completion M := localizedCompletionFiniteDimensional vK hvK w
    let : IsGalois vK.Completion M := localizedCompletionIsGalois vK w
    let : Algebra K M := localizedCompletionGlobalAlgebra vK w
    let : IsScalarTower K vK.Completion M := localizedCompletionIsScalarTower vK w
    tensorH2ToCompletedBrauer vK hvK w e
      (tensorDiagonalH2Class (K := K) (L := L) F x) =
      restrictAndInflate e (localizedCompletionToAlgHom vK w) x := by
  intro M alg fin gal algK tower
  let a : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2 :=
    discreteOriginalH2Equiv (galoisUnitsRep K L) x
  have h := tensorUnitsH2BaseAlgEquiv_diagonal (L := L) e.symm a
  exact congrArg (embeddedRelativeToAbsolute (M := M) e)
    ((congrArg (localTensorRelativeH2Equiv vK hvK w) h).trans
      (tensorDiagonalRestriction vK hvK w x))

end CompletedBase

section NumberFieldExtension

variable {K : Type} [Field K] [NumberField K]
  (L : Type) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- Degree-two cohomology of units in the actual adic tensor product. -/
abbrev finiteTensorH2OfExtension (v : HeightOneSpectrum (𝓞 K)) :=
  groupCohomology (Rep.ofMulDistribMulAction Gal(L/K) (v.adicCompletion K ⊗[K] L)ˣ) 2

/-- The actual finite tensor map for an arbitrary finite Galois top field. -/
def finiteTensorH2ToBrauerOfExtension (v : HeightOneSpectrum (𝓞 K)) :
    finiteTensorH2OfExtension L v →+ Br (v.adicCompletion K) :=
  tensorH2ToCompletedBrauer (HeightOneSpectrum.adicAbv K v) (RayClass.adicAbv_isNontrivial v)
    (chosenFinitePlaceExtension (L := L) v) (finitePlaceCompletionAlgEquiv v)

omit [NumberField L] in
theorem finiteTensorH2ToBrauerOfExtension_injective (v : HeightOneSpectrum (𝓞 K)) :
    Function.Injective (finiteTensorH2ToBrauerOfExtension L v) :=
  tensorH2ToCompletedBrauer_injective _ _ _ _

/-- The actual infinite tensor map for an arbitrary finite Galois top field. -/
def infiniteTensorH2ToBrauerOfExtension (v : InfinitePlace K) :
    groupCohomology (Rep.ofMulDistribMulAction Gal(L/K) (v.Completion ⊗[K] L)ˣ) 2 →+
      Br v.Completion :=
  tensorH2ToCompletedBrauer v.val v.isNontrivial
    (infinitePlaceAbsoluteValueExtension v (chosenInfinitePlaceAbove (L := L) v)
      (chosenInfinitePlaceAbove_comap (L := L) v))
    (infinitePlaceCompletionAlgEquiv v).symm

omit [NumberField K] [NumberField L] in
theorem infiniteTensorH2ToBrauerOfExtension_injective (v : InfinitePlace K) :
    Function.Injective (infiniteTensorH2ToBrauerOfExtension L v) :=
  tensorH2ToCompletedBrauer_injective _ _ _ _

end NumberFieldExtension

variable {K : Type} [Field K]
  (E : FiniteGaloisIntermediateField K (SeparableClosure K))
  {F : Type} [Field F] [Algebra K F]

private theorem completedRestriction {A M : Type} [Field A] [Field M]
    [Algebra K A] [Algebra K M] [Algebra A M] [IsScalarTower K A M] [IsGalois A M]
    (e : A ≃ₐ[K] F) (j : E →ₐ[K] M) (x : relativeBr E) :
    restrictAndInflate e j x =
      restrict (algebraMap K F) (finiteInflation E x) :=
  (restrict_finiteInflation_eq_embeddedRelativeRestriction E e j x).symm

/-- The tensor diagonal, followed by local inflation, is the canonical
restriction of the original inflated global Brauer class. -/
theorem tensorH2ToCompletedBrauer_diagonal
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial) (w : AbsoluteValueExtension vK E)
    (e : vK.Completion ≃ₐ[K] F) (x : relativeBr E) :
    tensorH2ToCompletedBrauer vK hvK w e
      (tensorDiagonalH2Class (K := K) (L := E) F x) =
      restrict (algebraMap K F) (finiteInflation E x) := by
  have hd := completedTensorDiagonal vK hvK w e x
  have hr := @completedRestriction K _ E F _ _ vK.Completion (LocalizedCompletion vK w) _ _ _
      (localizedCompletionGlobalAlgebra vK w) (localizedCompletionBaseAlgebra vK w)
      (localizedCompletionIsScalarTower vK w) (localizedCompletionIsGalois vK w)
      e (localizedCompletionToAlgHom vK w) x
  exact hd.trans hr

end ClassFieldTheory.Brauer
