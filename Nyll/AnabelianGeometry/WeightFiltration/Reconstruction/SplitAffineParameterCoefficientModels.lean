/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitAffineParametersFiniteGaloisField
public import Nyll.GaloisCohomology.FieldTheory.FinitelyGeneratedModel
public import Nyll.GaloisCohomology.FieldTheory.FinitelyGeneratedExtensions
public import Mathlib.RingTheory.RingHom.FiniteType

/-! # Coefficient rings for the split parameter algebras -/

public section

noncomputable section

open IntermediateField
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

private theorem exists_split_coefficientModels_over_splittingField
    {T E L : Type} [CommRing T] [Field E] [Field L] [Field.FG L] [Algebra E L]
    [Algebra T E] [Algebra T L] [IsScalarTower T E L] [Algebra.FiniteType ℤ T]
    {I : Type} (D : I → Type) [∀ i, CommRing (D i)] [∀ i, Algebra T (D i)]
    [∀ i, Algebra.FiniteType T (D i)]
    (hSplit : ∀ i, Algebra.IsFiniteSplit L (L ⊗[T] (D i))) :
    ∃ S : Subalgebra ℤ L, S.FG ∧ IsFractionRing S L ∧
      ∃ ψ : T →+* S,
        (algebraMap S L).comp ψ = (algebraMap E L).comp (algebraMap T E) ∧
        let : Algebra T S := ψ.toAlgebra
        ∀ i,
          Algebra.FiniteType S (S ⊗[T] (D i)) ∧
          Algebra.IsFiniteSplit L (L ⊗[S] (S ⊗[T] (D i))) := by
  let f : T →ₐ[ℤ] L := IsScalarTower.toAlgHom ℤ T L
  have hRange : f.range.FG := f.range.fg_iff_finiteType.mpr
    (Algebra.FiniteType.of_surjective f.rangeRestrict f.rangeRestrict_surjective)
  obtain ⟨S, hS, hSfg, hFrac⟩ :=
    FieldTheory.exists_fg_superalgebra_isFractionRing L f.range hRange
  let ψ := ((Subalgebra.inclusion hS).comp f.rangeRestrict).toRingHom
  have hψ : (algebraMap S L).comp ψ =
      (algebraMap E L).comp (algebraMap T E) := by
    apply RingHom.ext
    exact IsScalarTower.algebraMap_apply T E L
  refine ⟨S, hSfg, hFrac, ψ, hψ, ?_⟩
  intro algebraTS i
  have hScalar (t : T) : algebraMap T L t = algebraMap S L (algebraMap T S t) :=
    (IsScalarTower.algebraMap_apply T E L t).trans (RingHom.congr_fun hψ t).symm
  let : IsScalarTower T S L := IsScalarTower.of_algebraMap_eq hScalar
  let D₀ := D i
  let : CommRing D₀ := inferInstanceAs (CommRing (D i))
  let : Algebra T D₀ := inferInstanceAs (Algebra T (D i))
  let : Algebra.FiniteType T D₀ := inferInstanceAs (Algebra.FiniteType T (D i))
  let B := L ⊗[T] D₀
  let : CommRing B := inferInstanceAs (CommRing (L ⊗[T] D₀))
  let : Algebra L B := inferInstanceAs (Algebra L (L ⊗[T] D₀))
  let : Algebra.IsFiniteSplit L B := hSplit i
  let C := S ⊗[T] D₀
  let : CommRing C := inferInstanceAs (CommRing (S ⊗[T] D₀))
  let : Algebra S C := inferInstanceAs (Algebra S (S ⊗[T] D₀))
  let eB : L ⊗[S] C ≃ₐ[L] B :=
    Algebra.TensorProduct.cancelBaseChange T S L L D₀
  exact ⟨inferInstanceAs (Algebra.FiniteType S C), Algebra.IsFiniteSplit.of_algEquiv eB.symm⟩


/-- The parameter algebras extend to one finite-type coefficient ring of a
finite Galois splitting field while keeping their actual scalar maps. -/
theorem exists_finiteGalois_splitAffineParameter_coefficientModels
    (k Ω : Type) [Field k] [Field.FG k] [Field Ω] [Algebra k Ω]
    [IsSepClosure k Ω] [IsAlgClosed Ω]
    (E : FiniteGaloisIntermediateField k Ω)
    {T : Type} [CommRing T] [Algebra T E] [Algebra.FiniteType ℤ T]
    {I : Type} [Finite I] (D : I → Type) [∀ i, CommRing (D i)] [∀ i, Algebra T (D i)]
    [∀ i, Algebra.FiniteType T (D i)]
    [∀ i, Module.Finite E (E ⊗[T] (D i))] [∀ i, Algebra.Etale E (E ⊗[T] (D i))] :
    ∃ F : FiniteGaloisIntermediateField k Ω,
      ∃ hEF : E ≤ F,
        let F_E := IntermediateField.extendScalars
          ((FiniteGaloisIntermediateField.le_iff E F).mp hEF)
        ∃ S : Subalgebra ℤ F_E, S.FG ∧ IsFractionRing S F_E ∧
          ∃ ψ : T →+* S,
            (algebraMap S F_E).comp ψ = (algebraMap E F_E).comp (algebraMap T E) ∧
            let : Algebra T S := ψ.toAlgebra
            ∀ i,
              Algebra.FiniteType S (S ⊗[T] (D i)) ∧
              Algebra.IsFiniteSplit F_E (F_E ⊗[S] (S ⊗[T] (D i))) := by
  obtain ⟨F, hEF, hSplit⟩ :=
    exists_finiteGalois_above_splitting_affineParameters k Ω E (R := T) D
  let F_E := IntermediateField.extendScalars ((FiniteGaloisIntermediateField.le_iff E F).mp hEF)
  let : Algebra T F_E := ((algebraMap E F_E).comp (algebraMap T E)).toAlgebra
  let : Module.Finite k F_E := F.finiteDimensional
  let : Field.FG F_E := FieldTheory.fg_of_finiteDimensional k F_E inferInstance
  let : IsScalarTower T E F_E := IsScalarTower.of_algebraMap_eq' rfl
  exact ⟨F, hEF, exists_split_coefficientModels_over_splittingField (E := E) D hSplit⟩

end AnabelianGeometry.WeightFiltration
