/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.Algebra.FiniteEtaleFamilySplittingField
public import Mathlib.FieldTheory.Galois.GaloisClosure

/-! # Common finite Galois splitting of affine parameters -/

public section

noncomputable section

open IntermediateField
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- A finite family of affine parameter algebras with finite étale generic
fibres splits in a single Galois enlargement of the original number field. -/
theorem exists_finiteGalois_above_splitting_affineParameters
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω] [IsAlgClosed Ω]
    (E : FiniteGaloisIntermediateField k Ω)
    {R : Type} [CommRing R] [Algebra R E]
    {I : Type} [Finite I] (D : I → Type) [∀ i, CommRing (D i)] [∀ i, Algebra R (D i)]
    [∀ i, Module.Finite E (E ⊗[R] (D i))] [∀ i, Algebra.Etale E (E ⊗[R] (D i))] :
    ∃ F : FiniteGaloisIntermediateField k Ω,
      ∃ hEF : E ≤ F,
        let F_E := IntermediateField.extendScalars
          ((FiniteGaloisIntermediateField.le_iff E F).mp hEF)
        let : Algebra R F_E := ((algebraMap E F_E).comp (algebraMap R E)).toAlgebra
        ∀ i, Algebra.IsFiniteSplit F_E (F_E ⊗[R] (D i)) := by
  let E₀ := E.toIntermediateField
  let : IsSepClosure E₀ Ω :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E₀ Ω⟩
  let A (i : I) := E₀ ⊗[R] (D i)
  obtain ⟨S, hS⟩ := Algebra.IsFiniteSplit.exists_finiteGalois_splittingField_of_family E₀ Ω A
  let S₀ := S.toIntermediateField.restrictScalars k
  let : Module.Finite E₀ S₀ := inferInstanceAs (Module.Finite E₀ S.toIntermediateField)
  let : Module.Finite k S₀ := Module.Finite.trans E₀ S₀
  let F : FiniteGaloisIntermediateField k Ω :=
    { normalClosure k S₀ Ω with
      finiteDimensional := normalClosure.is_finiteDimensional k S₀ Ω
      isGalois := IsGalois.normalClosure k S₀ Ω }
  have hE₀S : E₀ ≤ S₀ := by
    intro z hz
    exact S.toIntermediateField.algebraMap_mem ⟨z, hz⟩
  have hSF : S₀ ≤ F.toIntermediateField := IntermediateField.le_normalClosure S₀
  have hEF : E ≤ F :=
    (FiniteGaloisIntermediateField.le_iff E F).mpr (hE₀S.trans hSF)
  refine ⟨F, hEF, ?_⟩
  intro F_E hR i
  have hSle : S.toIntermediateField ≤ F_E := hSF
  let : IsScalarTower R E₀ F_E := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra.IsFiniteSplit F_E (F_E ⊗[E₀] A i) := hS F_E hSle i
  exact Algebra.IsFiniteSplit.of_algEquiv
    (Algebra.TensorProduct.cancelBaseChange R E₀ F_E F_E (D i))

end AnabelianGeometry.WeightFiltration
