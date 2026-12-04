/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MetabelianCuspCoefficientAction

/-! # Coefficient isomorphisms on original cusp valuation rings -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve SchemeTheory NeronModelInfra
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.Abelian ProCGroups.ProC ProCGroups.Completion
open ProCGroups.FiniteGeneration ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.CuspidalInertia AnabelianGeometry.GeometricFundamentalGroup
open scoped Pointwise

namespace AnabelianGeometry.WeightFiltration

variable
    (k κ : Type) [Field k] [Field κ] [IsAlgClosed κ] [Algebra k κ]
    {C X : Scheme} [IsIntegral X]
    (c : C ⟶ Spec (.of k)) [GeometricallyIntegral c]
    (i : X ⟶ C) [IsOpenImmersion i]
    [IsIntegral (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [Algebra κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField]
    (M : CurveModel κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField)
    (Miso : M.C ≅ pullback c (specMap k κ))
    (hMiso : Miso.hom ≫ pullback.snd c (specMap k κ) = M.toBase)
    (j : (pullback (specMap k κ) (i ≫ c) : Scheme) ⟶ M.C) [IsOpenImmersion j]
    (hj : DenseRange j)
    (hfield : algebraMap (pullback (specMap k κ) (i ≫ c) : Scheme).functionField
      (pullback (specMap k κ) (i ≫ c) : Scheme).functionField =
       (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    (hproj : j ≫ Miso.hom ≫ pullback.fst c (specMap k κ) =
      pullback.snd (specMap k κ) (i ≫ c) ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (specMap k κ) (i ≫ c))

local notation "Y" => (pullback (specMap k κ) (i ≫ c) : Scheme)

include hj hfield hproj hbase hMiso in
/-- On the original local valuation rings the field automorphism given
by the coefficient action is the isomorphism at the translated cusp. -/
theorem marked_cusp_coefficient_valuationRingEquiv (σ : Gal(κ/k)) :
    let B := FiniteField.GeometricBoundaryPoint k κ c i
    let : MulAction Gal(κ/k) B := FiniteField.geometricBoundaryAction k κ c i
    let hrange := marked_model_range_eq_coefficient_preimage (specMap k κ) c i Miso j
      ((congrArg (j ≫ ·) hMiso).trans hbase) hproj
    let J := FiniteField.geometricBoundaryPointEquiv_openBoundaryPlaces c M Miso hMiso i j hrange
    let θ := coefficientBaseChangeIso k κ (i ≫ c) σ
    ∀ x : B,
      let F := (Y).functionField
      let v := (J x).val
      let w := (J (σ • x)).val
      ∃ e : v.toValuationSubring ≃+* w.toValuationSubring,
        ∀ z : v.toValuationSubring,
          θ.hom.functionFieldRingEquivOfIsOpenImmersion (algebraMap v.toValuationSubring F z) =
            algebraMap w.toValuationSubring F (e z) := by
  intro B act hrange J θ x F v w
  obtain ⟨g, _, hg, hv⟩ :=
    marked_cusp_coefficient_action k κ c i M Miso hMiso j hj hfield hproj hbase σ
  have hw : w = g • v := hv x
  obtain ⟨r, hr⟩ := exists_valuationRingEquiv_of_semilinear (κ := κ) (F := F) g v w hw
  refine ⟨r, ?_⟩
  intro z
  exact (hg (algebraMap v.toValuationSubring F z)).trans (hr z)

end AnabelianGeometry.WeightFiltration
