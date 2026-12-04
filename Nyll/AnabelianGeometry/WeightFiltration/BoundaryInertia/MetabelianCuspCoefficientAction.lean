/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MetabelianCuspLiftRecognition
public import Nyll.AnabelianGeometry.WeightFiltration.AlignedBoundaryGeometricGaloisAction
public import Nyll.AnabelianGeometry.FiniteField.TameMixedInertiaLiteralBoundary

/-! # The coefficient action on the original marked boundary -/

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

/-- The literal field restriction of a semilinear action at the
translated place. -/
theorem exists_valuationRingEquiv_of_semilinear
    {κ F : Type} [Field κ] [Field F] [Algebra κ F]
    (g : SemilinearAut κ F) (v w : Place κ F) (h : w = g • v) :
    ∃ f : v.toValuationSubring ≃+* w.toValuationSubring,
      ∀ x : v.toValuationSubring,
        SemilinearAut.toRingAut g (algebraMap v.toValuationSubring F x) =
          algebraMap w.toValuationSubring F (f x) := by
  subst w
  exact ⟨SemilinearAut.smulValuationSubringEquiv g v.toValuationSubring, fun _ => rfl⟩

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
/-- The literal coefficient automorphism on the open scheme gives the
semilinear action on its original boundary places. -/
theorem marked_cusp_coefficient_action (σ : Gal(κ/k)) :
    let B := FiniteField.GeometricBoundaryPoint k κ c i
    let : MulAction Gal(κ/k) B := FiniteField.geometricBoundaryAction k κ c i
    let hrange := marked_model_range_eq_coefficient_preimage (specMap k κ) c i Miso j
      ((congrArg (j ≫ ·) hMiso).trans hbase) hproj
    let J := FiniteField.geometricBoundaryPointEquiv_openBoundaryPlaces c M Miso hMiso i j hrange
    let θ := coefficientBaseChangeIso k κ (i ≫ c) σ
    ∃ g : SemilinearAut κ (Y).functionField,
      SemilinearAut.baseAut g = σ.toRingEquiv ∧
      (∀ x, θ.hom.functionFieldRingEquivOfIsOpenImmersion x = SemilinearAut.toRingAut g x) ∧
      ∀ x : B, (J (σ • x)).val = g • (J x).val := by
  intro B act hrange J θ
  obtain ⟨θc, g, hprojθ, hbaseθ, hgbase, hgfun, hgpoint⟩ :=
    M.exists_baseChange_semilinear_action c Miso hMiso σ
  have hsquare : θ.hom ≫ j = j ≫ θc.hom := by
    apply (cancel_mono Miso.hom).1
    apply pullback.hom_ext
    · simp only [Category.assoc]
      rw [hproj, ← Category.assoc θ.hom (pullback.snd (specMap k κ) (i ≫ c)) i,
        coefficientBaseChangeIso_hom_snd, hprojθ, hproj]
    · simp only [Category.assoc, hMiso]
      rw [hbase, coefficientBaseChangeIso_hom_fst, hbaseθ,
        ← Category.assoc j M.toBase (Spec.map (CommRingCat.ofHom σ.toRingHom)), hbase]
  have hφM := M.functionFieldRingEquiv_semilinear θc g hgfun
  obtain ⟨_, hφ⟩ := M.openBoundary_semilinear_compatibility j hj θ θc
    σ.toRingEquiv g hbaseθ hsquare hgpoint hφM
  have hcoeff (x : (Y).functionField) : j.functionFieldMap hj (M.ffEquiv x) = x := by
    calc
      j.functionFieldMap hj (M.ffEquiv x) = algebraMap (Y).functionField (Y).functionField x :=
        (DFunLike.congr_fun hfield x).symm
      _ = x := Algebra.algebraMap_self_apply x
  refine ⟨g, hgbase, ?_, ?_⟩
  · intro x
    have he := hφ x
    rw [hcoeff, hcoeff] at he
    exact he
  · exact FiniteField.geometricBoundaryPointEquiv_place_smul
      c M Miso hMiso i j hrange σ θc g hprojθ hbaseθ hgpoint

end AnabelianGeometry.WeightFiltration
