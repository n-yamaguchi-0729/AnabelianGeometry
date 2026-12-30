/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ConstantModelFrobenius
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricOpenProjection
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.SplitBoundaryCoefficient

/-!
# A common Frobenius action on places and on Picard classes

An intermediate field of definition of a point suffices. If that field
also splits the marks, its Frobenius fixes the full geometric support.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve AlgebraicGeometry.GeneralizedJacobian
open CategoryTheory CategoryTheory.Limits AlgebraicCurve AnabelianGeometry.FiniteField
open NeronModelInfra

namespace EtaleFundamentalGroups.Tame

attribute [local instance] Inertia.smoothOpenCurve
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k : Type} [Field k] (L : Type) [Field L] [Algebra k L] [IsAlgClosed L]
  {C X : Scheme} [IsIntegral C] [IsIntegral X] (c : C ⟶ Spec (.of k))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (j : X ⟶ C) [IsOpenImmersion j] {d : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of k))))
  (hD : let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    (boundaryCurveModel c j).functionFieldModulus D = Inertia.openSourceBoundaryModulus c j)

local notation "cL" => baseChange k c L
local notation "DL" => D.changeBaseOfIdentity (specMap k L)
local notation "F" => Scheme.functionField (pullback c (specMap k L))
local notation "M" => literalCurveModel cL
local notation "S[" E "]" => Over.mk (Spec.algebraMap k E)
local notation "O" => Over.mk (j ≫ c)

/-- The actual places of the open geometric model transform by the
coefficient action, while a split geometric cusp is fixed. The same
automorphism gives the weight separation on Pic⁰ of this model. -/
theorem exists_geometricPlaceFrobenius
    (E : IntermediateField k L) [Fintype E] [Algebra.IsAlgebraic E L]
    (b : S[E] ⟶ O) :
    let _ : Algebra L F := (baseToFunctionField cL).toAlgebra
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic E L
    let u := originalPointCoefficientMap (σ.restrictScalars k)⁻¹
    ∃ g : SemilinearAut L F,
      (∀ a, SemilinearAut.baseAut g a = a ^ Fintype.card E) ∧
      (∀ x : S[L] ⟶ O, g • geometricOpenPlace L c j D hD x =
        geometricOpenPlace L c j D hD (u ≫ x)) ∧
      (Function.Surjective (originalBoundaryPointExtension c j E) →
        ∀ v, CurveModel.functionFieldModulus M DL v ≠ 0 → g • v = v) ∧
      ∀ {A : Type} [AddCommGroup A] (f : A →+ Pic0 L F),
        (∀ a : A, ∃ n : ℕ+, IsUnit ((n : ℕ) : E) ∧ (n : ℕ) • a = 0) →
        (∀ n : ℕ+, Function.Surjective fun a : A => (n : ℕ) • a) →
        (∀ a, g • f a = Fintype.card E • f a) → f = 0 := by
  intro alg σ u
  have : IsCurveOver L F := (literalCurveModel_functionField_properties cL).1
  let ε : SchemeHomOver (specMap k E) c :=
    ⟨b.left ≫ j, (Category.assoc _ _ _).trans (Over.w b)⟩
  obtain ⟨g, hg, hpt, hvan⟩ := exists_constantModelFrobenius_with_divisible_vanishing
    E c ε M (Iso.refl _) (Category.id_comp (pullback.snd c (specMap k L)))
  have h (v w : Place L F)
      (e : (compactPointOfGeometricPlace L c w).val =
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (compactPointOfGeometricPlace L c v).val) :
      g • v = w := by
    rw [compactPointOfGeometricPlace_val, compactPointOfGeometricPlace_val] at e
    have he := hpt ((CurveModel.pointEquivPlace M).symm v)
      ((CurveModel.pointEquivPlace M).symm w) (by
        simp only [Iso.refl_hom]
        exact e)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at he
    exact he.symm
  refine ⟨g, hg, ?_, ?_, hvan⟩
  · intro x
    apply h
    rw [compactPointOfGeometricPlace_open, compactPointOfGeometricPlace_open]
    exact Category.assoc u.left x.left j
  · intro hs v hv
    apply h
    exact (coefficient_fixed_of_boundaryPointExtension c j E hs σ
      ⟨compactPointOfGeometricPlace L c v, compactPointOfGeometricPlace_boundary
        L c j D hD v hv⟩).symm

end EtaleFundamentalGroups.Tame
