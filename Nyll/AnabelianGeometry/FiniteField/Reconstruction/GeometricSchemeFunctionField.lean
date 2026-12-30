/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.GeometricRationalPointPlace
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoefficientBaseChangeIso
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoefficientBaseChangePlaces
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointPlaceTransport
public import Nyll.EtaleFundamentalGroups.Inertia.RationalClosedPointEquivalence
public import Nyll.SchemeTheory.FunctionFields.GenericPointNaturality
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion
public import Nyll.SchemeTheory.FunctionFields.ScalarFunctoriality
public import Nyll.SchemeTheory.FunctionFields.SemilinearCoefficients

/-! # The actual function field and place maps of a geometric isomorphism -/

public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve TopologicalSpace AnabelianGeometry.WeightFiltration
open AnabelianGeometry.FiniteField

namespace EtaleFundamentalGroups.Tame

/-- Pullback by the inverse isomorphism agrees on constants with the prescribed
coefficient equivalence. -/
theorem semilinearOpenIso_functionField_coefficients
    {κ : Type u} [Field κ] {X₁ X₂ : Scheme.{u}} [IsIntegral X₁] [IsIntegral X₂]
    (q₁ : X₁ ⟶ Spec (.of κ)) (q₂ : X₂ ⟶ Spec (.of κ)) (σ : κ ≃+* κ)
    (f : X₁ ≅ X₂) (hf : f.hom ≫ q₂ ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) = q₁)
    (a : κ) :
    f.hom.functionFieldRingEquivOfIsOpenImmersion.symm (baseToFunctionField q₁ a) =
      baseToFunctionField q₂ (σ a) := by
  apply f.hom.functionFieldRingEquivOfIsOpenImmersion.injective
  rw [RingEquiv.apply_symm_apply, Scheme.Hom.functionFieldRingEquivOfIsOpenImmersion_apply,
    Scheme.Hom.functionFieldMap_baseToFunctionField, ← hf, ← Category.assoc,
    baseToFunctionField_comp_specMap]
  rfl

/-- The forward field equivalence satisfies the same coefficient commutation
as the isomorphism of geometric schemes. -/
theorem geometricOpenIso_functionField_coefficient
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
    {X₁ X₂ : Scheme.{u}} (p₁ : X₁ ⟶ Spec (.of k)) (p₂ : X₂ ⟶ Spec (.of k))
    [IsIntegral (Limits.pullback (Spec.algebraMap k κ) p₁)]
    [IsIntegral (Limits.pullback (Spec.algebraMap k κ) p₂)]
    (f : Limits.pullback (Spec.algebraMap k κ) p₁ ≅ Limits.pullback (Spec.algebraMap k κ) p₂)
    (γ : Gal(κ/k))
    (h : (coefficientBaseChangeIso k κ p₁ γ).hom ≫ f.hom =
      f.hom ≫ (coefficientBaseChangeIso k κ p₂ γ).hom) :
    let ψ := f.hom.functionFieldRingEquivOfIsOpenImmersion.symm
    ∀ z, ψ (coefficientBaseChangeFunctionFieldEquiv k κ p₁ γ z) =
      coefficientBaseChangeFunctionFieldEquiv k κ p₂ γ (ψ z) := by
  intro ψ z
  let θ₁ := coefficientBaseChangeIso k κ p₁ γ
  let θ₂ := coefficientBaseChangeIso k κ p₂ γ
  have hfields :
      (coefficientBaseChangeFunctionFieldEquiv k κ p₁ γ).toRingHom.comp ψ.symm.toRingHom =
        ψ.symm.toRingHom.comp (coefficientBaseChangeFunctionFieldEquiv k κ p₂ γ).toRingHom := by
    let hd₁ := Scheme.Hom.denseRange_of_isOpenImmersion θ₁.hom
    let hd₂ := Scheme.Hom.denseRange_of_isOpenImmersion θ₂.hom
    let hdf := Scheme.Hom.denseRange_of_isOpenImmersion f.hom
    change (θ₁.hom.denseFieldMap hd₁).comp (f.hom.denseFieldMap hdf) =
      (f.hom.denseFieldMap hdf).comp (θ₂.hom.denseFieldMap hd₂)
    rw [functionFieldMap_comp_of_dense, functionFieldMap_comp_of_dense]
    congr 1
  apply ψ.symm.injective
  rw [ψ.symm_apply_apply]
  have hvalue := RingHom.congr_fun hfields (ψ z)
  change coefficientBaseChangeFunctionFieldEquiv k κ p₁ γ (ψ.symm (ψ z)) =
    ψ.symm (coefficientBaseChangeFunctionFieldEquiv k κ p₂ γ (ψ z)) at hvalue
  rwa [ψ.symm_apply_apply] at hvalue

attribute [local instance] Inertia.smoothOpenCurve

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
  {C₁ X₁ C₂ X₂ : Scheme.{u}} [IsIntegral X₁] [IsIntegral X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  [GeometricallyIntegral c₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
  [GeometricallyIntegral c₂]
  (j₁ : X₁ ⟶ C₁) [IsOpenImmersion j₁] (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₂]

local notation "s" => Spec.algebraMap k κ
local notation "Sκ" => Over.mk (Spec.algebraMap k κ)
local notation "O₁" => Over.mk (j₁ ≫ c₁)
local notation "O₂" => Over.mk (j₂ ≫ c₂)
local notation "Y₁" => (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁) : Scheme)
local notation "Y₂" => (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂) : Scheme)
local notation "i₁" => coefficientModelMap (Spec.algebraMap k κ) c₁ j₁
local notation "i₂" => coefficientModelMap (Spec.algebraMap k κ) c₂ j₂
local notation "Q₁" => (i₁ ≫ Limits.pullback.fst (Spec.algebraMap k κ) c₁)
local notation "Q₂" => (i₂ ≫ Limits.pullback.fst (Spec.algebraMap k κ) c₂)
local notation "P₁" => originalGeometricRationalPointPlace (j₁ ≫ c₁) Q₁
  (originalGeometricOpen_structure k κ c₁ j₁)
local notation "P₂" => originalGeometricRationalPointPlace (j₂ ≫ c₂) Q₂
  (originalGeometricOpen_structure k κ c₂ j₂)
local notation "G₁" => originalGeometricRationalPointEquiv (κ := κ) (j₁ ≫ c₁)
local notation "G₂" => originalGeometricRationalPointEquiv (κ := κ) (j₂ ≫ c₂)

omit [IsAlgClosed κ] [IsProper c₁] [IsProper c₂] in
/-- The place map defined by the actual pullback sends each geometric point
to the place of the image under the given point map. -/
theorem geometricOpenIso_place_of_point
    (w : (Sκ ⟶ O₁) ≃ (Sκ ⟶ O₂)) (σ : κ ≃+* κ) (f : Y₁ ≅ Y₂)
    (hpoint : ∀ P, Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (G₁ P).val ≫ f.hom =
      (G₂ (w P)).val) :
    let hI₁ : IsIntegral Y₁ := originalGeometricOpen_isIntegral k κ c₁ j₁
    let hI₂ : IsIntegral Y₂ := originalGeometricOpen_isIntegral k κ c₂ j₂
    let _ : IrreducibleSpace Y₁ := @irreducibleSpace_of_isIntegral Y₁ hI₁
    let _ : IrreducibleSpace Y₂ := @irreducibleSpace_of_isIntegral Y₂ hI₂
    ∀ (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
      (_hv : ∀ W, (v W).toValuationSubring = W.toValuationSubring.comap
        f.hom.functionFieldRingEquivOfIsOpenImmersion.toRingHom)
      (P : Sκ ⟶ O₁), v (P₁ P) = P₂ (w P) := by
  intro hI₁ hI₂ hIrr₁ hIrr₂ v hv P
  let a₁ := originalGeometricRationalPointEquivAt (j₁ ≫ c₁) Q₁
    (originalGeometricOpen_structure k κ c₁ j₁) P
  let a₂ := originalGeometricRationalPointEquivAt (j₂ ≫ c₂) Q₂
    (originalGeometricOpen_structure k κ c₂ j₂) (w P)
  let x := (Inertia.rationalPointEquivDegreeOneClosedPoint Q₁ a₁).val
  let y := (Inertia.rationalPointEquivDegreeOneClosedPoint Q₂ a₂).val
  have hx : x.val = (G₁ P).val (IsLocalRing.closedPoint κ) :=
    Inertia.rationalPointEquivDegreeOneClosedPoint_apply_val Q₁ a₁
  have hy : y.val = (G₂ (w P)).val (IsLocalRing.closedPoint κ) :=
    Inertia.rationalPointEquivDegreeOneClosedPoint_apply_val Q₂ a₂
  let z : closedPoints Y₂ := ⟨f.hom x.val, by
    change IsClosed ({f.hom x.val} : Set Y₂)
    rw [← Set.image_singleton]
    exact f.hom.homeomorph.isClosedMap _ x.property⟩
  have hz : z = y := by
    apply Subtype.ext
    change f.hom x.val = y.val
    rw [hx, hy, ← hpoint P]
    let b := Spec.map (CommRingCat.ofHom σ.toRingHom)
    change f.hom ((G₁ P).val (IsLocalRing.closedPoint κ)) =
      f.hom ((G₁ P).val (b (IsLocalRing.closedPoint κ)))
    rw [Subsingleton.elim (b (IsLocalRing.closedPoint κ)) (IsLocalRing.closedPoint κ)]
  have h : (Inertia.closedPointPlace Q₂ z).toValuationSubring =
      (Inertia.closedPointPlace Q₁ x).toValuationSubring.comap
        f.hom.functionFieldRingEquivOfIsOpenImmersion.toRingHom :=
    Inertia.closedPointPlace_iso_toValuationSubring Q₂ Q₁ f x
  rw [hz] at h
  exact Place.ext ((hv (P₁ P)).trans h.symm)

end EtaleFundamentalGroups.Tame
