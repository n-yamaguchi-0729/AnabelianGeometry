/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.AlgebraicCurves.Models.Charts.IsAffineOpenMemFinsetField
import Mathlib.Topology.JacobsonSpace

/-! # Coordinates on a smooth proper integral curve

A model specifies two equivalences. The stalk condition relates the field
coordinate to the place coordinate. Affine neighbourhoods follow from the
geometry of the curve and do not require a choice in the model.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u v

namespace AlgebraicCurve

/-- The generic and closed-point coordinates of a smooth proper curve. -/
structure CurveModel (K : Type u) [Field K] (L : Type v) [Field L] [Algebra K L] where
  /-- The scheme underlying the model. -/
  C : Scheme.{u}
  /-- Structure morphism to the base field. -/
  toBase : C ⟶ Spec (.of K)
  /-- The curve is integral. -/
  [isIntegral : IsIntegral C]
  /-- The structure morphism is proper. -/
  [isProper : IsProper toBase]
  /-- The curve is smooth of relative dimension one. -/
  [smooth : SmoothOfRelativeDimension 1 toBase]
  /-- Identification of the prescribed function field with the generic stalk. -/
  ffAlgEquiv :
    let _ : Algebra K C.functionField := (baseToFunctionField toBase).toAlgebra
    L ≃ₐ[K] C.functionField
  /-- Correspondence between closed points and places. -/
  placeEquiv : closedPoints C ≃ Place K L
  /-- The stalk at a closed point gives its valuation ring. -/
  stalkImage :
    let _ : Algebra K C.functionField := (baseToFunctionField toBase).toAlgebra
    ∀ x : closedPoints C,
      (ffAlgEquiv.symm.toRingEquiv.toRingHom.comp
        (algebraMap (C.presheaf.stalk x.val) C.functionField)).range =
          (placeEquiv x).toValuationSubring.toSubring

attribute [instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

namespace CurveModel

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]

/-- Construct coordinates from a ring identification compatible with constants. -/
def ofCoordinates {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) [IsIntegral X]
    [IsProper p] [SmoothOfRelativeDimension 1 p] (φ : L ≃+* X.functionField)
    (over : ∀ a : K, φ (algebraMap K L a) = baseToFunctionField p a)
    (v : closedPoints X ≃ Place K L)
    (stalk : ∀ x : closedPoints X, (φ.symm.toRingHom.comp
      (algebraMap (X.presheaf.stalk x.val) X.functionField)).range =
        (v x).toValuationSubring.toSubring) : CurveModel K L where
  C := X
  toBase := p
  ffAlgEquiv := by
    intro A
    exact AlgEquiv.ofCommutes (e := φ) over
  placeEquiv := v
  stalkImage := by
    intro _ x
    exact stalk x

section Accessors

variable (M : CurveModel K L)

/-- The base field action on the function field. -/
abbrev functionFieldAlgebra : Algebra K M.C.functionField :=
  (baseToFunctionField M.toBase).toAlgebra

/-- Forget the base field in the generic coordinate. -/
def ffEquiv : L ≃+* M.C.functionField :=
  let _ := M.functionFieldAlgebra
  M.ffAlgEquiv.toRingEquiv

theorem ffEquiv_algebraMap (a : K) :
    M.ffEquiv (algebraMap K L a) = baseToFunctionField M.toBase a :=
  let := M.functionFieldAlgebra
  M.ffAlgEquiv.commutes a

theorem ffAlgEquiv_apply (f : L) : M.ffAlgEquiv f = M.ffEquiv f := rfl

/-- The place associated to a closed point. -/
def placeOfPoint : closedPoints M.C → Place K L := M.placeEquiv

theorem placeOfPoint_bijective : Function.Bijective M.placeOfPoint :=
  M.placeEquiv.bijective

theorem placeEquiv_apply (x : closedPoints M.C) :
    M.placeEquiv x = M.placeOfPoint x := rfl

theorem range_stalk_eq (x : closedPoints M.C) :
    (M.ffEquiv.symm.toRingHom.comp
      (algebraMap (M.C.presheaf.stalk x.val) M.C.functionField)).range =
        (M.placeOfPoint x).toValuationSubring.toSubring :=
  M.stalkImage x

theorem closed_ne_generic (x : closedPoints M.C) : x.val ≠ genericPoint M.C := by
  have all : let := stalkFunctionFieldAlgebra M.C (genericPoint M.C)
             Function.Surjective
      (algebraMap (M.C.presheaf.stalk (genericPoint M.C)) M.C.functionField) := by
    intro _ a
    refine ⟨a, ?_⟩
    change (M.C.presheaf.stalkSpecializes (specializes_refl _)).hom a = a
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  intro eq
  have onto : Function.Surjective (algebraMap (M.C.presheaf.stalk x.val) M.C.functionField) := by
    rw [eq]
    exact all
  apply (M.placeOfPoint x).ne_top'
  apply top_unique
  intro z _
  change z ∈ (M.placeOfPoint x).toValuationSubring.toSubring
  rw [← M.range_stalk_eq x]
  exact M.ffEquiv.symm.surjective.comp onto z

theorem finset_subset_affineOpen (F : Finset M.C) :
    ∃ U : M.C.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U :=
  exists_isAffineOpen_forall_mem_of_finset_of_field M.toBase F

include M in
theorem nonempty_place : Nonempty (Place K L) := by
  have : JacobsonSpace M.C := LocallyOfFiniteType.jacobsonSpace M.toBase
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := M.C))
    isClosed_univ.isLocallyClosed
  exact Nonempty.map M.placeEquiv ⟨⟨x, hx⟩⟩

end Accessors

/-- Rational points have place coordinates when every closed point is rational. -/
def pointEquivPlace [IsAlgClosed K] (M : CurveModel K L) :
    {p : Spec (.of K) ⟶ M.C // p ≫ M.toBase = 𝟙 _} ≃ Place K L :=
  (pointEquivClosedPoint M.toBase).trans M.placeEquiv

theorem pointEquivPlace_apply [IsAlgClosed K] (M : CurveModel K L)
    (p : {p : Spec (.of K) ⟶ M.C // p ≫ M.toBase = 𝟙 _}) :
    M.pointEquivPlace p = M.placeOfPoint (pointEquivClosedPoint M.toBase p) := rfl

theorem transportedPlace_stalkRange
    {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    (M : CurveModel K F)
    (π : let _ := M.functionFieldAlgebra; Place K F ≃ Place K M.C.functionField)
    (hπ : let _ := M.functionFieldAlgebra
      ∀ w : Place K F, ((π w).toValuationSubring : Set M.C.functionField) =
        M.ffAlgEquiv '' (w.toValuationSubring : Set F)) (x : closedPoints M.C) :
    let := M.functionFieldAlgebra
    (algebraMap (M.C.presheaf.stalk x.val) M.C.functionField).range =
      (π (M.placeOfPoint x)).toValuationSubring.toSubring := by
  intro alg
  apply SetLike.coe_injective
  change Set.range (algebraMap (M.C.presheaf.stalk x.val) M.C.functionField) =
    ((π (M.placeOfPoint x)).toValuationSubring : Set M.C.functionField)
  have he : ((M.placeOfPoint x).toValuationSubring : Set F) =
      M.ffEquiv.symm '' Set.range (algebraMap (M.C.presheaf.stalk x.val) M.C.functionField) := by
    rw [← Set.range_comp]
    exact (congrArg (fun S : Subring F => (S : Set F)) (M.range_stalk_eq x)).symm
  have h := hπ (M.placeOfPoint x)
  rw [he, Set.image_image] at h
  simpa only [Function.comp_def, M.ffAlgEquiv_apply, RingEquiv.apply_symm_apply,
    Set.image_id'] using h.symm

end CurveModel

end AlgebraicCurve

end
