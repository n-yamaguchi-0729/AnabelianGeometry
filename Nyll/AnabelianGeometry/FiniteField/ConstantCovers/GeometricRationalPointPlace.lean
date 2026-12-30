/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.RationalGeometricPlaceLifts
public import Nyll.SchemeTheory.FunctionFields.StalkFunctoriality

/-! # The places of actual geometric points and their finite-stage restrictions -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve TopologicalSpace AnabelianGeometry.WeightFiltration

namespace EtaleFundamentalGroups.Tame

attribute [local instance] Inertia.smoothOpenCurve
  nativeConstantCoverCompactification_smoothOfRelativeDimension
  GeometricallyIrreducible.geometricallyConnected

section NativeRestriction

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsAlgClosed κ]
  (E : IntermediateField k κ) [FiniteDimensional k E]
  [IsFiniteEtale (Spec.algebraMap k E)]
  {C X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (j : X ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  [IsIntegral (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme.{u})]

local notation "Y" => (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)
local notation "q" => coefficientModelMap (Spec.algebraMap k κ) c j ≫
  Limits.pullback.fst (Spec.algebraMap k κ) c
local notation "g" => originalGeometricConstantCoverLift k κ E (j ≫ c)
local notation "cE" => constantBaseChangeCompactificationStructure k E c
local notation "jE" => constantBaseChangeOpen k E c j
local notation "ZE" => constantBaseChangeCompactification k E (j ≫ c)
local notation "KE" => Scheme.functionField ZE

omit [Finite k] [IsAlgClosed κ] [FiniteDimensional k E] [IsProper c] in
/-- Restriction through the actual constant extension sends a geometric
closed point to the place of its closed image. -/
theorem constantCoverGeometricPlaceRestrict_closedPoint
    (y : closedPoints Y) (z : closedPoints ZE) (h : g y.val = z.val) :
    have _ : IrreducibleSpace Y := @irreducibleSpace_of_isIntegral Y inferInstance
    let _ : Algebra κ (Scheme.functionField Y) := originalGeometricOpen_algebra k κ c j
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    constantCoverGeometricPlaceRestrict k κ E c j
      (Inertia.closedPointPlace (k := κ) (X := Y) q y) =
      Inertia.closedPointPlace (jE ≫ cE) z := by
  intro spaceY coefficient coefficientE
  symm
  apply Place.ext
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ (Place.ne_top' _)
  rw [constantCoverGeometricPlaceRestrict_toValuationSubring]
  let hg := (originalGeometricConstantCoverLift_surjective k κ E (j ≫ c)).surj.denseRange
  let z' : closedPoints ZE := ⟨g y.val, h.symm ▸ z.property⟩
  have hz : z = z' := Subtype.ext h.symm
  intro x hx
  rw [hz] at hx
  have hx' : x ∈ (Inertia.closedPointPlace (jE ≫ cE) z').toValuationSubring.toSubring := hx
  rw [← Inertia.closedPointPlace_range (jE ≫ cE) z'] at hx'
  change (g).denseFieldMap hg x ∈ (Inertia.closedPointPlace q y).toValuationSubring.toSubring
  rw [← Inertia.closedPointPlace_range q y]
  obtain ⟨b, rfl⟩ := hx'
  exact ⟨(g).stalkMap y.val b, ((g).functionFieldMap_algebraMap_stalk hg y.val b).symm⟩

end NativeRestriction

section GeometricPointChart

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

local notation "s" => Spec.algebraMap k κ
local notation "Y" => (Limits.pullback (Spec.algebraMap k κ) f : Scheme)
local notation "q" => pullback.fst (Spec.algebraMap k κ) f

/-- Points over the algebraic coefficient field are rational points of the
literal geometric pullback. -/
def originalGeometricRationalPointEquiv :
    (Over.mk s ⟶ Over.mk f) ≃ {P : Spec (.of κ) ⟶ Y // P ≫ q = 𝟙 _} where
  toFun P := ⟨pullback.lift (𝟙 _) P.left ((Category.id_comp _).trans (Over.w P).symm),
    pullback.lift_fst ..⟩
  invFun P := Over.homMk (P.val ≫ pullback.snd s f) (by
    change P.val ≫ pullback.snd s f ≫ f = s
    rw [← pullback.condition, ← Category.assoc, P.property, Category.id_comp])
  left_inv P := by
    apply Over.OverMorphism.ext
    exact pullback.lift_snd ..
  right_inv P := by
    apply Subtype.ext
    apply pullback.hom_ext (f := s) (g := f)
    · exact (pullback.lift_fst ..).trans P.property.symm
    · exact pullback.lift_snd ..

variable (t : Limits.pullback (Spec.algebraMap k κ) f ⟶ Spec (.of κ))
  (ht : t = Limits.pullback.fst (Spec.algebraMap k κ) f)
  [IsIntegral (Limits.pullback (Spec.algebraMap k κ) f : Scheme.{u})]
  [SmoothOfRelativeDimension 1 t] [IsSeparated t]

/-- The point equivalence for the geometric pullback with its specified structural map. -/
def originalGeometricRationalPointEquivAt :
    (Over.mk s ⟶ Over.mk f) ≃ {P : Spec (.of κ) ⟶ Y // P ≫ t = 𝟙 _} :=
  (originalGeometricRationalPointEquiv f).trans
    (Equiv.subtypeEquivRight (fun P => Iff.of_eq (congrArg (fun a => P ≫ a = 𝟙 _) ht.symm)))

/-- Each geometric open-curve point gives the place of its actual center. -/
def originalGeometricRationalPointPlace
    (P : Over.mk s ⟶ Over.mk f) :
    let _ : Algebra κ (Scheme.functionField Y) := (baseToFunctionField t).toAlgebra
    Place κ (Scheme.functionField Y) := by
  intro coefficient
  exact Inertia.closedPointPlace t
      (Inertia.rationalPointEquivDegreeOneClosedPoint t
        (originalGeometricRationalPointEquivAt f t ht P)).val

/-- The geometric center distinguishes geometric points. -/
theorem originalGeometricRationalPointPlace_injective :
    let _ : Algebra κ (Scheme.functionField Y) := (baseToFunctionField t).toAlgebra
    Function.Injective (originalGeometricRationalPointPlace f t ht) := by
  intro coefficient P Q h
  apply (originalGeometricRationalPointEquivAt f t ht).injective
  apply (Inertia.rationalPointEquivDegreeOneClosedPoint t).injective
  apply Subtype.ext
  exact Inertia.closedPointPlace_injective (k := κ) t h

end GeometricPointChart

section NativeRationalLift

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsAlgClosed κ]
  (E : IntermediateField k κ) [FiniteDimensional k E]
  [IsFiniteEtale (Spec.algebraMap k E)]
  {C X : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C] [IsIntegral X] [IsNormalIntegral X]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (j : X ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  [IsIntegral (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme.{u})]

local notation "s" => Spec.algebraMap k κ
local notation "sE" => Spec.algebraMap k E
local notation "a" => Spec.algebraMap E κ
local notation "q" => coefficientModelMap (Spec.algebraMap k κ) c j ≫
  Limits.pullback.fst (Spec.algebraMap k κ) c
local notation "g" => originalGeometricConstantCoverLift k κ E (j ≫ c)
local notation "cE" => constantBaseChangeCompactificationStructure k E c
local notation "jE" => constantBaseChangeOpen k E c j
local notation "ZE" => constantBaseChangeCompactification k E (j ≫ c)
local notation "KE" => Scheme.functionField ZE
local notation "Y" => (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)

omit [IsAlgClosed κ] in
/-- The rational place of a finite-stage point lifts to the place of the
actual scalar extension of that point. -/
theorem constantCoverRationalGeometricPlaceLift_point
    (p : {p : Spec (.of E) ⟶ ZE // p ≫ (jE ≫ cE) = 𝟙 _})
    (P : Over.mk s ⟶ Over.mk (j ≫ c))
    (hP : a ≫ p.val ≫ pullback.snd sE (j ≫ c) = P.left) :
    let _ : Algebra κ (Scheme.functionField Y) := originalGeometricOpen_algebra k κ c j
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let v := Inertia.rationalPointEquivDegreeOneInteriorPlace cE jE p
    constantCoverRationalGeometricPlaceLift k κ E c j
      ⟨v.val, v.val.isRational_iff_deg_eq_one.mpr v.property.2⟩ =
        originalGeometricRationalPointPlace (j ≫ c) q
          (originalGeometricOpen_structure k κ c j) P := by
  intro coefficient coefficientE v
  let Q := originalGeometricRationalPointEquivAt (j ≫ c) q
    (originalGeometricOpen_structure k κ c j) P
  let y := (Inertia.rationalPointEquivDegreeOneClosedPoint q Q).val
  let z := (Inertia.rationalPointEquivDegreeOneClosedPoint (jE ≫ cE) p).val
  let s' := (originalConstantFieldCover k E).hom
  let f := j ≫ c
  let q' := Limits.pullback.fst s f
  let l := Limits.pullback.fst s' f
  let r := Limits.pullback.snd s' f
  have hQ₁ : Q.val ≫ q' = 𝟙 _ :=
    (originalGeometricRationalPointEquiv f P).property
  have hQ₂ : Q.val ≫ Limits.pullback.snd s f = P.left := pullback.lift_snd ..
  have hp₁ : p.val ≫ l = 𝟙 _ :=
    (congrArg (p.val ≫ ·) (constantBaseChangeOpen_structure k E c j)).symm.trans p.property
  have hproj : Q.val ≫ g = a ≫ p.val := by
    change (Q.val ≫ g : Spec (.of κ) ⟶ Limits.pullback s' f) = a ≫ p.val
    apply pullback.hom_ext
    · change (Q.val ≫ g) ≫ l = (a ≫ p.val) ≫ l
      have h₁ : (Q.val ≫ g) ≫ l = a :=
        (Category.assoc Q.val g l).trans
          ((congrArg (Q.val ≫ ·) (originalGeometricConstantCoverLift_coefficient k κ E f)).trans
            ((Category.assoc Q.val q' a).symm.trans
              ((congrArg (· ≫ a) hQ₁).trans (Category.id_comp a))))
      have h₂ : (a ≫ p.val) ≫ l = a :=
        (Category.assoc a p.val l).trans
          ((congrArg (a ≫ ·) hp₁).trans (Category.comp_id a))
      exact h₁.trans h₂.symm
    · change (Q.val ≫ g) ≫ r = (a ≫ p.val) ≫ r
      have h₁ : (Q.val ≫ g) ≫ r = P.left :=
        (Category.assoc Q.val g r).trans
          ((congrArg (Q.val ≫ ·) (originalGeometricConstantCoverLift_projection k κ E f)).trans
            hQ₂)
      have h₂ : (a ≫ p.val) ≫ r = P.left := (Category.assoc a p.val r).trans hP
      exact h₁.trans h₂.symm
  have hy : y.val = Q.val (IsLocalRing.closedPoint κ) :=
    Inertia.rationalPointEquivDegreeOneClosedPoint_apply_val q Q
  have hz : z.val = p.val (IsLocalRing.closedPoint E) :=
    Inertia.rationalPointEquivDegreeOneClosedPoint_apply_val (jE ≫ cE) p
  have hcenter : g y.val = z.val := by
    rw [hy, hz]
    have hp := congrArg (fun t : Spec (.of κ) ⟶ ZE => t (IsLocalRing.closedPoint κ)) hproj
    exact hp.trans (congrArg p.val (Subsingleton.elim _ _))
  apply constantCoverRationalGeometricPlaceLift_eq
  change constantCoverGeometricPlaceRestrict k κ E c j (Inertia.closedPointPlace q y) = v.val
  exact (constantCoverGeometricPlaceRestrict_closedPoint k κ E c j y z hcenter).trans
    (Inertia.rationalPointEquivDegreeOneInteriorPlace_apply_val cE jE p).symm

end NativeRationalLift

end EtaleFundamentalGroups.Tame
