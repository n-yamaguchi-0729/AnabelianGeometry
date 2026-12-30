/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Schemes.FunctionFields.OpenImmersionFunctionFieldIso
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.IsoCompEqOpenImmersion
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Mathlib.Topology.JacobsonSpace
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IrreducibleCriterion
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.ProperFiniteFibre
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular

/-!
# Isomorphisms of proper smooth curves from rational points in characteristic zero

For a morphism from an integral proper smooth curve to an integral proper smooth
scheme over an algebraically closed field of characteristic zero, bijectivity on
rational points implies that the original morphism is an isomorphism.

The diagonal and residue-field maps give a finite birational morphism.
Regularity of the smooth target supplies the normality needed to conclude.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

universe u

private theorem surjective_of_contains_closedPoints
    {X Y : Scheme.{u}} (f : X ⟶ Y) [UniversallyClosed f] [JacobsonSpace Y]
    (h : closedPoints Y ⊆ Set.range f) : Surjective f := by
  have hd : Dense (closedPoints Y) := by
    rw [dense_iff_closure_eq]
    have hc := JacobsonSpace.closure_inter_closedPoints_eq_closure
      (X := Y) (S := Set.univ) isOpen_univ.isLocallyClosed
    simpa only [Set.univ_inter, closure_univ] using hc
  have : IsDominant f := ⟨hd.mono h⟩
  exact surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range

private theorem surjective_of_surjective_rationalPoints
    {K : Type u} [Field K] [IsAlgClosed K] {X Y : Scheme.{u}}
    (c : X ⟶ Spec (CommRingCat.of K)) (d : Y ⟶ Spec (CommRingCat.of K))
    [IsProper c] [IsProper d] (f : Over.mk c ⟶ Over.mk d)
    (h : Function.Surjective
      (fun p : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ Over.mk c => p ≫ f)) :
    Surjective f.left := by
  let g : X ⟶ Y := f.left
  have hgbase : g ≫ d = c := f.w
  have : IsProper (g ≫ d) := by rw [hgbase]; infer_instance
  have : IsProper g := IsProper.of_comp g d
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace d
  change Surjective g
  apply surjective_of_contains_closedPoints (X := X) (Y := Y) g
  intro y hy
  let q : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ Over.mk d :=
    Over.homMk (pointOfClosedPoint d y hy) (pointOfClosedPoint_comp d y hy)
  obtain ⟨p, hp⟩ := h q
  refine ⟨p.left (IsLocalRing.closedPoint K), ?_⟩
  calc
    g (p.left (IsLocalRing.closedPoint K)) =
        (p ≫ f).left (IsLocalRing.closedPoint K) :=
      (Scheme.Hom.comp_apply p.left g (IsLocalRing.closedPoint K)).symm
    _ = q.left (IsLocalRing.closedPoint K) :=
      congrArg (fun r => r.left (IsLocalRing.closedPoint K)) hp
    _ = y := pointOfClosedPoint_apply d y hy (IsLocalRing.closedPoint K)

private theorem universallyInjective_of_injective_rationalPoints
    {K : Type u} [Field K] [IsAlgClosed K] {X Y : Scheme.{u}}
    (c : X ⟶ Spec (CommRingCat.of K)) (d : Y ⟶ Spec (CommRingCat.of K))
    [IsProper c] [IsProper d] (f : Over.mk c ⟶ Over.mk d)
    (h : Function.Injective
      (fun p : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ Over.mk c => p ≫ f)) :
    UniversallyInjective f.left := by
  let g : X ⟶ Y := f.left
  have hgbase : g ≫ d = c := f.w
  have : IsProper (g ≫ d) := by rw [hgbase]; infer_instance
  have : IsProper g := IsProper.of_comp g d
  let b : pullback g g ⟶ Spec (CommRingCat.of K) :=
    pullback.fst g g ≫ c
  have : LocallyOfFiniteType b := inferInstance
  have : JacobsonSpace ↥(pullback g g : Scheme.{u}) :=
    LocallyOfFiniteType.jacobsonSpace b
  rw [UniversallyInjective.iff_diagonal]
  apply surjective_of_contains_closedPoints (pullback.diagonal g)
  intro z hz
  let q : Spec (CommRingCat.of K) ⟶ pullback g g :=
    pointOfClosedPoint b z hz
  have hq : q ≫ b = 𝟙 _ := pointOfClosedPoint_comp b z hz
  have hbase : pullback.snd g g ≫ c = pullback.fst g g ≫ c := by
    calc
      pullback.snd g g ≫ c =
          (pullback.snd g g ≫ g) ≫ d := by rw [Category.assoc, hgbase]
      _ = (pullback.fst g g ≫ g) ≫ d :=
        congrArg (fun r => r ≫ d) (pullback.condition (f := g) (g := g)).symm
      _ = pullback.fst g g ≫ c := by rw [Category.assoc, hgbase]
  let p₁ : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ Over.mk c :=
    Over.homMk (q ≫ pullback.fst g g) (by
      rw [Category.assoc]
      exact hq)
  let p₂ : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ Over.mk c :=
    Over.homMk (q ≫ pullback.snd g g) (by
      change (q ≫ pullback.snd g g) ≫ c = 𝟙 _
      rw [Category.assoc, hbase]
      exact hq)
  have hp : p₁ ≫ f = p₂ ≫ f := by
    apply Over.OverMorphism.ext
    change (q ≫ pullback.fst g g) ≫ g =
      (q ≫ pullback.snd g g) ≫ g
    rw [Category.assoc, Category.assoc, pullback.condition]
  have heq : q ≫ pullback.fst g g = q ≫ pullback.snd g g :=
    congrArg Over.Hom.left (h hp)
  have hdiag : (q ≫ pullback.fst g g) ≫ pullback.diagonal g = q := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
    · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, heq]
  refine ⟨(q ≫ pullback.fst g g) (IsLocalRing.closedPoint K), ?_⟩
  calc
    pullback.diagonal g
        ((q ≫ pullback.fst g g) (IsLocalRing.closedPoint K)) =
        ((q ≫ pullback.fst g g) ≫ pullback.diagonal g)
          (IsLocalRing.closedPoint K) :=
      (Scheme.Hom.comp_apply (q ≫ pullback.fst g g) (pullback.diagonal g)
        (IsLocalRing.closedPoint K)).symm
    _ = q (IsLocalRing.closedPoint K) :=
      congrArg (fun r => r (IsLocalRing.closedPoint K)) hdiag
    _ = z := pointOfClosedPoint_apply b z hz (IsLocalRing.closedPoint K)

private theorem residueFieldMap_isIso_of_universallyInjective_charZero
    {K : Type u} [Field K] [CharZero K] {X Y : Scheme.{u}}
    (d : Y ⟶ Spec (CommRingCat.of K)) (f : X ⟶ Y) [UniversallyInjective f]
    (x : X) : IsIso (f.residueFieldMap x) := by
  let b : CommRingCat.of K ⟶ Y.residueField (f x) :=
    Spec.preimage (Y.fromSpecResidueField (f x) ≫ d)
  have : CharZero (Y.residueField (f x)) := charZero_of_injective_ringHom b.hom.injective
  let : Algebra (Y.residueField (f x)) (X.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  have hfres : Function.Injective f ∧
      ∀ y : X, (f.residueFieldMap y).hom.IsPurelyInseparable :=
    ((tfae_universallyInjective f).out 1 3).mp (inferInstance : UniversallyInjective f)
  have hp : (f.residueFieldMap x).hom.IsPurelyInseparable := hfres.2 x
  have : IsPurelyInseparable (Y.residueField (f x)) (X.residueField x) := hp
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨(f.residueFieldMap x).hom.injective,
    IsPurelyInseparable.surjective_algebraMap_of_isSeparable
      (Y.residueField (f x)) (X.residueField x)⟩

private theorem residue_genericPoint_isIso (X : Scheme.{u}) [IsIntegral X] :
    IsIso (X.residue (genericPoint X)) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨(X.residue (genericPoint X)).hom.injective, X.residue_surjective (genericPoint X)⟩

/-- A morphism from an integral proper smooth curve to an integral proper smooth
scheme over an algebraically closed field of characteristic zero is an isomorphism
if its actual map on rational points is bijective. -/
theorem Scheme.Hom.isIso_of_bijective_points_of_charZero
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {X Y : Scheme.{u}}
    (c : X ⟶ Spec (CommRingCat.of K)) (d : Y ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsProper c] [SmoothOfRelativeDimension 1 c]
    [IsIntegral Y] [IsProper d] [Smooth d] (f : Over.mk c ⟶ Over.mk d)
    (h : Function.Bijective
      (fun p : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ Over.mk c => p ≫ f)) :
    IsIso f.left := by
  let g : X ⟶ Y := f.left
  have hgbase : g ≫ d = c := f.w
  have : Surjective g := surjective_of_surjective_rationalPoints c d f h.2
  have : UniversallyInjective g := universallyInjective_of_injective_rationalPoints c d f h.1
  have hη : g (genericPoint X) = genericPoint Y := by
    apply IsGenericPoint.eq _ (genericPoint_spec Y)
    have hg := (genericPoint_spec X).image g.continuous
    rw [Set.image_univ, g.surjective.range_eq, closure_univ] at hg
    exact hg
  have : IsIso (X.residue (genericPoint X)) := residue_genericPoint_isIso X
  have : IsIso (Y.residue (g (genericPoint X))) := by
    rw [hη]
    exact residue_genericPoint_isIso Y
  have : IsIso (g.residueFieldMap (genericPoint X)) :=
    residueFieldMap_isIso_of_universallyInjective_charZero d g (genericPoint X)
  have hcomp : IsIso (g.stalkMap (genericPoint X) ≫ X.residue (genericPoint X)) := by
    rw [← Scheme.residue_residueFieldMap]
    infer_instance
  have : IsIso (g.stalkMap (genericPoint X)) :=
    (isIso_comp_right_iff (g.stalkMap (genericPoint X))
      (X.residue (genericPoint X))).mp hcomp
  let : IsProper (g ≫ d) := by rw [hgbase]; infer_instance
  let : IsProper g := IsProper.of_comp g d
  have hg_injective : Function.Injective g :=
    g.injective
  let : IsFinite g := (isFinite_iff_isProper_and_forall_finite_preimage_singleton g).mpr
    ⟨inferInstance, fun y => Set.Subsingleton.finite (by
      intro a ha b hb
      apply hg_injective
      exact (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)⟩
  let : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field d)
  exact isIso_of_isIntegralHom_of_isBirational_of_isNormal g
    (isBirational_of_isIso_stalkMap_genericPoint g)

end AlgebraicGeometry
