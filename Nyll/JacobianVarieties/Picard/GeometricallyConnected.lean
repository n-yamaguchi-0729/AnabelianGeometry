/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Schemes.RigidifiedLineBundleOfInvertible
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleIsoTensorUnitLocalRing

import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback
import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd
import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.UnrigidifiedAlgEquivZero

/-!
# Connectedness via families of Picard classes

For each rational point take a family joining its line bundle to the
trivial one. The universal property sends the entire parameter scheme
to the Picard fibre. Its image lies in the component of the origin.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian

universe u

namespace AlgebraicGeometry.RelPicard

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
  {ε : SchemeHomOver (𝟙 _) c} {D : RelativePic0Designation R c}
  {k : Type u} [Field k]

/-- A trivial marked fibre makes each geometric fibre algebraically trivial.
The second marked point after scalar extension is the graph of the test point. -/
private theorem familyZero {B : Scheme.{u}} (b : B ⟶ Spec (.of k))
    [LocallyOfFiniteType b] [GeometricallyIntegral b] (y : Spec (.of k) ⟶ Spec (.of R))
    (a : SchemeHomOver (𝟙 _) b) (N : Unrigidified.LineBundle c (b ≫ y))
    (triv : (Scheme.Modules.pullback
      (baseChangeSnd c (⟨a.val, by rw [← Category.assoc, a.property, Category.id_comp]⟩ :
        SchemeHomOver y (b ≫ y)))).obj N.val ≅ 𝟙_ _) :
    Unrigidified.FibrewiseZero N := by
  intro K _ _ s
  let κ := s ≫ b
  let t := pullback.snd b κ
  let p := fibreAt c (b ≫ y) s
  let u := pullback.fst (pullback.snd c (b ≫ y)) s
  let r := pullback.fst p t
  let v := pullback.snd p t
  let g := pullback.fst b κ
  have up : u ≫ pullback.snd c (b ≫ y) = p ≫ s := pullback.condition
  have rv : r ≫ p = v ≫ t := pullback.condition
  have gt : g ≫ b = t ≫ κ := pullback.condition
  let m := pullback.lift (r ≫ u ≫ pullback.fst c (b ≫ y)) (v ≫ g)
    (show (r ≫ u ≫ pullback.fst c (b ≫ y)) ≫ c = (v ≫ g) ≫ b ≫ y by
      simp only [Category.assoc, pullback.condition, reassoc_of% up, reassoc_of% rv,
        reassoc_of% gt, κ])
  let z : SchemeHomOver (𝟙 _) t :=
    ⟨pullback.lift (κ ≫ a.val) (𝟙 _) (by rw [Category.assoc, a.property, Category.comp_id,
      Category.id_comp]),
      pullback.lift_snd _ _ _⟩
  let w : SchemeHomOver (𝟙 _) t :=
    ⟨pullback.lift s (𝟙 _) (Category.id_comp κ).symm, pullback.lift_snd _ _ _⟩
  let π := pullback.fst p (𝟙 _)
  let j : SchemeHomOver y (b ≫ y) := ⟨a.val, by rw [← Category.assoc, a.property, Category.id_comp]⟩
  let h := baseChangeSnd c (⟨b, rfl⟩ : SchemeHomOver (b ≫ y) y)
  have ha : π ≫ p = pullback.snd p (𝟙 _) := pullback.condition.trans (Category.comp_id _)
  have left : baseChangeSnd p z ≫ m = (π ≫ u ≫ h) ≫ baseChangeSnd c j := by
    apply pullback.hom_ext
    · dsimp only [m]
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, baseChangeSnd_over_curve]
      simp only [Category.assoc, h, baseChangeSnd_over_curve]
      rfl
    · dsimp only [m]
      rw [Category.assoc, pullback.lift_snd, ← Category.assoc, baseChangeSnd_over_test]
      simp only [g, z, Category.assoc, pullback.lift_fst, h, baseChangeSnd_over_test,
        reassoc_of% baseChangeSnd_over_test, j, reassoc_of% up, reassoc_of% ha, κ]
  have right : baseChangeSnd p w ≫ m = π ≫ u := by
    apply pullback.hom_ext
    · dsimp only [m]
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, baseChangeSnd_over_curve,
        Category.assoc]
    · dsimp only [m]
      rw [Category.assoc, pullback.lift_snd, ← Category.assoc, baseChangeSnd_over_test,
        Category.assoc]
      simp only [w, g, pullback.lift_fst, Category.assoc, up, reassoc_of% ha]
  refine ⟨_, t, inferInstance, inferInstance, _, N.property.pullback m, z, w, ⟨?_⟩, ⟨?_⟩⟩
  · exact Stacks.Cech.pullbackSquareIso _ _ _ _ left N.val ≪≫
      (Scheme.Modules.pullback _).mapIso triv ≪≫ Scheme.Modules.pullbackUnitIso _
  · exact Stacks.Cech.pullbackSquareIso _ _ _ _ right N.val

private theorem familyImage [IsAlgClosed k]
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (y : Spec (.of k) ⟶ Spec (.of R)) (f : SchemeHomOver y D.toBase) :
    ∃ (B : Scheme.{u}) (_ : ConnectedSpace B) (m : B ⟶ D.P) (b : B ⟶ Spec (.of k)),
      m ≫ D.toBase = b ≫ y ∧ ∃ a z : Spec (.of k) ⟶ B, a ≫ b = 𝟙 _ ∧ z ≫ b = 𝟙 _ ∧
      a ≫ m = y ≫ D.zeroSection ∧ z ≫ m = f.val := by
  have member : FibrewiseAlgEquivZero (h.poincare.pullbackAlong f) :=
    FibrewiseAlgEquivZero.pullback f h.poincare_mem
  obtain ⟨B, b, ft, gi, F, line, a, z, ⟨ea⟩, ⟨ez⟩⟩ := member.overField
  let p := pullback.snd c y
  let π := asIso (pullback.fst p (𝟙 _))
  let j : SchemeHomOver (b ≫ y) y := ⟨b, rfl⟩
  have sq := isPullback_baseChangeSnd c j
  let N : Unrigidified.LineBundle c (b ≫ y) := ⟨_, line.pullback sq.isoPullback.hom⟩
  let test (w : SchemeHomOver (𝟙 _) b) : SchemeHomOver y (b ≫ y) :=
    ⟨w.val, by rw [← Category.assoc, w.property, Category.id_comp]⟩
  have compare (w : SchemeHomOver (𝟙 _) b) :
      baseChangeSnd c (test w) ≫ sq.isoPullback.hom = π.inv ≫ baseChangeSnd p w := by
    apply pullback.hom_ext
    · rw [Category.assoc, sq.isoPullback_hom_fst, Category.assoc, baseChangeSnd_over_curve,
        baseChangeSnd_comp]
      have id : postComp j (test w) = ⟨𝟙 _, Category.id_comp _⟩ := Subtype.ext w.property
      simp only [id, baseChangeSnd_id, π, asIso_inv, IsIso.inv_hom_id]
    · have hπ : π.inv ≫ pullback.snd p (𝟙 _) = p := by
        apply (cancel_epi π.hom).mp
        rw [π.hom_inv_id_assoc]
        exact (pullback.condition.trans (Category.comp_id _)).symm
      rw [Category.assoc, sq.isoPullback_hom_snd, baseChangeSnd_over_test, Category.assoc,
        baseChangeSnd_over_test, ← Category.assoc π.inv, hπ]
  let fibre (w : SchemeHomOver (𝟙 _) b) := Stacks.Cech.pullbackSquareIso _ _ _ _ (compare w) F
  let trivial := fibre a ≪≫ (Scheme.Modules.pullback π.inv).mapIso ea ≪≫
    Scheme.Modules.pullbackUnitIso _
  let L := RigidifiedLineBundle.ofInvertible (ε := ε) N.val N.property
  have twist : Unrigidified.BaseTwist c (b ≫ y) N ⟨L.L, L.isInvertible⟩ :=
    ⟨rigCorrection ε (b ≫ y) N.val, (N.property.pullback (rigSection c (b ≫ y) ε)).dual.1, ⟨β_ _ _⟩⟩
  have good : FibrewiseAlgEquivZero L :=
    (Unrigidified.fibrewiseZero_baseTwist_iff twist).mp (familyZero b y a N trivial)
  let m := h.classify _ L good
  have atMark (w : SchemeHomOver (𝟙 _) b) :
      Nonempty ((h.poincare.pullbackAlong (postComp m (test w))).L ≅
        (Scheme.Modules.pullback (baseChangeSnd c (test w))).obj N.val) := by
    obtain ⟨Q, hQ, ⟨i⟩⟩ := (Unrigidified.baseTwist_pullback (test w) twist)
    obtain ⟨q⟩ := hQ.nonempty_iso_tensorUnit_of_isLocalRing
    exact ⟨(h.classify_at _ L good (test w)).some ≪≫ i ≪≫
      (((Scheme.Modules.pullback p).mapIso q ≪≫ Scheme.Modules.pullbackUnitIso _) ⊗ᵢ
        Iso.refl _) ≪≫ λ_ _⟩
  have : IrreducibleSpace B := GeometricallyIrreducible.irreducibleSpace_of_subsingleton (f := b)
  refine ⟨B, inferInstance, m.val, b, m.property, a.val, z.val, a.property, z.property, ?_, ?_⟩
  · let o : SchemeHomOver (𝟙 _) D.toBase := ⟨D.zeroSection, D.zeroSection_toBase⟩
    let y' : SchemeHomOver y (𝟙 _) := ⟨y, Category.comp_id _⟩
    let origin := (h.poincare.pullbackAlongPullbackAlongIso o y').symm ≪≫
      (Scheme.Modules.pullback _).mapIso h.zero.some ≪≫ Scheme.Modules.pullbackUnitIso _
    exact congrArg Subtype.val (h.ext_of_iso y (postComp m (test a)) (postComp o y')
      ⟨(atMark a).some ≪≫ trivial ≪≫ origin.symm⟩)
  · exact congrArg Subtype.val (h.ext_of_iso y (postComp m (test z)) f
      ⟨(atMark z).some ≪≫ fibre z ≪≫ (Scheme.Modules.pullback π.inv).mapIso ez ≪≫
        (Scheme.Modules.isoPullbackInvOfIso π (N := (h.poincare.pullbackAlong f).L)
          (Iso.refl _)).symm⟩)

private theorem closureConnected [IsAlgClosed k]
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) [LocallyOfFiniteType D.toBase]
    (y : Spec (.of k) ⟶ Spec (.of R)) : ConnectedSpace ↥(pullback D.toBase y) := by
  let p := pullback.snd D.toBase y
  let origin := pullback.lift (y ≫ D.zeroSection) (𝟙 _)
    (show (y ≫ D.zeroSection) ≫ D.toBase = 𝟙 _ ≫ y by
      rw [Category.assoc, D.zeroSection_toBase, Category.comp_id, Category.id_comp])
  let o := IsLocalRing.closedPoint k
  have : JacobsonSpace ↥(pullback D.toBase y) := LocallyOfFiniteType.jacobsonSpace p
  rw [connectedSpace_iff_connectedComponent]
  refine ⟨origin o, Set.eq_univ_of_univ_subset ?_⟩
  rw [← closure_closedPoints (X := ↥(pullback D.toBase y))]
  refine closure_minimal ?_ isClosed_connectedComponent
  intro x hx
  let s := pointOfClosedPoint p x hx
  have hs : s ≫ p = 𝟙 _ := pointOfClosedPoint_comp p x hx
  let f : SchemeHomOver y D.toBase := ⟨s ≫ pullback.fst D.toBase y, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]⟩
  obtain ⟨B, conn, m, b, baseEq, a, z, ha, hz, ma, mz⟩ := familyImage h y f
  let u := pullback.lift m b baseEq
  have h0 : a ≫ u = origin := by
    apply pullback.hom_ext <;>
      simp only [u, origin, Category.assoc, pullback.lift_fst, pullback.lift_snd, ma, ha]
  have h1 : z ≫ u = s := by
    apply pullback.hom_ext
    · simp only [u, Category.assoc, pullback.lift_fst, mz, f]
    · simp only [u, Category.assoc, pullback.lift_snd, hz]
      exact hs.symm
  apply (isPreconnected_range u.continuous).subset_connectedComponent
  · exact ⟨a o, congrArg (fun f => (f : Spec (.of k) ⟶ pullback D.toBase y) o) h0⟩
  · exact ⟨z o, (congrArg (fun f => (f : Spec (.of k) ⟶ pullback D.toBase y) o) h1).trans
    (pointOfClosedPoint_apply p x hx _)⟩

/-- The scheme representing algebraically trivial bundles has connected geometric fibres. -/
theorem geometricallyConnected_of_representsRelSubPic_algEquivZeroCut
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
    (ε : SchemeHomOver (𝟙 _) c) (D : RelativePic0Designation R c)
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) [LocallyOfFiniteType D.toBase] :
    GeometricallyConnected D.toBase := by
  refine ⟨fun K _ y Z fst snd hP => ?_⟩
  let j := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  have := closureConnected h (j ≫ y)
  let d : SchemeHomOver (j ≫ y) y := ⟨j, rfl⟩
  have : Surjective (baseChangeSnd D.toBase d) :=
    MorphismProperty.of_isPullback (P := @Surjective) (isPullback_baseChangeSnd D.toBase d).flip
      (show Surjective j from inferInstance)
  have := (baseChangeSnd D.toBase d).surjective.connectedSpace (baseChangeSnd D.toBase d).continuous
  exact (Scheme.homeoOfIso hP.isoPullback).symm.connectedSpace_iff.mp inferInstance

end AlgebraicGeometry.RelPicard
