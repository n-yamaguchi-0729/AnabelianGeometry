/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Topology.JacobsonSpace
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import Nyll.SchemeTheory.FunctionFields.AffineFunctionFieldNaturality
import Nyll.SchemeTheory.Morphisms.SectionRigidity

/-! # Testing morphisms on the reduced geometric generic fibre -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace SchemeHomOver_ext_of_forall_algebraicClosure_point_of_isReduced_of_flat.RigKerGeomPoints

variable {R L : Type u} [CommRing R] [IsDomain R] [Field L] [IsAlgClosed L] [Algebra R L]

theorem ext_of_forall_geometric_point (hinj : Function.Injective (algebraMap R L))
    {Y X : Scheme.{u}} (t : Y ⟶ Spec (CommRingCat.of R)) (s : X ⟶ Spec (CommRingCat.of R))
    [Flat t] [LocallyOfFiniteType t] [IsSeparated s] [IsReduced Y]
    (φ ψ : Y ⟶ X) (hφ : φ ≫ s = t) (hψ : ψ ≫ s = t)
    (h : ∀ x : Spec (CommRingCat.of L) ⟶ Y, x ≫ t = Spec.map (CommRingCat.ofHom (algebraMap R L)) →
      x ≫ φ = x ≫ ψ) : φ = ψ := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap R L))
  have : IsDominant b := ⟨Scheme.Hom.affineSpecMap_denseRange_of_injective _ hinj⟩
  have : IsSchemeTheoreticallyDominant b :=
    (isSchemeTheoreticallyDominant_iff_isDominant b).mpr inferInstance
  have : IsDominant (pullback.fst t b) :=
    (isSchemeTheoreticallyDominant_iff_isDominant _).mp
      (IsSchemeTheoreticallyDominant.pullbackFst t b)
  let I := vanishingIdeal (⊤ : Closeds ↥(Limits.pullback t b))
  have : IsReduced I.subscheme := isReduced_subscheme_vanishingIdeal _
  have : Surjective I.subschemeι :=
    ⟨Set.range_eq_univ.mp (range_subschemeι_vanishingIdeal (⊤ : Closeds ↥(Limits.pullback t b)))⟩
  let q := I.subschemeι ≫ pullback.fst t b
  let r := I.subschemeι ≫ pullback.snd t b
  have square : q ≫ t = r ≫ b := by
    unfold q r
    rw [Category.assoc, Category.assoc, pullback.condition]
  apply ext_of_isDominant_of_isSeparated s (hφ.trans hψ.symm) q
  let lift (a : Y ⟶ X) (ha : a ≫ s = t) := pullback.lift (q ≫ a) r
    (show (q ≫ a) ≫ s = r ≫ b by rw [Category.assoc, ha, square])
  suffices e : lift φ hφ = lift ψ hψ by
    have eq := congrArg (fun z => z ≫ pullback.fst s b) e
    unfold lift at eq
    rwa [pullback.lift_fst, pullback.lift_fst] at eq
  refine ext_of_forall_comp_eq_of_isAlgClosed r (pullback.snd s b)
    (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _) ?_
  intro x hx
  apply pullback.hom_ext
  · have base : (x ≫ q) ≫ t = b := by
      rw [Category.assoc, square, ← Category.assoc, hx, Category.id_comp]
    unfold lift
    rw [Category.assoc x, Category.assoc x, pullback.lift_fst, pullback.lift_fst,
      ← Category.assoc, ← Category.assoc]
    exact h _ base
  · unfold lift
    rw [Category.assoc x, Category.assoc x, pullback.lift_snd, pullback.lift_snd]

end SchemeHomOver_ext_of_forall_algebraicClosure_point_of_isReduced_of_flat.RigKerGeomPoints
end AlgebraicCurves.Geometry.Schemes.Proofs

namespace AlgebraicGeometry

open AlgebraicCurves.Geometry.Schemes.Proofs
open SchemeHomOver_ext_of_forall_algebraicClosure_point_of_isReduced_of_flat

theorem SchemeHomOver.ext_of_forall_algebraicClosure_point_of_isReduced_of_flat
    {R : Type u} [CommRing R] [IsDomain R] (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (Kbar : Type u) [Field Kbar] [Algebra K Kbar] [IsAlgClosure K Kbar] [Algebra R Kbar]
      [IsScalarTower R K Kbar]
    {Y X : Scheme.{u}} {gY : Y ⟶ Spec (CommRingCat.of R)} {gX : X ⟶ Spec (CommRingCat.of R)}
    [Flat gY] [LocallyOfFiniteType gY] [IsReduced Y] [IsSeparated gX]
    (φ ψ : SchemeHomOver gY gX)
    (h : ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R Kbar))) gY,
      x.val ≫ φ.val = x.val
      ≫ ψ.val) :
    φ = ψ := by
  have : IsAlgClosed Kbar := IsAlgClosure.isAlgClosed K
  apply Subtype.ext
  refine RigKerGeomPoints.ext_of_forall_geometric_point (L := Kbar) ?_
    gY gX φ.val ψ.val φ.property ψ.property (fun x hx => h ⟨x, hx⟩)
  rw [IsScalarTower.algebraMap_eq R K Kbar]
  exact (algebraMap K Kbar).injective.comp (IsFractionRing.injective R K)

end AlgebraicGeometry
