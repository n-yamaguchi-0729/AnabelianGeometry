/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Geometry.Schemes.RigidifiedLineBundleOfInvertible
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Descent.InvertibleIsoToDescentDataIsAffineHom
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedBundleIsoMapPullbackRigSectionCompEq
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedBundleSubsingletonIsoMapPullbackRigSectionCompEq
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackCompPullbackCongrPasteSquaresApp

public import Mathlib.Util.WithWeakNamespace
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedDescentData

/-! # Rigidification after affine faithfully flat descent

Apply descent to the singleton family. Once the underlying module descends,
the comparison of rigidifications is functorial in each local isomorphism.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open AlgebraicGeometry.SmoothProperCurve

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

open RigidifiedDescent RigidifiedDescent.ModuleDescent

theorem compareAfterRigidification {R : Type u} [CommRing R] {C : Scheme.{u}}
    {c : C ⟶ Spec (.of R)} {ε : SchemeHomOver (𝟙 (Spec (.of R))) c}
    {T S : Scheme.{u}} {t : T ⟶ Spec (.of R)} {s : S ⟶ Spec (.of R)}
    (p : SchemeHomOver s t) {L : (pullback c t).Modules} (hL : Scheme.Modules.IsInvertible L)
    (N : RigidifiedLineBundle c ε s)
    (e : Nonempty ((Scheme.Modules.pullback (baseChangeSnd c p)).obj L ≅ N.L)) :
    Nonempty (((ofInvertible (ε := ε) L hL).pullbackAlong p).L ≅ N.L) :=
  ⟨(nonempty_ofInvertible_pullbackAlong_iso (ε := ε) p hL).some ≪≫
    (nonempty_ofInvertible_iso_of_iso (ε := ε) (hL.pullback _) N.isInvertible e.some).some ≪≫
    (nonempty_ofInvertible_iso_of_rigidified N).some⟩

theorem exists_descent_of_isAffineHom_of_flat_of_surjective_of_bijective_sections
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      let _ : Algebra A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤) :=
        Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A),
        ⊤)))
    {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R))
    (π : SchemeHomOver t' t) [IsAffineHom π.val] [Flat π.val] [Surjective π.val]
    (M' : RigidifiedLineBundle c ε t')
    (hM' : ∀ (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R))
      (p₁ p₂ : SchemeHomOver z t'),
      p₁.val ≫ π.val = p₂.val ≫ π.val →
        Nonempty ((M'.pullbackAlong p₁).L ≅ (M'.pullbackAlong p₂).L)) :
    ∃ M : RigidifiedLineBundle c ε t, Nonempty ((M.pullbackAlong π).L ≅ M'.L) := by
  let F : Unit → SchemeHomOver t' t := fun _ => π
  let A : Unit → RigidifiedLineBundle c ε t' := fun _ => M'
  have compatible (i j : Unit) (Z : Scheme.{u}) (z : Z ⟶ Spec (.of R))
      (p q : SchemeHomOver z t') (eq : p.val ≫ (F i).val = q.val ≫ (F j).val) :
      Nonempty (((A i).pullbackAlong p).L ≅ ((A j).pullbackAlong q).L) :=
    hM' Z z p q eq
  have square := (RigidifiedDescent.isPullback_baseChangeSnd_snd c π).flip
  have : IsAffineHom (baseChangeSnd c π) := MorphismProperty.of_isPullback square inferInstance
  have : Flat (baseChangeSnd c π) := MorphismProperty.of_isPullback square inferInstance
  have : Surjective (baseChangeSnd c π) := MorphismProperty.of_isPullback square inferInstance
  obtain ⟨L, inv, ⟨E⟩⟩ :=
    Scheme.Modules.IsInvertible.exists_iso_toDescentData_of_isAffineHom_of_flat_of_surjective
      (baseChangeSnd c π) (familyDatum c ε F A compatible hH0) (fun i => (A i).isInvertible)
  exact ⟨ofInvertible (ε := ε) L inv, compareAfterRigidification π inv M' ⟨onChart E ()⟩⟩

theorem projectionProperties {R : Type u} [CommRing R] (S : Type u) [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) :
    IsAffineHom (pullback.fst t (specMap R S)) ∧ Flat (pullback.fst t (specMap R S)) ∧
      Surjective (pullback.fst t (specMap R S)) := by
  have pair := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap R S))).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr (inferInstance : Module.FaithfullyFlat R S))
  have sq := (IsPullback.of_hasPullback t (specMap R S)).flip
  exact ⟨MorphismProperty.of_isPullback (P := @IsAffineHom) sq inferInstance,
    MorphismProperty.of_isPullback (P := @Flat) sq pair.1,
    MorphismProperty.of_isPullback (P := @Surjective) sq pair.2⟩

theorem exists_descent_finite_faithfullyFlat_of_bijective_sections
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      let : Algebra A
          Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤) :=
        Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A
          Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤)))
    (R' : Type u) [CommRing R'] [Algebra R R'] [Module.Finite R R'] [Module.FaithfullyFlat R R']
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (M' : RigidifiedLineBundle c ε (pullback.snd t (specMap R R') ≫ specMap R R'))
    (hM' : ∀ (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R))
      (p₁ p₂ : SchemeHomOver z (pullback.snd t (specMap R R') ≫ specMap R R')),
      p₁.val ≫ pullback.fst t (specMap R R') = p₂.val ≫ pullback.fst t (specMap R R') →
        Nonempty ((M'.pullbackAlong p₁).L ≅ (M'.pullbackAlong p₂).L)) :
    ∃ M : RigidifiedLineBundle c ε t,
      Nonempty ((M.pullbackAlong ⟨pullback.fst t (specMap R R'),
        pullback.condition⟩).L ≅ M'.L) := by
  let p : SchemeHomOver (pullback.snd t (specMap R R') ≫ specMap R R') t :=
    ⟨pullback.fst t (specMap R R'), pullback.condition⟩
  obtain ⟨affine, flat, surj⟩ := projectionProperties R' t
  exact exists_descent_of_isAffineHom_of_flat_of_surjective_of_bijective_sections
    R c ε hH0 t _ p M' hM'

end AlgebraicGeometry.RelPicard.RigidifiedLineBundle
