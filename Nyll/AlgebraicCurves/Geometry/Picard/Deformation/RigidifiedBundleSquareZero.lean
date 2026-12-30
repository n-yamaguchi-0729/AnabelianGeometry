/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.SquareZeroProjectiveModules
public import Nyll.AlgebraicCurves.Geometry.Projective.TwoAffineCoverInvertibleSectionsOfEquiv
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverIdealPullbackCoverRingEquivQuotientAppLE
public import Nyll.AlgebraicCurves.Geometry.Projective.TwoAffineCoverSectionsOfInvertibleProjectiveFiniteFinrank
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivOverlapQuotientBaseChange
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverIsoPullbackBaseChangeSnd
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.StageHom
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedBundleIsoUnitPullbackRigSection

/-! # Lifting a rigidified bundle on two affine charts -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard
  NeronModelInfra TensorProduct

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

/-- Transport the projective module through the chart identification, lift it,
and test the rank of the lift on fields. -/
private theorem liftChart {A D : Type u} [CommRing A] [CommRing D]
    (J : Ideal A) (nil : J ^ 2 = ⊥) (e : A ⧸ J ≃+* D)
    (P : Type u) [AddCommGroup P] [Module D P] [Module.Projective D P] [Module.Finite D P]
    (rank : ∀ (K : Type u) [Field K] [Algebra D K], Module.finrank K (K ⊗[D] P) = 1) :
    let : Module (A ⧸ J) P := Module.compHom P e.toRingHom
    ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Module A Q),
      Module.Projective A Q ∧ Module.Finite A Q ∧
      Nonempty (((A ⧸ J) ⊗[A] Q) ≃ₗ[A ⧸ J] P) ∧
      ∀ (K : Type u) [Field K] [Algebra A K], Module.finrank K (K ⊗[A] Q) = 1 := by
  intro moduleP
  have : RingHomInvPair e.symm.toRingHom e.toRingHom :=
    ⟨RingHom.ext e.apply_symm_apply, RingHom.ext e.symm_apply_apply⟩
  have : RingHomInvPair e.toRingHom e.symm.toRingHom :=
    ⟨RingHom.ext e.symm_apply_apply, RingHom.ext e.apply_symm_apply⟩
  let transport : P ≃ₛₗ[e.symm.toRingHom] P :=
    { AddEquiv.refl P with
      map_smul' := fun r x => congrArg (fun d : D => d • x) (e.apply_symm_apply r).symm }
  have : RingHomSurjective e.symm.toRingHom := ⟨e.symm.surjective⟩
  have : Module.Finite (A ⧸ J) P :=
    Module.Finite.of_surjective transport.toLinearMap transport.surjective
  have : Module.Projective (A ⧸ J) P := Module.Projective.of_equiv transport
  obtain ⟨Q, add, modQ, projective, finite, ⟨iso⟩⟩ :=
    Module.Projective.exists_baseChange_quotient_iso_of_squareZero J nil P
  exact ⟨Q, add, modQ, projective, finite, ⟨iso⟩,
    Module.finrank_baseChange_eq_of_quotient_squareZero_linearEquiv J nil e P Q rank iso⟩

open Scheme.TwoAffineOpenCover in
theorem exists_of_squareZero_of_twoAffineOpenCover
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (𝒱 : C.TwoAffineOpenCover)
    {B : Type u} [CommRing B] [Algebra R B] (I : Ideal B) (hI : I ^ 2 = ⊥)
    (ι : SchemeHomOver
      (Spec.map (CommRingCat.ofHom (algebraMap R (B ⧸ I))))
      (Spec.map (CommRingCat.ofHom (algebraMap R B))))
    (hι : ι.val = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    (M : RigidifiedLineBundle c ε (Spec.map (CommRingCat.ofHom (algebraMap R (B ⧸ I))))) :
    ∃ M' : RigidifiedLineBundle c ε (Spec.map (CommRingCat.ofHom (algebraMap R B))),
      Nonempty ((M'.pullbackAlong ι).L ≅ M.L) := by
  let source := 𝒱.pullback c B
  let target := 𝒱.pullback c (B ⧸ I)
  let π := pullback.snd c (Scheme.TwoAffineOpenCover.specMap R B)
  let π₀ := pullback.snd c (Scheme.TwoAffineOpenCover.specMap R (B ⧸ I))
  let rings := source.cover π
  let sections := target.sectionsOf π₀ M.L
  obtain ⟨p, f, r, q, g, s, -⟩ :=
    target.sectionsOf_isInvertible_projective_finite_finrank π₀ M.L M.isInvertible
  obtain ⟨J, K, H, nilJ, nilK, nilH, a, b, t, left, right, u, v, w⟩ :=
    exists_ideal_pullback_cover_ringEquiv_quotient_appLE_of_squareZero 𝒱 c I hI
  obtain ⟨P, _, _, projP, finP, ⟨iP⟩, rankP⟩ := liftChart J nilJ a sections.M0 r
  obtain ⟨Q, _, _, projQ, finQ, ⟨iQ⟩, rankQ⟩ := liftChart K nilK b sections.M1 s
  let : Algebra rings.A0 rings.A01 := rings.ρ0.toRingHom.toAlgebra
  let : Algebra rings.A1 rings.A01 := rings.ρ1.toRingHom.toAlgebra
  let : Module (rings.A01 ⧸ H) sections.M01 := Module.compHom _ t.toRingHom
  obtain ⟨l, m, hl, hm⟩ :=
    exists_linearEquiv_overlap_quotient_baseChange_of_lift_of_compat
      c 𝒱 I M.L M.isInvertible J K H a b t left right P Q iP iQ
  -- The right restriction lands in the left overlap module, so lift in that direction.
  obtain ⟨back, reduced⟩ :=
    Module.Projective.exists_linearEquiv_of_baseChange_quotient_of_squareZero_of_compat H nilH
      (rings.A01 ⊗[rings.A1] Q) (rings.A01 ⊗[rings.A0] P) (m.trans l.symm)
  obtain ⟨L, inv, e, d, o, el, dr⟩ :=
    source.exists_isInvertible_sectionsOf_equiv_of_projective π P Q rankP rankQ back.symm
  have compare : Nonempty (((Scheme.Modules.pullback (baseChangeSnd c ι)).obj L) ≅ M.L) := by
    refine nonempty_iso_pullback_baseChangeSnd_of_sectionsOf_lift_appLE_of_overlap_iso
      c 𝒱 I ι hι M.L M.isInvertible J K H a b t left right u v w P Q iP iQ
      back.symm l hl ?_ L inv e d o el dr
    intro y
    exact (congrArg l (reduced ((1 : rings.A01) ⊗ₜ[rings.A1] y))).trans
      ((l.apply_symm_apply _).trans (hm y))
  have trivial := nonempty_iso_unit_pullback_rigSection_of_squareZero_of_pullback_iso
    c ε I hI ι hι M L inv compare
  exact ⟨⟨L, inv, trivial⟩, compare⟩

end AlgebraicGeometry.RelPicard.RigidifiedLineBundle
