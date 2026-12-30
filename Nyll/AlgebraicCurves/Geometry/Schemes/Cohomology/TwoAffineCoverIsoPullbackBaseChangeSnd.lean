/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Util.WithWeakNamespace
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.StageHom
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverIsoSectionsOfLinearEquiv
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverStageSectionsOfBaseChangeEquiv
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverStageBaseChangeIsosStructureSheaf

import StacksFrontier.AlgebraicGeometry.PullbackSections.Affine

/-! # Comparing lifts on quotient charts

The supplied quotient presentations already identify the section ring
on each target chart. Apply Stacks affine pullback directly over that
ring. Every local section is pulled back from a single generator because
the section ring map is surjective.
-/

public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct NeronModelInfra
open AlgebraicGeometry.RelPicard

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

open scoped ChangeOfRings in
private theorem quotient_coordinates {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (D : ModuleCat.{u} A) (N M : ModuleCat.{u} B)
    (iso : (ModuleCat.extendScalars f).obj D ≅ N) (g : D → N)
    (unit : ∀ x : D, iso.hom ((1 : B) ⊗ₜ[A, f] x) = g x)
    (J : Ideal A) (φ : A ⧸ J ≃+* B) (compat : ∀ t, φ (Ideal.Quotient.mk J t) = f t)
    {P : Type u} [AddCommGroup P] [Module A P] (basis : D ≃ₗ[A] P) :
    let := Module.compHom M φ.toRingHom
    ∀ target : (A ⧸ J) ⊗[A] P ≃ₗ[A ⧸ J] M,
    ∃ e : N ≃ₗ[B] M, (∀ m, e (g m) = target (1 ⊗ₜ[A] basis m)) ∧ Function.Surjective g := by
  intro targetAction target
  let := f.toAlgebra
  let sections : B ⊗[A] D ≃ₗ[B] N := iso.toLinearEquiv
  let := φ.toRingHom.toAlgebra
  let := Module.compHom N φ.toRingHom
  have : IsScalarTower A (A ⧸ J) B :=
    IsScalarTower.of_algebraMap_eq fun t => (compat t).symm
  have : IsScalarTower (A ⧸ J) B N :=
    IsScalarTower.of_compHom (A ⧸ J) B N
  let scalars := LinearEquiv.ofBijective (Algebra.linearMap (A ⧸ J) B)
    (show Function.Bijective (Algebra.linearMap (A ⧸ J) B) from φ.bijective)
  let reduce := (AlgebraTensorModule.congr scalars (LinearEquiv.refl A D)).trans
    (sections.restrictScalars (A ⧸ J))
  have generator (m : D) :
      reduce (1 ⊗ₜ[A] m) = g m := by
    exact (congrArg (fun r : B => sections (r ⊗ₜ[A] m)) φ.map_one).trans
      (unit m)
  let transport := reduce.symm.trans
    ((LinearEquiv.baseChange A (A ⧸ J) _ _ basis).trans target)
  let e : N ≃ₗ[B] M :=
    { transport.toAddEquiv with
      map_smul' := fun t m => by
        obtain ⟨r, rfl⟩ := φ.surjective t
        exact transport.map_smul r m }
  refine ⟨e, fun m => ?_, fun n => ?_⟩
  · change transport _ = _
    erw [← generator m]
    change target (LinearEquiv.baseChange _ _ _ _ basis (reduce.symm (reduce _))) = _
    rw [reduce.symm_apply_apply, LinearEquiv.baseChange_tmul]
  · let fromQuot := (quotTensorEquivQuotSMul D J).symm.toEquiv.trans reduce.toEquiv
    obtain ⟨q, rfl⟩ := fromQuot.surjective n
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨m, ?_⟩
    change _ = reduce ((quotTensorEquivQuotSMul D J).symm (Submodule.Quotient.mk m))
    rw [quotTensorEquivQuotSMul_symm_mk, generator]

private theorem quotient_pullback_chart
    {X Y : Scheme.{u}} (p : Y ⟶ X) {L : X.Modules} [L.IsQuasicoherent]
    (M : Y.Modules) {U : X.Opens} {V : Y.Opens} (a : IsAffineOpen U) (b : IsAffineOpen V)
    (h : V ≤ p ⁻¹ᵁ U) (J : Ideal Γ(X, U)) (φ : Γ(X, U) ⧸ J ≃+* Γ(Y, V))
    (compat : ∀ t, φ (Ideal.Quotient.mk J t) = (p.appLE U V h).hom t)
    {P : Type u} [AddCommGroup P] [Module Γ(X, U) P] (basis : Γ(L, U) ≃ₗ[Γ(X, U)] P) :
    let := Module.compHom Γ(M, V) φ.toRingHom
    ∀ target : (Γ(X, U) ⧸ J) ⊗[Γ(X, U)] P ≃ₗ[Γ(X, U) ⧸ J] Γ(M, V),
    ∃ e : Γ((Scheme.Modules.pullback p).obj L, V) ≃ₗ[Γ(Y, V)] Γ(M, V),
      (∀ m, e (Scheme.Modules.pullbackSection p L U V h m) =
        target (1 ⊗ₜ[Γ(X, U)] basis m)) ∧
      Function.Surjective (Scheme.Modules.pullbackSection p L U V h) := by
  exact quotient_coordinates (p.appLE U V h).hom _ _ _
    (affinePullbackSectionsBaseChangeIso p L a b h) (Scheme.Modules.pullbackSection p L U V h)
    (affinePullbackSectionsBaseChangeIso_one_tmul p L a b h) J φ compat basis

theorem nonempty_iso_pullback_baseChangeSnd_of_sectionsOf_lift_appLE_of_overlap_iso
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (𝒱 : C.TwoAffineOpenCover)
    {B : Type u} [CommRing B] [Algebra R B] (I : Ideal B)
    (ι : SchemeHomOver
      (Spec.map (CommRingCat.ofHom (algebraMap R (B ⧸ I))))
      (Spec.map (CommRingCat.ofHom (algebraMap R B))))
    (hι : ι.val = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    (M : (Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R (B ⧸ I))).Modules)
    (hM : Scheme.Modules.IsInvertible M)
    (J0 : Ideal ((𝒱.pullback c B).cover (Limits.pullback.snd c
        (Scheme.TwoAffineOpenCover.specMap R B))).A0)
    (J1 : Ideal ((𝒱.pullback c B).cover (Limits.pullback.snd c
        (Scheme.TwoAffineOpenCover.specMap R B))).A1)
    (J01 : Ideal ((𝒱.pullback c B).cover (Limits.pullback.snd c
        (Scheme.TwoAffineOpenCover.specMap R B))).A01) :
    let 𝒱B := 𝒱.pullback c B
    let cB := Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R B)
    let 𝒱BI := 𝒱.pullback c (B ⧸ I)
    let cBI := Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R (B ⧸ I))
    let σst := RelPicard.baseChangeSnd c
      (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))
    let A0B := (𝒱B.cover cB).A0
    let A1B := (𝒱B.cover cB).A1
    let A01B := (𝒱B.cover cB).A01
    let P0 := (𝒱BI.sectionsOf cBI M).M0
    let P1 := (𝒱BI.sectionsOf cBI M).M1
    ∀ (φ0 : A0B ⧸ J0 ≃+* (𝒱BI.cover cBI).A0)
      (φ1 : A1B ⧸ J1 ≃+* (𝒱BI.cover cBI).A1)
      (φ01 : A01B ⧸ J01 ≃+* (𝒱BI.cover cBI).A01)
      (_ : ∀ a, φ01 (Ideal.Quotient.mk J01 ((𝒱B.cover cB).ρ0 a)) =
                (𝒱BI.cover cBI).ρ0 (φ0 (Ideal.Quotient.mk J0 a)))
      (_ : ∀ a, φ01 (Ideal.Quotient.mk J01 ((𝒱B.cover cB).ρ1 a)) =
                (𝒱BI.cover cBI).ρ1 (φ1 (Ideal.Quotient.mk J1 a)))
      (_ : ∀ a, φ0 (Ideal.Quotient.mk J0 a) =
          (σst.appLE 𝒱B.U0 𝒱BI.U0
            (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_U0 𝒱 c
              (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))).ge).hom a)
      (_ : ∀ a, φ1 (Ideal.Quotient.mk J1 a) =
          (σst.appLE 𝒱B.U1 𝒱BI.U1
            (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_U1 𝒱 c
              (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))).ge).hom a)
      (_ : ∀ a, φ01 (Ideal.Quotient.mk J01 a) =
          (σst.appLE (𝒱B.U0 ⊓ 𝒱B.U1) (𝒱BI.U0 ⊓ 𝒱BI.U1)
            (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_inf 𝒱 c
              (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))).ge).hom a)
      (P0' : Type u) [AddCommGroup P0'] [Module A0B P0']
      (P1' : Type u) [AddCommGroup P1'] [Module A1B P1'],
      let : Module (A0B ⧸ J0) P0 := Module.compHom P0 φ0.toRingHom
      let : Module (A1B ⧸ J1) P1 := Module.compHom P1 φ1.toRingHom
      ∀ (iso0 : (A0B ⧸ J0) ⊗[A0B] P0' ≃ₗ[A0B ⧸ J0] P0)
        (iso1 : (A1B ⧸ J1) ⊗[A1B] P1' ≃ₗ[A1B ⧸ J1] P1),
      let : Algebra A0B A01B := (𝒱B.cover cB).ρ0.toRingHom.toAlgebra
      let : Algebra A1B A01B := (𝒱B.cover cB).ρ1.toRingHom.toAlgebra
      let : Module (A01B ⧸ J01) (𝒱BI.sectionsOf cBI M).M01 := Module.compHom _ φ01.toRingHom
      ∀ (σ' : A01B ⊗[A0B] P0' ≃ₗ[A01B] A01B ⊗[A1B] P1')
        (iso01 : (A01B ⧸ J01) ⊗[A01B] (A01B ⊗[A0B] P0') ≃ₗ[A01B ⧸ J01] (𝒱BI.sectionsOf cBI M).M01)
        (_ : ∀ (p : P0'), iso01 ((1 : A01B ⧸ J01) ⊗ₜ[A01B] ((1 : A01B) ⊗ₜ[A0B] p)) =
              (𝒱BI.sectionsOf cBI M).r0 (iso0 ((1 : A0B ⧸ J0) ⊗ₜ[A0B] p)))
        (_ : ∀ (p : P1'), iso01 ((1 : A01B ⧸ J01) ⊗ₜ[A01B] (σ'.symm ((1 : A01B) ⊗ₜ[A1B] p))) =
              (𝒱BI.sectionsOf cBI M).r1 (iso1 ((1 : A1B ⧸ J1) ⊗ₜ[A1B] p)))
        (L' : (Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R B)).Modules)
        (_ : Scheme.Modules.IsInvertible L')
        (e0' : (𝒱B.sectionsOf cB L').M0 ≃ₗ[A0B] P0')
        (e1' : (𝒱B.sectionsOf cB L').M1 ≃ₗ[A1B] P1')
        (e01' : (𝒱B.sectionsOf cB L').M01 ≃ₗ[A01B] A01B ⊗[A0B] P0')
        (_ : ∀ m, e01' ((𝒱B.sectionsOf cB L').r0 m) = (1 : A01B) ⊗ₜ[A0B] e0' m)
        (_ : ∀ m, σ' (e01' ((𝒱B.sectionsOf cB L').r1 m)) = (1 : A01B) ⊗ₜ[A1B] e1' m),
        Nonempty ((Scheme.Modules.pullback (baseChangeSnd c ι)).obj L' ≅ M) := by
  intro 𝒱B cB 𝒱BI cBI σst A0B A1B A01B P0 P1 φ0 φ1 φ01 _ _ hψ0 hψ1 hψ01
    P0' add0 mod0 P1' add1 mod1 quotientModule0 quotientModule1 iso0 iso1 overlapAlgebra0
    overlapAlgebra1 quotientModule01 σ' iso01 hiso01_r0 hiso01_r1 L' hL' e0' e1' e01' he0' hσ'
  let : Module Γ(Limits.pullback c (specMap R B), 𝒱B.U0) P0' := mod0
  let : Module Γ(Limits.pullback c (specMap R B), 𝒱B.U1) P1' := mod1
  let : Module Γ(Limits.pullback c (specMap R B), 𝒱B.U0 ⊓ 𝒱B.U1) (A01B ⊗[A0B] P0') :=
    inferInstanceAs (Module A01B (A01B ⊗[A0B] P0'))
  let ψ := RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I))
  have : L'.IsQuasicoherent := L'.isQuasicoherent_of_locallyTrivial hL'.exists_trivialization
  have l := baseChangeSnd_preimage_U0 𝒱 c ψ
  have r := baseChangeSnd_preimage_U1 𝒱 c ψ
  have o := baseChangeSnd_preimage_inf 𝒱 c ψ
  obtain ⟨left, hl, sl⟩ := quotient_pullback_chart σst (L := L') M 𝒱B.isAffineOpen_U0
    𝒱BI.isAffineOpen_U0 l.ge J0 φ0 hψ0 e0' iso0
  obtain ⟨right, hr, sr⟩ := quotient_pullback_chart σst (L := L') M 𝒱B.isAffineOpen_U1
    𝒱BI.isAffineOpen_U1 r.ge J1 φ1 hψ1 e1' iso1
  obtain ⟨both, ho, _⟩ := quotient_pullback_chart σst (L := L') M 𝒱B.isAffineOpen_inf
    𝒱BI.isAffineOpen_inf o.ge J01 φ01 hψ01 e01' iso01
  rw [show ι = ψ from Subtype.ext hι]
  refine 𝒱BI.nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible cBI _ M
    (hL'.pullback σst) hM left right both ?_ ?_
  · intro n
    obtain ⟨m, rfl⟩ := sl n
    have square := restrict_preimage σst L' inf_le_left inf_le_left l o m
    exact (congrArg both square.symm).trans ((ho ((𝒱B.sectionsOf cB L').r0 m)).trans (by
      erw [he0' m, hiso01_r0]
      exact congrArg (𝒱BI.sectionsOf cBI M).r0 (hl m).symm))
  · intro n
    obtain ⟨m, rfl⟩ := sr n
    have square := restrict_preimage σst L' inf_le_right inf_le_right r o m
    have leg := σ'.toEquiv.eq_symm_apply.mpr (hσ' m)
    exact (congrArg both square.symm).trans ((ho ((𝒱B.sectionsOf cB L').r1 m)).trans (by
      erw [leg, hiso01_r1]
      exact congrArg (𝒱BI.sectionsOf cBI M).r1 (hr m).symm))

end AlgebraicGeometry.Scheme.TwoAffineOpenCover

end
