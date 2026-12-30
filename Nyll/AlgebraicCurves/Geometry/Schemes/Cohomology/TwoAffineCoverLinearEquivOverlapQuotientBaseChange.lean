/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Util.WithWeakNamespace
public import Mathlib.Algebra.Ring.CompTypeclasses
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverSectionsOfOverlapLinearEquivBaseChange

/-! # Reducing a lifted chart on its intersection

Conjugate the restriction by the two quotient identifications. Compatible
scalar actions identify the resulting tensor product with the one in the
Stacks restriction theorem. This argument works for either inclusion.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct
open TensorProduct.AlgebraTensorModule (cancelBaseChange)

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

private theorem quotient_chart {A B U V : Type u} [CommRing A] [CommRing B]
    [CommRing U] [CommRing V] [Algebra A B] [Algebra U V]
    (I : Ideal A) (J : Ideal B) (α : A ⧸ I ≃+* U) (β : B ⧸ J ≃+* V)
    (square : ∀ a, β (Ideal.Quotient.mk J (algebraMap A B a)) =
      algebraMap U V (α (Ideal.Quotient.mk I a)))
    {P M N : Type u} [AddCommGroup P] [Module A P] [AddCommGroup M] [Module U M]
    [AddCommGroup N] [Module V N] (res : V ⊗[U] M ≃ₗ[V] N) :
    let := Module.compHom M α.toRingHom
    let := Module.compHom N β.toRingHom
    ∀ lift : (A ⧸ I) ⊗[A] P ≃ₗ[A ⧸ I] M,
      ∃ e : (B ⧸ J) ⊗[B] (B ⊗[A] P) ≃ₗ[B ⧸ J] N, ∀ p : P,
        e (1 ⊗ₜ[B] (1 ⊗ₜ[A] p)) = res (1 ⊗ₜ[U] lift (1 ⊗ₜ[A] p)) := by
  intro reducedM reducedN lift
  let g := (algebraMap U V).comp α.toRingHom
  let : Algebra (A ⧸ I) V := g.toAlgebra
  let : Algebra (B ⧸ J) V := β.toRingHom.toAlgebra
  let : Algebra (A ⧸ I) (B ⧸ J) := (β.symm.toRingHom.comp g).toAlgebra
  have : IsScalarTower A (A ⧸ I) (B ⧸ J) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      apply β.injective
      exact (square a).trans (β.apply_symm_apply _).symm
  have : IsScalarTower (A ⧸ I) (B ⧸ J) V :=
    IsScalarTower.of_algebraMap_eq fun a => (β.apply_symm_apply (g a)).symm
  have : IsScalarTower (B ⧸ J) V N := IsScalarTower.of_compHom (B ⧸ J) V N
  have : CompatibleSMul U (A ⧸ I) V M :=
    ⟨fun a v m => by
      change (algebraMap U V (α a) * v) ⊗ₜ[U] m = v ⊗ₜ[U] (α a • m)
      rw [← Algebra.smul_def, TensorProduct.smul_tmul]⟩
  have : CompatibleSMul (A ⧸ I) U V M := by
    constructor
    intro u v m
    obtain ⟨a, rfl⟩ := α.surjective u
    rw [Algebra.smul_def]
    exact (congrArg (fun w => w ⊗ₜ[A ⧸ I] m) (Algebra.smul_def a v).symm).trans
      (TensorProduct.smul_tmul (R := A ⧸ I) a v m)
  let changeLeft := LinearEquiv.ofBijective (Algebra.linearMap (B ⧸ J) V)
    (show Function.Bijective (Algebra.linearMap (B ⧸ J) V) from β.bijective)
  let extend := AlgebraTensorModule.congr changeLeft (LinearEquiv.refl (A ⧸ I) M)
  let balance := TensorProduct.equivOfCompatibleSMul U (A ⧸ I) (B ⧸ J) V M
  let compare := (extend.trans balance).trans (res.restrictScalars (B ⧸ J))
  have on_unit (m : M) : compare (1 ⊗ₜ[A ⧸ I] m) = res (1 ⊗ₜ[U] m) := by
    change res (β 1 ⊗ₜ[U] m) = _
    rw [map_one]
  let viaB := cancelBaseChange A B (B ⧸ J) (B ⧸ J) P
  let viaI := cancelBaseChange A (A ⧸ I) (B ⧸ J) (B ⧸ J) P
  let lifted := LinearEquiv.baseChange (A ⧸ I) (B ⧸ J) _ _ lift
  refine ⟨((viaB.trans viaI.symm).trans lifted).trans compare, fun p => ?_⟩
  simp only [viaB, viaI, lifted, LinearEquiv.trans_apply, AlgebraTensorModule.cancelBaseChange_tmul,
    one_smul, AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearEquiv.baseChange_tmul, on_unit]

theorem exists_linearEquiv_overlap_quotient_baseChange_of_lift_of_compat
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (𝒱 : C.TwoAffineOpenCover)
    {B : Type u} [CommRing B] [Algebra R B] (I : Ideal B)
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
      (P0' : Type u) [AddCommGroup P0'] [Module A0B P0'] [Module.Projective A0B P0']
      (P1' : Type u) [AddCommGroup P1'] [Module A1B P1'] [Module.Projective A1B P1'],
      let : Module (A0B ⧸ J0) P0 := Module.compHom P0 φ0.toRingHom
      let : Module (A1B ⧸ J1) P1 := Module.compHom P1 φ1.toRingHom
      ∀ (iso0 : (A0B ⧸ J0) ⊗[A0B] P0' ≃ₗ[A0B ⧸ J0] P0)
        (iso1 : (A1B ⧸ J1) ⊗[A1B] P1' ≃ₗ[A1B ⧸ J1] P1),
      let : Algebra A0B A01B := (𝒱B.cover cB).ρ0.toRingHom.toAlgebra
      let : Algebra A1B A01B := (𝒱B.cover cB).ρ1.toRingHom.toAlgebra
      let : Module (A01B ⧸ J01) (𝒱BI.sectionsOf cBI M).M01 := Module.compHom _ φ01.toRingHom
      ∃ (iso01₀ : (A01B ⧸ J01) ⊗[A01B] (A01B ⊗[A0B] P0') ≃ₗ[A01B ⧸ J01] (𝒱BI.sectionsOf cBI M).M01)
        (iso01₁ : (A01B ⧸ J01) ⊗[A01B] (A01B ⊗[A1B] P1') ≃ₗ[A01B ⧸ J01] (𝒱BI.sectionsOf cBI M).M01),
        (∀ p : P0', iso01₀ ((1 : A01B ⧸ J01) ⊗ₜ[A01B] ((1 : A01B) ⊗ₜ[A0B] p)) =
              (𝒱BI.sectionsOf cBI M).r0 (iso0 ((1 : A0B ⧸ J0) ⊗ₜ[A0B] p))) ∧
        (∀ p : P1', iso01₁ ((1 : A01B ⧸ J01) ⊗ₜ[A01B] ((1 : A01B) ⊗ₜ[A1B] p)) =
              (𝒱BI.sectionsOf cBI M).r1 (iso1 ((1 : A1B ⧸ J1) ⊗ₜ[A1B] p))) := by
  intro 𝒱B cB 𝒱BI cBI A0B A1B A01B P0 P1 φ0 φ1 φ01 hφρ0 hφρ1
    P0' _ _ _ P1' _ _ _ instM0 instM1 iso0 iso1 instAlg0 instAlg1 quotientModule01
  let := (𝒱BI.cover cBI).ρ0.toRingHom.toAlgebra
  let := (𝒱BI.cover cBI).ρ1.toRingHom.toAlgebra
  obtain ⟨left, right, hl, hr⟩ :=
    𝒱BI.exists_sectionsOf_overlap_linearEquiv_baseChange_of_isInvertible cBI M hM
  obtain ⟨e, he⟩ := quotient_chart J0 J01 φ0 φ01 hφρ0 left iso0
  obtain ⟨f, hf⟩ := quotient_chart J1 J01 φ1 φ01 hφρ1 right iso1
  exact ⟨e, f, fun p => (he p).trans (hl _), fun p => (hf p).trans (hr _)⟩

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
