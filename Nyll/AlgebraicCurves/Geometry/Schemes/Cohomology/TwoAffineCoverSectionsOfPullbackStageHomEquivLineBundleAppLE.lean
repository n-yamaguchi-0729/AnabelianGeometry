/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.StageHom
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverStageBaseChangeIsosStructureSheaf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverStageSectionsOfBaseChangeEquiv

import StacksFrontier.AlgebraicGeometry.PullbackSections.Affine

/-! # Pulling a line-bundle transition to a new stage

A frame on an affine chart pulls back along any map from another affine
chart. Its coordinate is given by the restricted section map. Evaluating
both restrictions on the original frames determines the new transition.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

open scoped ChangeOfRings in
private theorem coordinates {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (P : ModuleCat.{u} A) (Q : ModuleCat.{u} B)
    (e : (ModuleCat.extendScalars f).obj P ≅ Q) (g : P → Q)
    (h : ∀ x : P, e.hom ((1 : B) ⊗ₜ[A, f] x) = g x) :
    let := f.toAlgebra
    ∃ E : B ⊗[A] P ≃ₗ[B] Q, ∀ x : P, E (1 ⊗ₜ[A] x) = g x :=
  ⟨e.toLinearEquiv, h⟩

private theorem pull_coordinate
    {X Y : Scheme.{u}} (f : Y ⟶ X) {L : X.Modules} [L.IsQuasicoherent]
    {U : X.Opens} {V : Y.Opens} (a : IsAffineOpen U) (b : IsAffineOpen V)
    (h : V ≤ f ⁻¹ᵁ U) (e : Γ(L, U) ≃ₗ[Γ(X, U)] Γ(X, U)) :
    ∃ d : Γ((Scheme.Modules.pullback f).obj L, V) ≃ₗ[Γ(Y, V)] Γ(Y, V),
      ∀ m, d (Scheme.Modules.pullbackSection f L U V h m) = (f.appLE U V h).hom (e m) := by
  let := (f.appLE U V h).hom.toAlgebra
  obtain ⟨E, unit⟩ : ∃ E : Γ(Y, V) ⊗[Γ(X, U)] Γ(L, U) ≃ₗ[Γ(Y, V)]
      Γ((Scheme.Modules.pullback f).obj L, V),
      ∀ m : Γ(L, U), E (1 ⊗ₜ[Γ(X, U)] m) = Scheme.Modules.pullbackSection f L U V h m :=
    coordinates (f.appLE U V h).hom _ _ (affinePullbackSectionsBaseChangeIso f L a b h)
      (Scheme.Modules.pullbackSection f L U V h)
      (affinePullbackSectionsBaseChangeIso_one_tmul f L a b h)
  let coeff := LinearEquiv.baseChange Γ(X, U) Γ(Y, V) _ _ e
  refine ⟨(E.symm.trans coeff).trans (AlgebraTensorModule.rid Γ(X, U) Γ(Y, V) Γ(Y, V)),
    fun m => ?_⟩
  erw [← unit m, LinearEquiv.trans_apply, LinearEquiv.trans_apply, E.symm_apply_apply]
  change e m • (1 : Γ(Y, V)) = _
  exact (Algebra.smul_def (e m) (1 : Γ(Y, V))).trans (mul_one _)

private theorem frame_restriction
    {A B P Q : Type u} [CommRing A] [CommRing B] [AddCommGroup P] [Module A P]
    [AddCommGroup Q] [Module B Q] (e : P ≃ₗ[A] A) (d : Q ≃ₗ[B] B)
    (ρ : A →+* B) (r : P → Q) (linear : ∀ s m, r (s • m) = ρ s • r m)
    (m : P) (frame : e m = 1) (v : P) :
    d (r v) = d (r m) * ρ (e v) := by
  have coord : e v • m = v := e.injective (by rw [map_smul, frame, smul_eq_mul, mul_one])
  exact (congrArg (fun x => d (r x)) coord.symm).trans (by
    rw [linear, map_smul, smul_eq_mul, mul_comm])

theorem exists_sectionsOf_pullback_stageHom_equiv_lineBundle_appLE
    {R : Type u} [CommRing R] {C : Scheme.{u}} (𝒱 : C.TwoAffineOpenCover) (c : C ⟶ Spec (.of R))
    (A₀ A' : Type u) [CommRing A₀] [CommRing A'] [Algebra R A₀] [Algebra R A'] [Algebra A₀ A']
      [IsScalarTower R A₀ A']
    (L : (Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A₀)).Modules)
    (hL : Scheme.Modules.IsInvertible L)
    (t : ((𝒱.pullback c A₀).cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R
      A₀))).A01ˣ)
    (e0 : ((𝒱.pullback c A₀).sectionsOf (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R
      A₀)) L).M0
      ≃ₗ[((𝒱.pullback c A₀).cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R
        A₀))).A0]
      ((𝒱.pullback c A₀).cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A₀))).A0)
    (e1 : ((𝒱.pullback c A₀).sectionsOf (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R
      A₀)) L).M1
      ≃ₗ[((𝒱.pullback c A₀).cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R
        A₀))).A1]
      ((𝒱.pullback c A₀).cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A₀))).A1)
    (e01 : ((𝒱.pullback c A₀).sectionsOf (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap
      R A₀)) L).M01
      ≃ₗ[((𝒱.pullback c A₀).cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R
        A₀))).A01]
      ((𝒱.pullback c A₀).cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R
        A₀))).A01)
    (he0 : ∀ x, e01 (((𝒱.pullback c A₀).sectionsOf (Limits.pullback.snd c
        (Scheme.TwoAffineOpenCover.specMap R A₀)) L).r0 x) =
      ((𝒱.pullback c A₀).cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A₀))).ρ0
        (e0 x))
    (he1 : ∀ y, e01 (((𝒱.pullback c A₀).sectionsOf (Limits.pullback.snd c
        (Scheme.TwoAffineOpenCover.specMap R A₀)) L).r1 y) =
      (t : ((𝒱.pullback c A₀).cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R
        A₀))).A01) *
        ((𝒱.pullback c A₀).cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R
          A₀))).ρ1 (e1 y)) :
    ∃ (e0' : ((𝒱.pullback c A').sectionsOf (Limits.pullback.snd c
      (Scheme.TwoAffineOpenCover.specMap R A'))
          ((Scheme.Modules.pullback (RelPicard.baseChangeSnd c
            (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀ A')))).obj L)).M0
        ≃ₗ[((𝒱.pullback c A').cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R
          A'))).A0]
        ((𝒱.pullback c A').cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R
          A'))).A0)
      (e1' : ((𝒱.pullback c A').sectionsOf (Limits.pullback.snd c
        (Scheme.TwoAffineOpenCover.specMap R A'))
          ((Scheme.Modules.pullback (RelPicard.baseChangeSnd c
            (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀ A')))).obj L)).M1
        ≃ₗ[((𝒱.pullback c A').cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R
          A'))).A1]
        ((𝒱.pullback c A').cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R
          A'))).A1)
      (e01' : ((𝒱.pullback c A').sectionsOf (Limits.pullback.snd c
        (Scheme.TwoAffineOpenCover.specMap R A'))
          ((Scheme.Modules.pullback (RelPicard.baseChangeSnd c
            (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀ A')))).obj L)).M01
        ≃ₗ[((𝒱.pullback c A').cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R
          A'))).A01]
        ((𝒱.pullback c A').cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R
          A'))).A01),
      (∀ x, e01' (((𝒱.pullback c A').sectionsOf (Limits.pullback.snd c
        (Scheme.TwoAffineOpenCover.specMap R A'))
          ((Scheme.Modules.pullback (RelPicard.baseChangeSnd c
            (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀ A')))).obj L)).r0 x) =
        ((𝒱.pullback c A').cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R
          A'))).ρ0 (e0' x)) ∧
      (∀ y, e01' (((𝒱.pullback c A').sectionsOf (Limits.pullback.snd c
        (Scheme.TwoAffineOpenCover.specMap R A'))
          ((Scheme.Modules.pullback (RelPicard.baseChangeSnd c
            (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀ A')))).obj L)).r1 y) =
        (show ((𝒱.pullback c A').cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R
          A'))).A01 from
          ((RelPicard.baseChangeSnd c (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀
            A'))).appLE
            ((𝒱.pullback c A₀).U0 ⊓ (𝒱.pullback c A₀).U1) ((𝒱.pullback c A').U0 ⊓ (𝒱.pullback c
              A').U1)
            (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_inf 𝒱 c
              (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀ A'))).ge).hom
          (t : ((𝒱.pullback c A₀).cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R
            A₀))).A01)) *
        ((𝒱.pullback c A').cover (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R
          A'))).ρ1 (e1' y)) := by
  let ψ := RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R A₀ A')
  let f := RelPicard.baseChangeSnd c ψ
  let U := 𝒱.pullback c A₀
  let V := 𝒱.pullback c A'
  let C' := V.cover (Limits.pullback.snd c (specMap R A'))
  let S := U.sectionsOf (Limits.pullback.snd c (specMap R A₀)) L
  let T := V.sectionsOf (Limits.pullback.snd c (specMap R A')) ((Scheme.Modules.pullback f).obj L)
  have : L.IsQuasicoherent := L.isQuasicoherent_of_locallyTrivial hL.exists_trivialization
  have l := baseChangeSnd_preimage_U0 𝒱 c ψ
  have r := baseChangeSnd_preimage_U1 𝒱 c ψ
  have o := baseChangeSnd_preimage_inf 𝒱 c ψ
  obtain ⟨left, hl⟩ := pull_coordinate f (L := L) U.isAffineOpen_U0 V.isAffineOpen_U0 l.ge e0
  obtain ⟨right, hr⟩ := pull_coordinate f (L := L) U.isAffineOpen_U1 V.isAffineOpen_U1 r.ge e1
  obtain ⟨both, ho⟩ := pull_coordinate f (L := L) U.isAffineOpen_inf V.isAffineOpen_inf o.ge e01
  refine ⟨left, right, both, fun x => ?_, fun y => ?_⟩
  · let m := Scheme.Modules.pullbackSection f L U.U0 V.U0 l.ge (e0.symm 1)
    have frame : left m = 1 := (hl _).trans (by erw [e0.apply_symm_apply, map_one])
    have coeff : both (T.r0 m) = 1 :=
      (congrArg both (restrict_preimage f L inf_le_left inf_le_left l o (e0.symm 1)).symm).trans
        ((ho (S.r0 (e0.symm 1))).trans (by erw [he0, e0.apply_symm_apply, map_one, map_one]))
    exact (frame_restriction left both C'.ρ0.toRingHom T.r0 T.r0_smul m frame x).trans
      ((congrArg (· * C'.ρ0 (left x)) coeff).trans (one_mul _))
  · let m := Scheme.Modules.pullbackSection f L U.U1 V.U1 r.ge (e1.symm 1)
    have frame : right m = 1 := (hr _).trans (by erw [e1.apply_symm_apply, map_one])
    have coeff : both (T.r1 m) = (f.appLE _ _ o.ge).hom t.val :=
      (congrArg both (restrict_preimage f L inf_le_right inf_le_right r o (e1.symm 1)).symm).trans
        ((ho (S.r1 (e1.symm 1))).trans (by erw [he1, e1.apply_symm_apply, map_one, mul_one]))
    exact (frame_restriction right both C'.ρ1.toRingHom T.r1 T.r1_smul m frame y).trans
      (congrArg (· * C'.ρ1 (right y)) coeff)

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
