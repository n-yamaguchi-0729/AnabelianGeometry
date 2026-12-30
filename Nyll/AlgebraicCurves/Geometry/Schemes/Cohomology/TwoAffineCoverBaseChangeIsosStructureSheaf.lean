/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Functoriality.AffinePullbackSections
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech

import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverSectionsOfBaseChangeEquiv
import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineOpenCoverH1BaseChange

/-! # Structure sheaf comparison for a two-chart pullback

The semilinear map of covers already intertwines the two differentials.
Extend that identity to a linear square, then take its kernel and cokernel.
-/

public section

open CategoryTheory CategoryTheory.Limits TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

open AffineBaseChange

theorem exists_baseChangeIsos_structureSheaf
    {R : Type u} [CommRing R] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))
    (A : Type u) [CommRing A] [Algebra R A] :
    ∃ (e0 : (A ⊗[R] (𝒱.cover c).A0) ≃ₐ[A]
          ((𝒱.pullback c A).cover (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A))).A0)
      (e1 : (A ⊗[R] (𝒱.cover c).A1) ≃ₐ[A]
          ((𝒱.pullback c A).cover (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A))).A1)
      (e01 : (A ⊗[R] (𝒱.cover c).A01) ≃ₐ[A]
          ((𝒱.pullback c A).cover (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A))).A01)
      (eH0 : LinearMap.ker ((𝒱.structureSheafSections c).cechDiff.baseChange A) ≃ₗ[A]
          ((𝒱.pullback c A).structureSheafSections
            (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A))).H0)
      (eH1 : ((A ⊗[R] (𝒱.cover c).A01) ⧸ LinearMap.range ((𝒱.structureSheafSections
        c).cechDiff.baseChange A))
          ≃ₗ[A] ((𝒱.pullback c A).structureSheafSections
            (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A))).H1),
      (∀ s, e0 ((1 : A) ⊗ₜ[R] s) = ((pullback.fst c (Scheme.TwoAffineOpenCover.specMap R A)).app
        𝒱.U0).hom s) ∧
      (∀ s, e1 ((1 : A) ⊗ₜ[R] s) = ((pullback.fst c (Scheme.TwoAffineOpenCover.specMap R A)).app
        𝒱.U1).hom s) ∧
      (∀ s, e01 ((1 : A) ⊗ₜ[R] s)
          = ((pullback.fst c (Scheme.TwoAffineOpenCover.specMap R A)).app (𝒱.U0 ⊓ 𝒱.U1)).hom s) ∧
      (∀ x, ((eH0 x : _ × _)) = (e0 (TensorProduct.prodRight R A A _ _ x.val).1,
          e1 (TensorProduct.prodRight R A A _ _ x.val).2)) ∧
      (∀ y, eH1 (Submodule.Quotient.mk y) = Submodule.Quotient.mk (e01 y)) := by
  let d := (𝒱.structureSheafSections c).cechDiff
  let δ := ((𝒱.pullback c A).structureSheafSections (snd c A)).cechDiff
  let := algebraOfHom c 𝒱.U0
  let := algebraOfHom c 𝒱.U1
  let := algebraOfHom c (𝒱.U0 ⊓ 𝒱.U1)
  let := algebraOfHom (snd c A) (fst c A ⁻¹ᵁ 𝒱.U0)
  let := algebraOfHom (snd c A) (fst c A ⁻¹ᵁ 𝒱.U1)
  let := algebraOfHom (snd c A) (fst c A ⁻¹ᵁ (𝒱.U0 ⊓ 𝒱.U1))
  let l := algEquiv c A 𝒱.U0 𝒱.isAffineOpen_U0
  let r := algEquiv c A 𝒱.U1 𝒱.isAffineOpen_U1
  let b := algEquiv c A (𝒱.U0 ⊓ 𝒱.U1) 𝒱.isAffineOpen_inf
  let E := (TensorProduct.prodRight R A A (𝒱.cover c).A0 (𝒱.cover c).A1).trans
    (l.toLinearEquiv.prodCongr r.toLinearEquiv)
  let F := b.toLinearEquiv
  have square : F.toLinearMap ∘ₗ d.baseChange A = δ ∘ₗ E.toLinearMap := by
    apply LinearMap.ext
    apply extension_square d δ E F
    intro x
    unfold F E
    erw [LinearEquiv.trans_apply, TensorProduct.prodRight_tmul, LinearEquiv.prodCongr_apply]
    erw [show b (1 ⊗ₜ[R] d x) = _ from algEquiv_one_tmul c A _ 𝒱.isAffineOpen_inf (d x),
      show l (1 ⊗ₜ[R] x.1) = _ from algEquiv_one_tmul c A _ 𝒱.isAffineOpen_U0 x.1,
      show r (1 ⊗ₜ[R] x.2) = _ from algEquiv_one_tmul c A _ 𝒱.isAffineOpen_U1 x.2]
    have h := (HomOver.baseChange 𝒱 c A).map01_cechDiff x
    rw [baseChange_map01_apply, HomOver.map0_apply, HomOver.map1_apply] at h
    simpa only [HomOver.baseChange, pullback_U0, pullback_U1, Scheme.Hom.appLE_eq_app] using! h
  have hker : (LinearMap.ker (d.baseChange A)).map E.toLinearMap = LinearMap.ker δ := by
    erw [← LinearEquiv.ker_comp F, square, LinearMap.ker_comp,
      Submodule.map_comap_eq_of_surjective E.surjective]
    rfl
  have hran : (LinearMap.range (d.baseChange A)).map F.toLinearMap = LinearMap.range δ := by
    erw [← LinearMap.range_comp, square, LinearEquiv.range_comp]
    rfl
  exact ⟨l, r, b, E.ofSubmodules _ _ hker, Submodule.Quotient.equiv _ _ F hran,
    algEquiv_one_tmul c A _ 𝒱.isAffineOpen_U0, algEquiv_one_tmul c A _ 𝒱.isAffineOpen_U1,
    algEquiv_one_tmul c A _ 𝒱.isAffineOpen_inf, fun _ => rfl, fun _ => rfl⟩

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
