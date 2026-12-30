/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.MarkedPoleNormalizedSectionLinear
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.IntegralMarkedPoleBasis
public import Nyll.SchemeTheory.Morphisms.AppLECongr

/-! # The actual bounded affine functions along successive scalar changes -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- The section comparison over a second scalar algebra gives pullback of
the normalized affine functions on the localized model. It suffices to know
the comparison on the original sections, since their pure tensors generate
the sections on that model. -/
theorem markedPoleSectionFunction_towerBaseChange
    {R A S : Type u} [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra A S]
    {X Xₐ Xₛ : Scheme.{u}} (c : X ⟶ Spec (.of R))
    (cₐ : Xₐ ⟶ Spec (.of A)) (cₛ : Xₛ ⟶ Spec (.of S))
    (fₐ : Xₐ ⟶ X) (fₛ : Xₛ ⟶ X) (f : Xₛ ⟶ Xₐ) (hf : f ≫ fₐ = fₛ)
    {I : X.IdealSheafData} {Iₐ : Xₐ.IdealSheafData} {Iₛ : Xₛ.IdealSheafData}
    (hI : I.IsInvertible) (hIₐ : Iₐ.IsInvertible) (hIₛ : Iₛ.IsInvertible)
    (hₐ : I.comap fₐ = Iₐ) (hₛ : I.comap fₛ = Iₛ) (h : Iₐ.comap f = Iₛ)
    (aₐ : (Scheme.Modules.pullback fₐ).obj I.invModule ≅ Iₐ.invModule)
    (aₛ : (Scheme.Modules.pullback fₛ).obj I.invModule ≅ Iₛ.invModule)
    (haₐ : Scheme.Modules.pullbackUnitHom fₐ I.invModuleSection ≫ aₐ.hom = Iₐ.invModuleSection)
    (haₛ : Scheme.Modules.pullbackUnitHom fₛ I.invModuleSection ≫ aₛ.hom = Iₛ.invModuleSection) :
    let : Module R Γ(I.invModule, ⊤) := moduleSectionsOfHom c I.invModule ⊤
    let : Module A Γ(Iₐ.invModule, ⊤) := moduleSectionsOfHom cₐ Iₐ.invModule ⊤
    let : Module S Γ(Iₛ.invModule, ⊤) := moduleSectionsOfHom cₛ Iₛ.invModule ⊤
    let Uₐ := Iₐ.supportComplement
    let Uₛ := Iₛ.supportComplement
    let : Algebra A Γ(Xₐ, Uₐ) := algebraOfHom cₐ Uₐ
    let : Algebra S Γ(Xₛ, Uₛ) := algebraOfHom cₛ Uₛ
    let g := f.appLE Uₐ Uₛ (markedPoleComplement_baseChange_le f h)
    ∀ (eₐ : A ⊗[R] Γ(I.invModule, ⊤) ≃ₗ[A] Γ(Iₐ.invModule, ⊤))
      (eₛ : S ⊗[A] Γ(Iₐ.invModule, ⊤) ≃ₗ[S] Γ(Iₛ.invModule, ⊤)),
      (∀ (a : A) (m : Γ(I.invModule, ⊤)),
        eₐ (a ⊗ₜ[R] m) = a • aₐ.hom.app ⊤ (Scheme.Modules.pullbackLocalSection fₐ m)) →
      (∀ (s : S) (a : A) (m : Γ(I.invModule, ⊤)),
        eₛ (s ⊗ₜ[A] eₐ (a ⊗ₜ[R] m)) =
          (a • s) • aₛ.hom.app ⊤ (Scheme.Modules.pullbackLocalSection fₛ m)) →
      (∀ a : A, g (algebraMap A Γ(Xₐ, Uₐ) a) = algebraMap S Γ(Xₛ, Uₛ) (algebraMap A S a)) →
      ∀ m : Γ(Iₐ.invModule, ⊤),
        markedPoleSectionFunction Iₛ hIₛ (eₛ ((1 : S) ⊗ₜ[A] m)) =
          g (markedPoleSectionFunction Iₐ hIₐ m) := by
  intro mR mA mS Uₐ Uₛ algA algS g eₐ eₛ heₐ heₛ hg
  let U := I.supportComplement
  let gₐ := fₐ.appLE U Uₐ (markedPoleComplement_baseChange_le fₐ hₐ)
  let gₛ := fₛ.appLE U Uₛ (markedPoleComplement_baseChange_le fₛ hₛ)
  have hComp : gₐ ≫ g = gₛ := by
    exact (Scheme.Hom.appLE_comp_appLE f fₐ U Uₐ Uₛ
      (markedPoleComplement_baseChange_le fₐ hₐ) (markedPoleComplement_baseChange_le f h)).trans
      (Scheme.Hom.appLE_congr_hom hf U Uₛ _ (markedPoleComplement_baseChange_le fₛ hₛ))
  let normA := markedPoleSectionLinear cₐ Iₐ hIₐ
  let normS := markedPoleSectionLinear cₛ Iₛ hIₛ
  intro m
  change normS (eₛ ((1 : S) ⊗ₜ[A] m)) = g (normA m)
  obtain ⟨z, rfl⟩ := eₐ.surjective m
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
  | tmul a x =>
    have hFunctor := congrArg (fun k : Γ(X, U) ⟶ Γ(Xₛ, Uₛ) =>
      k (markedPoleSectionFunction I hI x)) hComp
    have hNormA : normA (eₐ (a ⊗ₜ[R] x)) = a • gₐ (markedPoleSectionFunction I hI x) := by
      rw [heₐ, map_smul]
      exact congrArg (fun z : Γ(Xₐ, Uₐ) => a • z)
        (markedPoleSectionFunction_baseChange fₐ hI hIₐ hₐ aₐ haₐ x)
    have hNormS : normS (eₛ ((1 : S) ⊗ₜ[A] eₐ (a ⊗ₜ[R] x))) =
        (algebraMap A S a) • gₛ (markedPoleSectionFunction I hI x) := by
      rw [heₛ, map_smul, Algebra.smul_def a (1 : S), mul_one]
      exact congrArg (fun z : Γ(Xₛ, Uₛ) => (algebraMap A S a) • z)
        (markedPoleSectionFunction_baseChange fₛ hI hIₛ hₛ aₛ haₛ x)
    rw [hNormA, hNormS]
    change (algebraMap A S a) • gₛ (markedPoleSectionFunction I hI x) =
      g (a • gₐ (markedPoleSectionFunction I hI x))
    simp only [Algebra.smul_def, map_mul, hg]
    exact congrArg (fun u : Γ(Xₛ, Uₛ) => algebraMap S Γ(Xₛ, Uₛ) (algebraMap A S a) * u)
      hFunctor.symm

end AnabelianGeometry.WeightFiltration
