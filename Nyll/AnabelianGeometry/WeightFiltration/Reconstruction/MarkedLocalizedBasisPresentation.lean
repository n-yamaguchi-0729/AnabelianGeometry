/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedCoefficientGenericSpan
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.FinitePresentation

/-! # Affine presentations by the original bounded-pole family -/

public section

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- The literal elements of a bounded-pole family that generate the generic
chart present the localized chart. The presentation uses finite equations
over the same localized coefficient ring. -/
theorem exists_localizedPresentation_of_genericAevalSurjective
    {R K A : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing A] [Algebra R A] [Module.Flat R A] [Algebra.FiniteType R A]
    {n : ℕ} (a : Fin n → A)
    (h : Function.Surjective
      (aeval (Algebra.TensorProduct.includeRight ∘ a) : MvPolynomial (Fin n) K →ₐ[K] K ⊗[R] A)) :
    ∃ r : R, r ≠ 0 ∧
      let S := Localization.Away r
      let aS := Algebra.TensorProduct.includeRight (R := R) (A := S) (B := A) ∘ a
      let f : MvPolynomial (Fin n) S →ₐ[S] S ⊗[R] A := aeval aS
      ∃ relations : Finset (MvPolynomial (Fin n) S),
        Function.Surjective f ∧ RingHom.ker f.toRingHom = Ideal.span (↑relations) := by
  obtain ⟨m, e, he⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType R A)
  let b : Fin m → A := e ∘ X
  have hb : Function.Surjective (aeval b : MvPolynomial (Fin m) R →ₐ[R] A) :=
    (aeval_unique e) ▸ he
  let g : A →ₐ[R] K ⊗[R] A := Algebra.TensorProduct.includeRight
  have hg : Function.Injective g :=
    Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R K)
  obtain ⟨r, hr, hrGen⟩ := exists_denominator_for_aeval_surjectivity a b hb g hg h
  let S := Localization.Away r
  let gS : A →ₐ[R] S ⊗[R] A := Algebra.TensorProduct.includeRight
  let f : MvPolynomial (Fin n) S →ₐ[S] S ⊗[R] A := aeval (gS ∘ a)
  have hGen : Algebra.adjoin S (Set.range gS) = ⊤ := by
    have h := Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := S)
      (Set.univ : Set A) (Algebra.adjoin_univ R A)
    rw [Set.image_univ] at h
    exact h
  have hSurj : Function.Surjective f := hrGen S (S ⊗[R] A)
    (IsLocalization.Away.algebraMap_isUnit (S := S) r) gS hGen
  let : IsNoetherianRing S :=
    IsLocalization.isNoetherianRing (Submonoid.powers r) S inferInstance
  obtain ⟨relations, hRelations⟩ := (RingHom.ker f.toRingHom).fg_of_isNoetherianRing
  exact ⟨r, hr, relations, hSurj, hRelations.symm⟩

end AnabelianGeometry.WeightFiltration
