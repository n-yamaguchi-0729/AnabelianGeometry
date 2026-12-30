module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.FiniteField.CompactificationH1
public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryCharacterTransport
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PrimeToCharInertiaKernel
public import Nyll.EtaleFundamentalGroups.Cohomology.GroupCharacterTransport

/-! # Primary compactification kernels and actual boundary cohomology -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open CategoryTheory.PreGaloisCategory EtaleCohomology.Classical
open EtaleFundamentalGroups.Cohomology ProCGroups ProCGroups.Abelian
open AnabelianGeometry.WeightFiltration
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

universe u

/-- Evaluation on the primary quotient retains the value of the original
rational cohomology character on every geometric representative. -/
theorem rationalH1_primaryEvaluation_apply_mk
    {X : Scheme.{u}} [ConnectedSpace X] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ X) (ℓ : ℕ) [Fact ℓ.Prime]
    (x : π₁ᵉᵗ(xi)) (a : rationalEllAdicCohomology ℓ X 1) :
    primaryCharacterEvaluation ℓ (AbelianProPQuotient.mk ℓ (π₁ᵉᵗ(xi)) x)
      (rationalEllAdicH1TensorCharacterEquiv xi ℓ a) =
        ((rationalEllAdicH1CharacterEquiv xi ℓ a).toMul x).toAdd := by
  let ev : rationalPadicCharacters xi ℓ →ₗ[ℚ_[ℓ]] ℚ_[ℓ] :=
    { toFun := fun χ => (χ.toMul x).toAdd
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let z := AbelianProPQuotient.mk ℓ (π₁ᵉᵗ(xi)) x
  have h : primaryCharacterEvaluation ℓ z =
      ev.comp (rationalCharacterTensorEquiv xi ℓ).toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro t χ
    change primaryCharacterEvaluation ℓ z (t ⊗ₜ[ℤ_[ℓ]] χ) =
      ((rationalCharacterTensorEquiv xi ℓ (t ⊗ₜ[ℤ_[ℓ]] χ)).toMul x).toAdd
    rw [primaryCharacterEvaluation_tmul, AbelianProPQuotient.liftPadic_apply_mk,
      rationalCharacterTensorEquiv_tmul]
    rfl
  exact LinearMap.congr_fun h (rationalEllAdicH1TensorCharacterEquiv xi ℓ a)

/-- The image of the actual compactification cohomology is the annihilator
of its original primary geometric kernel. -/
theorem rationalCompactificationRange_iff_primaryEvaluation
    {X C : Scheme.{u}} [IsIntegral X] [ConnectedSpace X]
    [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian C]
    (j : X ⟶ C) [IsOpenImmersion j] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ X) (ℓ : ℕ) [Fact ℓ.Prime]
    (a : rationalEllAdicCohomology ℓ X 1) :
    a ∈ LinearMap.range (rationalEllAdicCohomologyPullback ℓ j 1) ↔
      ∀ z ∈ (AbelianProPQuotient.map ℓ (fundamentalGroupHom j xi)).toMonoidHom.ker,
        primaryCharacterEvaluation ℓ z (rationalEllAdicH1TensorCharacterEquiv xi ℓ a) = 0 := by
  change (∃ b, rationalEllAdicCohomologyPullback ℓ j 1 b = a) ↔ _
  rw [AnabelianGeometry.FiniteField.rationalH1_exists_compactificationPullback_iff_ker_le
    j xi ℓ a]
  let f := fundamentalGroupHom j xi
  have hf := fundamentalGroupHom_surjective_of_isOpenImmersion j xi
  rw [AbelianProPQuotient.ker_map_of_surjective ℓ f hf]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    exact (rationalH1_primaryEvaluation_apply_mk xi ℓ x a).trans
      (congrArg Multiplicative.toAdd (h hx))
  · intro h x hx
    have hv := h (AbelianProPQuotient.mk ℓ _ x) ⟨x, hx, rfl⟩
    exact Multiplicative.toAdd.injective
      ((rationalH1_primaryEvaluation_apply_mk xi ℓ x a).symm.trans hv)

/-- An equivalence of the original primary geometric groups preserving the
compactification kernels and pointed deck pullbacks transports actual rational
H¹, its proper part and its deck operators. -/
theorem exists_rationalH1Equiv_of_primaryDeckComparison
    {X Y C D : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [ConnectedSpace X] [ConnectedSpace Y]
    [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian C]
    [IsIntegral D] [IsNormalIntegral D] [IsLocallyNoetherian D]
    (jX : X ⟶ C) [IsOpenImmersion jX] (jY : Y ⟶ D) [IsOpenImmersion jY]
    {Ω Λ : Type u} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    (xi : Spec (.of Ω) ⟶ X) (eta : Spec (.of Λ) ⟶ Y)
    (ℓ : ℕ) [Fact ℓ.Prime]
    (dX : X ⟶ X) (dY : Y ⟶ Y)
    (tX : FiniteEtale.pullback dX ⋙ fiber xi ≅ fiber xi)
    (tY : FiniteEtale.pullback dY ⋙ fiber eta ≅ fiber eta)
    (e : AbelianProPQuotient ℓ (π₁ᵉᵗ(xi)) ≃ₜ* AbelianProPQuotient ℓ (π₁ᵉᵗ(eta)))
    (hkernel : ((AbelianProPQuotient.map ℓ (fundamentalGroupHom jX xi)).toMonoidHom.ker).map
      e.toMonoidHom = (AbelianProPQuotient.map ℓ (fundamentalGroupHom jY eta)).toMonoidHom.ker)
    (hdeck : ∀ a,
      e (AbelianProPQuotient.map ℓ (autHomOfCompIso (FiniteEtale.pullback dX) tX) a) =
        AbelianProPQuotient.map ℓ (autHomOfCompIso (FiniteEtale.pullback dY) tY) (e a)) :
    ∃ E : rationalEllAdicCohomology ℓ X 1 ≃ₗ[ℚ_[ℓ]] rationalEllAdicCohomology ℓ Y 1,
      (∀ a, a ∈ LinearMap.range (rationalEllAdicCohomologyPullback ℓ jX 1) ↔
        E a ∈ LinearMap.range (rationalEllAdicCohomologyPullback ℓ jY 1)) ∧
      (∀ a, E (rationalEllAdicCohomologyPullback ℓ dX 1 a) =
        rationalEllAdicCohomologyPullback ℓ dY 1 (E a)) := by
  let I := rationalEllAdicH1TensorCharacterEquiv xi ℓ
  let J := rationalEllAdicH1TensorCharacterEquiv eta ℓ
  let R := (primaryPadicCharacterEquiv ℓ e.symm).baseChange ℤ_[ℓ] ℚ_[ℓ] _ _
  let E := (I.trans R).trans J.symm
  have hE (a : rationalEllAdicCohomology ℓ X 1) : J (E a) = R (I a) :=
    J.apply_symm_apply _
  refine ⟨E, ?_, ?_⟩
  · intro a
    rw [rationalCompactificationRange_iff_primaryEvaluation jX xi ℓ a,
      rationalCompactificationRange_iff_primaryEvaluation jY eta ℓ (E a)]
    have hEval (z : AbelianProPQuotient ℓ (π₁ᵉᵗ(eta))) :
        primaryCharacterEvaluation ℓ z (J (E a)) =
          primaryCharacterEvaluation ℓ (e.symm z) (I a) := by
      rw [hE]
      exact LinearMap.congr_fun (primaryCharacterEvaluation_transport ℓ e.symm z) (I a)
    constructor
    · intro h y hy
      rw [← hkernel] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have heval := congrArg (fun z => primaryCharacterEvaluation ℓ z (I a))
        (e.symm_apply_apply x)
      exact (hEval (e x)).trans (heval.trans (h x hx))
    · intro h x hx
      have hy : e x ∈ (AbelianProPQuotient.map ℓ
          (fundamentalGroupHom jY eta)).toMonoidHom.ker := by
        rw [← hkernel]
        exact ⟨x, hx, rfl⟩
      have hh := h (e x) hy
      have heval := congrArg (fun z => primaryCharacterEvaluation ℓ z (I a))
        (e.symm_apply_apply x)
      exact heval.symm.trans ((hEval (e x)).symm.trans hh)
  · let f := autHomOfCompIso (FiniteEtale.pullback dX) tX
    let g := autHomOfCompIso (FiniteEtale.pullback dY) tY
    have he (z : AbelianProPQuotient ℓ (π₁ᵉᵗ(eta))) :
        e.symm (AbelianProPQuotient.map ℓ g z) =
          AbelianProPQuotient.map ℓ f (e.symm z) := by
      apply e.injective
      rw [e.apply_symm_apply]
      have h := hdeck (e.symm z)
      rw [e.apply_symm_apply] at h
      exact h.symm
    let fQ := (padicCharacterPullback ℓ f).baseChange ℚ_[ℓ]
    let gQ := (padicCharacterPullback ℓ g).baseChange ℚ_[ℓ]
    have hR (z) : R (fQ z) = gQ (R z) := by
      have hh := primaryPadicCharacterEquiv_naturality ℓ e.symm g f he
      have hr : R.toLinearMap.comp fQ = gQ.comp R.toLinearMap := by
        apply TensorProduct.AlgebraTensorModule.ext
        intro t χ
        exact congrArg (fun ψ => t ⊗ₜ[ℤ_[ℓ]] ψ) (LinearMap.congr_fun hh χ)
      exact LinearMap.congr_fun hr z
    have hX (a : rationalEllAdicCohomology ℓ X 1) :
        I (rationalEllAdicCohomologyPullback ℓ dX 1 a) = fQ (I a) :=
      LinearMap.congr_fun (rationalEllAdicH1TensorCharacter_pointedPullback dX xi xi tX ℓ) a
    have hY (a : rationalEllAdicCohomology ℓ Y 1) :
        J (rationalEllAdicCohomologyPullback ℓ dY 1 a) = gQ (J a) :=
      LinearMap.congr_fun (rationalEllAdicH1TensorCharacter_pointedPullback dY eta eta tY ℓ) a
    intro a
    apply J.injective
    exact (hE _).trans ((congrArg R (hX a)).trans ((hR (I a)).trans
      ((congrArg gQ (hE a)).symm.trans (hY (E a)).symm)))

end AnabelianGeometry.WeightFiltration
