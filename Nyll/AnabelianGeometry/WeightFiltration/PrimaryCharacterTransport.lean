/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.MixedPadicCharacters
public import Nyll.EtaleCohomology.Frobenius.ScalarPowerRanges
public import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Transport of rational characters of primary abelian quotients

An equivalence of the original primary quotients transports characters and
their evaluations, together with the annihilator of a Frobenius core.
-/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.Abelian
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

section PrimaryCharacters

universe v w

variable (p : ℕ) [Fact p.Prime]
  {A : Type v} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
  {B : Type w} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B]

/-- An equivalence on the actual primary groups transports the original
integral characters contravariantly, with their pointwise scalar structures. -/
def primaryPadicCharacterEquiv (e : AbelianProPQuotient p A ≃ₜ* AbelianProPQuotient p B) :
    let _moduleA := padicCharacterModule p A
    let _moduleB := padicCharacterModule p B
    Additive (B →ₜ* Multiplicative ℤ_[p]) ≃ₗ[ℤ_[p]]
      Additive (A →ₜ* Multiplicative ℤ_[p]) := by
  intro _moduleA _moduleB
  refine
    { toFun := fun χ => Additive.ofMul ((AbelianProPQuotient.liftPadic p χ.toMul).comp
        ((ContinuousMonoidHom.toContinuousMonoidHom e).comp (AbelianProPQuotient.mk p A)))
      invFun := fun χ => Additive.ofMul ((AbelianProPQuotient.liftPadic p χ.toMul).comp
        ((ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp (AbelianProPQuotient.mk p B)))
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_
      map_smul' := ?_ }
  · intro χ ψ
    apply ContinuousMonoidHom.ext
    intro a
    obtain ⟨b, hb⟩ := AbelianProPQuotient.surjective_mk p B (e (AbelianProPQuotient.mk p A a))
    change AbelianProPQuotient.liftPadic p (χ + ψ).toMul (e (AbelianProPQuotient.mk p A a)) =
      AbelianProPQuotient.liftPadic p χ.toMul (e (AbelianProPQuotient.mk p A a)) *
        AbelianProPQuotient.liftPadic p ψ.toMul (e (AbelianProPQuotient.mk p A a))
    rw [← hb, AbelianProPQuotient.liftPadic_apply_mk, AbelianProPQuotient.liftPadic_apply_mk,
      AbelianProPQuotient.liftPadic_apply_mk]; rfl
  · intro t χ
    apply ContinuousMonoidHom.ext
    intro a
    obtain ⟨b, hb⟩ := AbelianProPQuotient.surjective_mk p B (e (AbelianProPQuotient.mk p A a))
    change AbelianProPQuotient.liftPadic p (t • χ).toMul (e (AbelianProPQuotient.mk p A a)) =
      padicScalar p t (AbelianProPQuotient.liftPadic p χ.toMul (e (AbelianProPQuotient.mk p A a)))
    rw [← hb, AbelianProPQuotient.liftPadic_apply_mk,
      AbelianProPQuotient.liftPadic_apply_mk]; rfl
  · intro χ
    apply ContinuousMonoidHom.ext
    intro b
    obtain ⟨a, ha⟩ := AbelianProPQuotient.surjective_mk p A
      (e.symm (AbelianProPQuotient.mk p B b))
    change AbelianProPQuotient.liftPadic p _ (e.symm (AbelianProPQuotient.mk p B b)) = χ.toMul b
    rw [← ha, AbelianProPQuotient.liftPadic_apply_mk]
    change AbelianProPQuotient.liftPadic p χ.toMul (e (AbelianProPQuotient.mk p A a)) = χ.toMul b
    rw [ha, e.apply_symm_apply, AbelianProPQuotient.liftPadic_apply_mk]
  · intro χ
    apply ContinuousMonoidHom.ext
    intro a
    obtain ⟨b, hb⟩ := AbelianProPQuotient.surjective_mk p B (e (AbelianProPQuotient.mk p A a))
    change AbelianProPQuotient.liftPadic p _ (e (AbelianProPQuotient.mk p A a)) = χ.toMul a
    rw [← hb, AbelianProPQuotient.liftPadic_apply_mk]
    change AbelianProPQuotient.liftPadic p χ.toMul
      (e.symm (AbelianProPQuotient.mk p B b)) = χ.toMul a
    rw [hb, e.symm_apply_apply, AbelianProPQuotient.liftPadic_apply_mk]

/-- Transport of integral characters commutes with pullback along compatible
maps on the actual primary groups. -/
theorem primaryPadicCharacterEquiv_naturality
    (e : AbelianProPQuotient p A ≃ₜ* AbelianProPQuotient p B)
    (f : A →ₜ* A) (g : B →ₜ* B)
    (he : ∀ a, e (AbelianProPQuotient.map p f a) = AbelianProPQuotient.map p g (e a)) :
    let _moduleA := padicCharacterModule p A
    let _moduleB := padicCharacterModule p B
    (primaryPadicCharacterEquiv p e).toLinearMap.comp (padicCharacterPullback p g) =
      (padicCharacterPullback p f).comp (primaryPadicCharacterEquiv p e).toLinearMap := by
  intro _moduleA _moduleB
  apply LinearMap.ext
  intro χ
  apply ContinuousMonoidHom.ext
  intro a
  obtain ⟨b, hb⟩ := AbelianProPQuotient.surjective_mk p B (e (AbelianProPQuotient.mk p A a))
  have hf := he (AbelianProPQuotient.mk p A a)
  rw [AbelianProPQuotient.map_apply_mk, ← hb, AbelianProPQuotient.map_apply_mk] at hf
  change AbelianProPQuotient.liftPadic p (χ.toMul.comp g) (e (AbelianProPQuotient.mk p A a)) =
    AbelianProPQuotient.liftPadic p χ.toMul (e (AbelianProPQuotient.mk p A (f a)))
  rw [← hb, hf, AbelianProPQuotient.liftPadic_apply_mk,
    AbelianProPQuotient.liftPadic_apply_mk]; rfl

/-- Evaluation of an integral continuous character on an element of the actual
primary abelian quotient, with values in the rational coefficient field. -/
noncomputable def primaryIntegralCharacterEvaluation (a : AbelianProPQuotient p A) :
    let _moduleA := padicCharacterModule p A
    Additive (A →ₜ* Multiplicative ℤ_[p]) →ₗ[ℤ_[p]] ℚ_[p] := by
  intro _moduleA
  refine
    { toFun := fun χ => ((AbelianProPQuotient.liftPadic p χ.toMul a).toAdd : ℚ_[p])
      map_add' := ?_
      map_smul' := ?_ }
  · intro χ ψ
    obtain ⟨g, rfl⟩ := AbelianProPQuotient.surjective_mk p A a
    change ((AbelianProPQuotient.liftPadic p (χ + ψ).toMul
      (AbelianProPQuotient.mk p A g)).toAdd : ℚ_[p]) =
      ((AbelianProPQuotient.liftPadic p χ.toMul (AbelianProPQuotient.mk p A g)).toAdd : ℚ_[p]) +
        ((AbelianProPQuotient.liftPadic p ψ.toMul (AbelianProPQuotient.mk p A g)).toAdd : ℚ_[p])
    rw [AbelianProPQuotient.liftPadic_apply_mk, AbelianProPQuotient.liftPadic_apply_mk,
      AbelianProPQuotient.liftPadic_apply_mk]
    exact PadicInt.coe_add (χ.toMul g).toAdd (ψ.toMul g).toAdd
  · intro t χ
    obtain ⟨g, rfl⟩ := AbelianProPQuotient.surjective_mk p A a
    change ((AbelianProPQuotient.liftPadic p (t • χ).toMul
      (AbelianProPQuotient.mk p A g)).toAdd : ℚ_[p]) =
      t • ((AbelianProPQuotient.liftPadic p χ.toMul (AbelianProPQuotient.mk p A g)).toAdd : ℚ_[p])
    simp only [AbelianProPQuotient.liftPadic_apply_mk, Algebra.smul_def]
    exact PadicInt.coe_mul t (χ.toMul g).toAdd

/-- Evaluation of rationalized geometric characters on an element of the
original primary group. -/
def primaryCharacterEvaluation (a : AbelianProPQuotient p A) :
    let _moduleA := padicCharacterModule p A
    TensorProduct ℤ_[p] ℚ_[p] (Additive (A →ₜ* Multiplicative ℤ_[p])) →ₗ[ℚ_[p]] ℚ_[p] := by
  intro _moduleA
  exact (primaryIntegralCharacterEvaluation p a).liftBaseChange ℚ_[p]

theorem primaryCharacterEvaluation_tmul (a : AbelianProPQuotient p A)
    (t : ℚ_[p]) (χ : Additive (A →ₜ* Multiplicative ℤ_[p])) :
    let _moduleA := padicCharacterModule p A
    primaryCharacterEvaluation p a (t ⊗ₜ[ℤ_[p]] χ) =
      t * ((AbelianProPQuotient.liftPadic p χ.toMul a).toAdd : ℚ_[p]) := rfl

/-- Evaluation on the actual primary group is natural under transport of its
original rationalized characters. -/
theorem primaryCharacterEvaluation_transport
    (e : AbelianProPQuotient p A ≃ₜ* AbelianProPQuotient p B)
    (a : AbelianProPQuotient p A) :
    let _moduleA := padicCharacterModule p A
    let _moduleB := padicCharacterModule p B
    (primaryCharacterEvaluation p a).comp
      ((primaryPadicCharacterEquiv p e).baseChange ℤ_[p] ℚ_[p] _ _).toLinearMap =
        primaryCharacterEvaluation p (e a) := by
  intro _moduleA _moduleB
  apply TensorProduct.AlgebraTensorModule.ext
  intro t χ
  obtain ⟨g, rfl⟩ := AbelianProPQuotient.surjective_mk p A a
  change primaryCharacterEvaluation p (AbelianProPQuotient.mk p A g)
    (t ⊗ₜ[ℤ_[p]] primaryPadicCharacterEquiv p e χ) =
      primaryCharacterEvaluation p (e (AbelianProPQuotient.mk p A g)) (t ⊗ₜ[ℤ_[p]] χ)
  rw [primaryCharacterEvaluation_tmul, primaryCharacterEvaluation_tmul,
    AbelianProPQuotient.liftPadic_apply_mk]; rfl

/-- A primary equivalence respecting Frobenius transports the annihilator
of the rational Frobenius core. -/
theorem primary_frobeniusCore_annihilator_iff
    (e : AbelianProPQuotient p A ≃ₜ* AbelianProPQuotient p B)
    (f : A →ₜ* A) (g : B →ₜ* B)
    (he : ∀ x, e (AbelianProPQuotient.map p f x) = AbelianProPQuotient.map p g (e x))
    (q : ℚ_[p]) (a : AbelianProPQuotient p A) :
    let _moduleA := padicCharacterModule p A
    let _moduleB := padicCharacterModule p B
    let HA := LinearMap.scalarPowerCore ((padicCharacterPullback p f).baseChange ℚ_[p]) q
    let HB := LinearMap.scalarPowerCore ((padicCharacterPullback p g).baseChange ℚ_[p]) q
    (∀ χ ∈ HA, primaryCharacterEvaluation p a χ = 0) ↔
      ∀ χ ∈ HB, primaryCharacterEvaluation p (e a) χ = 0 := by
  intro _moduleA _moduleB HA HB
  let J := primaryPadicCharacterEquiv p e
  let E := J.baseChange ℤ_[p] ℚ_[p] _ _
  let F := (padicCharacterPullback p f).baseChange ℚ_[p]
  let G := (padicCharacterPullback p g).baseChange ℚ_[p]
  have hJ := primaryPadicCharacterEquiv_naturality p e f g he
  have hE : E.toLinearMap.comp G = F.comp E.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro t χ
    change (t ⊗ₜ[ℤ_[p]] J (padicCharacterPullback p g χ)) =
      t ⊗ₜ[ℤ_[p]] (padicCharacterPullback p f (J χ))
    exact congrArg (fun ψ => t ⊗ₜ[ℤ_[p]] ψ) (LinearMap.congr_fun hJ χ)
  have hmap : HB.map E.toLinearMap = HA :=
    LinearMap.scalarPowerCore_map_eq G F E (LinearMap.congr_fun hE) q
  have hev := LinearMap.congr_fun (primaryCharacterEvaluation_transport p e a)
  constructor
  · intro h χ hχ
    exact (hev χ).symm.trans (h (E χ) (hmap ▸ ⟨χ, hχ, rfl⟩))
  · intro h χ hχ
    obtain ⟨ψ, hψ, rfl⟩ : χ ∈ HB.map E.toLinearMap := hmap.symm ▸ hχ
    exact (hev ψ).trans (h ψ hψ)

end PrimaryCharacters

end AnabelianGeometry.WeightFiltration
