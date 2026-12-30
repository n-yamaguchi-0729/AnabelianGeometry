/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SigmaMixedMap
public import Nyll.EtaleFundamentalGroups.GeometricFiber.RelativeGenericFundamentalGroupSquare

/-! # Generic mixed specialization along a map of models -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

universe u

/-- An actual map of models transports the geometric mixed specialization.
Independently chosen generic-to-closed paths account for one inner
conjugation in the closed mixed group. -/
theorem genericMixedSpecialization_natural_up_to_inner_of_relative
    {U V X Y : Scheme.{u}} (a : U ⟶ X) (b : V ⟶ Y)
    (f : U ⟶ V) (F : X ⟶ Y) (hF : a ≫ F = f ≫ b)
    {Ω Λ Ξ Θ : Type u} [Field Ω] [Field Λ] [Field Ξ] [Field Θ]
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ V)
    (z : Spec (.of Ξ) ⟶ X) (w : Spec (.of Θ) ⟶ Y)
    (s : fiber (x ≫ a) ≅ fiber z) (t : fiber (y ≫ b) ≅ fiber w)
    (u : fiber (x ≫ f) ≅ fiber y) (v : fiber (z ≫ F) ≅ fiber w)
    {A B : Type (u + 1)} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    (r : π₁ᵉᵗ(z) →ₜ* A) (q : π₁ᵉᵗ(w) →ₜ* B) (e : A →ₜ* B)
    (h : ∀ d : π₁ᵉᵗ(z), q (v.conjAut (fundamentalGroupHom F z d)) = e (r d))
    (sigma : Set ℕ)
    (sp : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma →ₜ* A)
    (sq : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(y)) sigma →ₜ* B)
    (hs : ∀ d : π₁ᵉᵗ(x), sp (mk sigma d) = r (s.conjAut (fundamentalGroupHom a x d)))
    (ht : ∀ d : π₁ᵉᵗ(y), sq (mk sigma d) = q (t.conjAut (fundamentalGroupHom b y d))) :
    let J := (ContinuousMonoidHom.ofClass (continuousConjAut u)).comp
      (fundamentalGroupHom f x)
    ∃ c : B, ∀ d, sq (MixedAbelianProSigma.map sigma J d) = c * e (sp d) * c⁻¹ := by
  intro J
  obtain ⟨c, hc⟩ := exists_relativeGenericFundamentalGroupSquare_up_to_inner
    a b f F hF x y z w s t u v
  refine ⟨q c, ?_⟩
  intro d
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (kernel sigma π₁ᵉᵗ(x)) d
  change sq (MixedAbelianProSigma.map sigma J (mk sigma g)) =
    q c * e (sp (mk sigma g)) * (q c)⁻¹
  have hq := ht (J g)
  have he := h (s.conjAut (fundamentalGroupHom a x g))
  rw [MixedAbelianProSigma.map_apply_mk, hq, hs g]
  change q (t.conjAut (fundamentalGroupHom b y
    (u.conjAut (fundamentalGroupHom f x g)))) = _
  rw [hc g, map_mul, map_mul, map_inv, he]

end AnabelianGeometry.WeightFiltration
