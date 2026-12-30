/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.RelativeCoefficientSpecialization

/-! # Naturality of geometric monodromy up to an inner conjugation -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

universe u

private theorem exists_aut_conjugating_paths
    {C : Type*} [Category* C] {A B : C} (s t : A ≅ B) :
    ∃ c : Aut B, ∀ a : Aut A, t.conjAut a = c * s.conjAut a * c⁻¹ := by
  let c := Aut.of (s.symm ≪≫ t)
  have h : s ≪≫ c.asIso = t := by
    change s ≪≫ s.symm ≪≫ t = t
    rw [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  refine ⟨c, fun a => ?_⟩
  rw [← h, Iso.trans_conjAut]
  apply Aut.ext
  rw [Iso.conjAut_apply]
  simp only [Aut.mul_asIso, Aut.inv_asIso]

/-- The two paths to the same relative target compare the actual group
homomorphisms by one conjugation, independent of the original element. -/
theorem exists_relativeGenericFundamentalGroupSquare_up_to_inner
    {U V X Y : Scheme.{u}} (a : U ⟶ X) (b : V ⟶ Y)
    (f : U ⟶ V) (F : X ⟶ Y) (hF : a ≫ F = f ≫ b)
    {Ω Λ Ξ Θ : Type u} [Field Ω] [Field Λ] [Field Ξ] [Field Θ]
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ V)
    (z : Spec (.of Ξ) ⟶ X) (w : Spec (.of Θ) ⟶ Y)
    (s : fiber (x ≫ a) ≅ fiber z) (t : fiber (y ≫ b) ≅ fiber w)
    (u : fiber (x ≫ f) ≅ fiber y) (v : fiber (z ≫ F) ≅ fiber w) :
    ∃ c : π₁ᵉᵗ(w), ∀ g : π₁ᵉᵗ(x),
      t.conjAut (fundamentalGroupHom b y (u.conjAut (fundamentalGroupHom f x g))) =
        c * v.conjAut (fundamentalGroupHom F z (s.conjAut (fundamentalGroupHom a x g))) * c⁻¹ := by
  let u' := fiberIsoPushAlong b (x ≫ f) y u
  let hpt : (x ≫ a) ≫ F = (x ≫ f) ≫ b :=
    (Category.assoc x a F).trans ((congrArg (x ≫ ·) hF).trans (Category.assoc x f b).symm)
  let s' := pointedFiberPathMap F (x ≫ a) z ((x ≫ f) ≫ b) (z ≫ F) hpt rfl s
  obtain ⟨c, hc⟩ := exists_aut_conjugating_paths (s' ≪≫ v) (u' ≪≫ t)
  refine ⟨c, fun g => ?_⟩
  let k := fundamentalGroupHom f x g
  let G := fundamentalGroupHom b (x ≫ f) k
  have h₁ : fundamentalGroupHom F z (s.conjAut (fundamentalGroupHom a x g)) = s'.conjAut G :=
    relativePath_comp_of_commuting_square a b f F hF x z s g
  have h₂ : u'.conjAut G = fundamentalGroupHom b y (u.conjAut k) :=
    fundamentalGroupHom_conjAut b (x ≫ f) y u k
  have h₃ := Iso.trans_conjAut s' v G
  have h₄ := Iso.trans_conjAut u' t G
  exact (congrArg t.conjAut h₂.symm).trans
    (h₄.symm.trans ((hc G).trans
      (congrArg (fun d : π₁ᵉᵗ(w) => c * d * c⁻¹) (h₃.trans (congrArg v.conjAut h₁.symm)))))

end AlgebraicGeometry.FiniteEtale
