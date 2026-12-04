module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryCompactificationBasepoint

/-! # Pointed primary actions after changing the geometric point -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- The primary automorphism induced by a pointed deck morphism is transported
along an actual isomorphism of the two geometric fibre functors. -/
theorem primaryDeckAction_conj_of_fiberIso
    {X : Scheme.{u}} {Ω Λ : Type u} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ X) (d : X ⟶ X)
    (s : FiniteEtale.pullback d ⋙ fiber x ≅ fiber x) (t : fiber x ≅ fiber y)
    (p : ℕ) [Fact p.Prime] (a : AbelianProPQuotient p (π₁ᵉᵗ(x))) :
    let F := FiniteEtale.pullback d
    let sy := (Functor.isoWhiskerLeft F t).symm ≪≫ s ≪≫ t
    let A := TwoPrimeSet.primaryCongr p (continuousConjAut t)
    A (AbelianProPQuotient.map p (autHomOfCompIso F s) a) =
      AbelianProPQuotient.map p (autHomOfCompIso F sy) (A a) := by
  intro F sy A
  have hconj (b : π₁ᵉᵗ(x)) :
      continuousConjAut t (autHomOfCompIso F s b) =
        autHomOfCompIso F sy (continuousConjAut t b) := by
    let P := (Functor.whiskeringLeft (FiniteEtale X) (FiniteEtale X) FintypeCat.{u}).obj F
    have hwhisker : P.mapAut (fiber y) (t.conjAut b) =
        (Functor.isoWhiskerLeft F t).conjAut (P.mapAut (fiber x) b) := by
      apply Aut.ext
      exact Functor.map_conjAut P t b
    change t.conjAut (s.conjAut (P.mapAut (fiber x) b)) =
      sy.conjAut (P.mapAut (fiber y) (t.conjAut b))
    rw [hwhisker, ← Iso.trans_conjAut, ← Iso.trans_conjAut]
    have hsy : (Functor.isoWhiskerLeft F t) ≪≫ sy = s ≪≫ t := by
      exact Iso.self_symm_id_assoc _ _
    rw [hsy]
  obtain ⟨b, rfl⟩ := AbelianProPQuotient.surjective_mk p (π₁ᵉᵗ(x)) a
  change TwoPrimeSet.primaryCongr p (continuousConjAut t)
      (AbelianProPQuotient.map p (autHomOfCompIso F s)
        (AbelianProPQuotient.mk p (π₁ᵉᵗ(x)) b)) =
    AbelianProPQuotient.map p (autHomOfCompIso F sy)
      (TwoPrimeSet.primaryCongr p (continuousConjAut t)
        (AbelianProPQuotient.mk p (π₁ᵉᵗ(x)) b))
  rw [AbelianProPQuotient.map_apply_mk, TwoPrimeSet.primaryCongr_apply_mk,
    TwoPrimeSet.primaryCongr_apply_mk, AbelianProPQuotient.map_apply_mk, hconj]

end AlgebraicGeometry.FiniteEtale
