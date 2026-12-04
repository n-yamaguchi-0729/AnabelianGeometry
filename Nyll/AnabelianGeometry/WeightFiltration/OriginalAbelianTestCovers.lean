/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteStepSolvableQuotients.RetainedCoverCoefficientTransport
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.RetainedAbelianTestCover
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenSubgroupFundamentalGroup

/-!
# Original finite covers for every abelian inertia test

Each specified open subgroup of the actual abelian pro-p group is realized by an actual
pointed connected finite etale cover. Its primary coefficients are identified with the
subgroup retained in the base metabelian quotient. The transported roots map is restricted
only in that quotient, so no full-group roots lift enters the construction.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.ProC ProCGroups.Abelian
open ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.WeightFiltration

universe u v

/-- Every specified abelian open test has an actual pointed geometric cover,
its original retained coefficient comparison, and the original roots map
restricted inside the metabelian quotient. -/
theorem exists_originalAbelianTestCover_with_retained_coefficients
    {X : Scheme.{u}} [ConnectedSpace X]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (p : ℕ) [Fact p.Prime]
    {Q : Type (u + 1)} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (π : π₁ᵉᵗ(xi) →ₜ* Q)
    (hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom)
    {R : Type v} [Group R] (psi : R →* MaxSolvQuot Q 2)
    (z : TopologicalAbelianization Q)
    (hgen : (Subgroup.zpowers z).topologicalClosure =
      ((metabelianAbelianProjection Q).toMonoidHom.comp psi).range)
    (V : OpenSubgroup (TopologicalAbelianization Q)) (hzV : z ∈ V) :
    let H := metabelianCoverOfAbelianOpen Q V
    let U := proPMetabelianCoverPreimage π H
    ∃ (W : FiniteEtale X) (_hW : ConnectedSpace W.left)
      (xiW : Spec (.of Ω) ⟶ W.left) (hxiW : xiW ≫ W.hom = xi)
      (e : π₁ᵉᵗ(xiW) ≃ₜ* (U : Subgroup π₁ᵉᵗ(xi)))
      (E : AbelianProPQuotient p π₁ᵉᵗ(xiW) ≃ₜ*
        TopologicalAbelianization (H : Subgroup (MaxSolvQuot Q 2)))
      (psiH : R →* (H : Subgroup (MaxSolvQuot Q 2))),
      (∀ g : π₁ᵉᵗ(xiW), (e g : π₁ᵉᵗ(xi)) =
        hxiW ▸ fundamentalGroupHom W.hom xiW g) ∧
      (∀ g : π₁ᵉᵗ(xiW), E (AbelianProPQuotient.mk p _ g) =
        TopologicalAbelianization.mk _ (proPMetabelianCoverProjection π H (e g))) ∧
      (∀ t, (psiH t : MaxSolvQuot Q 2) = psi t) := by
  intro H U
  obtain ⟨psiH, hpsiH⟩ := rootsMap_factors_through_metabelianAbelianTest
    Q psi z hgen V hzV
  obtain ⟨W, hW, xiW, hxiW, e, he⟩ :=
    exists_connectedCover_lift_fundamentalGroup_equiv_openSubgroup xi U
  let : ConnectedSpace W.left := hW
  let hfirst := metabelianCoverOfAbelianOpen_contains_first_derived Q V
  let E := retainedCoverCoefficientEquivOfIdentifications p π hπ H hfirst e
    (ContinuousMulEquiv.refl (H : Subgroup (MaxSolvQuot Q 2)))
  refine ⟨W, hW, xiW, hxiW, e, E, psiH, he, ?_, ?_⟩
  · intro g
    exact retainedCoverCoefficientEquivOfIdentifications_apply_mk p π hπ H hfirst e
      (ContinuousMulEquiv.refl (H : Subgroup (MaxSolvQuot Q 2))) g
  · intro t
    exact DFunLike.congr_fun hpsiH t

end AnabelianGeometry.WeightFiltration
