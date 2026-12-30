module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PlaceInertiaParameterRamification

/-! # The common inertia parameter at a translated normalization prime -/

public section

noncomputable section

open AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia
open scoped Pointwise

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] normalizationCommAlgGaloisAction

/-- Geometric translation of the original normalization prime conjugates the
actual inertia at the same common roots parameter. -/
theorem placeInertiaConstantRootsEquiv_smul
    (k F Ω : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Field Ω]
    [Algebra k F] [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω]
    [IsSepClosure F Ω] (p : Place k F)
    [Algebra p.toValuationSubring Ω] [IsScalarTower p.toValuationSubring F Ω]
    [IsScalarTower k p.toValuationSubring Ω]
    (Q : Ideal (normalizationCommAlgCat p.toValuationSubring Ω)) [Q.IsMaximal]
    (g : Gal(Ω/F)) :
    let P := g • Q
    ∃ hP : P.IsMaximal,
      let : P.IsMaximal := hP
      ∀ b : (primeToRootsSystem k k).inverseLimit,
        actualNormalizationInertiaElement p.toValuationSubring F Ω P
          (placeInertiaConstantRootsEquiv k F Ω p P b) =
        g * actualNormalizationInertiaElement p.toValuationSubring F Ω Q
          (placeInertiaConstantRootsEquiv k F Ω p Q b) * g⁻¹ := by
  intro P
  have hP : P.IsMaximal := by
    change (g • Q).IsMaximal
    rw [Ideal.pointwise_smul_eq_comap]
    let e := MulSemiringAction.toRingAut Gal(Ω/F) (normalizationCommAlgCat p.toValuationSubring Ω) g
    exact Ideal.comap_isMaximal_of_surjective _ e.symm.surjective
  refine ⟨hP, ?_⟩
  intro maxP b
  let e := placeInertiaConstantRootsEquiv k F Ω p Q
  let f := placeInertiaConstantRootsEquiv k F Ω p P
  let s := actualNormalizationInertiaElement p.toValuationSubring F Ω Q (e b)
  let r := g * s * g⁻¹
  have hr : r ∈ P.inertia Gal(Ω/F) := by
    change r ∈ (g • Q).inertia Gal(Ω/F)
    rw [Ideal.inertia_smul]
    exact ⟨s, (e b).property, rfl⟩
  let τ : (actualNormalizationInertiaGroup p.toValuationSubring F Ω P).carrier := ⟨r, hr⟩
  let t := f.symm τ
  have ht : actualNormalizationInertiaElement p.toValuationSubring F Ω P (f t) = r :=
    congrArg (actualNormalizationInertiaElement p.toValuationSubring F Ω P) (f.apply_symm_apply τ)
  have hparam : b = t := by
    simpa only [pow_one] using
      placeInertiaConstantRootsEquiv_compare_parameter k F F Ω Ω p p Q P
        (AlgHom.id k F) (g.restrictScalars k).toAlgHom g.commutes
        1 (fun x => (one_mul (p.ord x)).symm) b t (by
          intro z
          change g (s z) = actualNormalizationInertiaElement p.toValuationSubring F Ω P (f t) (g z)
          rw [ht]
          change g (s z) = g (s (g.symm (g z)))
          rw [g.symm_apply_apply])
  exact (congrArg (fun b' => actualNormalizationInertiaElement p.toValuationSubring F Ω P (f b'))
    hparam).trans ht

end AnabelianGeometry.WeightFiltration
