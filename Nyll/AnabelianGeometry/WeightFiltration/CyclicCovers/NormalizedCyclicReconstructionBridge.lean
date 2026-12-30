module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.NormalizedRationalComparisonTransport
public import Nyll.AnabelianGeometry.KummerTheory.SplitCyclicCompleteRecovery

/-! # Cyclic reconstruction after aligning the two ambient points -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.KummerTheory
open AnabelianGeometry.ProjectiveLine AnabelianGeometry.GeometricFundamentalGroup
open AlgebraicGeometry.FiniteEtale ProCGroups ProCGroups.ProC
open EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

private theorem exists_normalized_crossRatio_root
    {L : Type} [Field L] (s : Finset (Projectivization L (L × L)))
    (a b c : s) (ha : a.val = affinePoint 0) (hb : b.val = infinityPoint)
    (hc : c.val = affinePoint 1) (m : ℕ)
    (hRoots : ∀ x ∈ s, x.rep.2 ≠ 0 → ∃ z : L, z ^ m = x.rep.1 / x.rep.2)
    (d : s) (hd : d ≠ b) :
    ∃ z : L, z ^ m = crossRatio a.val b.val c.val d.val := by
  have h := rationalConfiguration_normalizedLabel_eq_affinePoint_crossRatio s a b c ha hb hc d hd
  obtain ⟨h₂, hd'⟩ := cyclicLabel_rep_of_affinePoint d.val _ h
  obtain ⟨z, hz⟩ := hRoots d.val d.property h₂
  exact ⟨z, hz.trans hd'⟩

private theorem boundaryUnit_reparametrize_one
    (k κ : Type) [Field k] [CharZero k] [Field κ] [CharZero κ] [IsAlgClosed κ]
    [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k)))
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω₂]
    (p : ℕ) [Fact p.Prime]
    (Φ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω₁ p ≃ₜ*
      rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ p)
    (hΦ : ∀ γ, rationalConfigurationRetainedProjection k κ t Ω₂ p (Φ γ) =
      rationalConfigurationRetainedProjection k κ s Ω₁ p γ)
    (v : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s))
    (w : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ t))
    (e e' : Multiplicative ℤ_[p] ≃ₜ*
      ((primeToRootsSystem κ κ).inverseLimit ⧸
        proCResidualCore (FiniteGroupClass.pGroup p) (primeToRootsSystem κ κ).inverseLimit))
    (u : ℤ_[p]ˣ)
    (h : RationalConfigurationBoundaryUnit k κ s t Ω₁ Ω₂ p Φ hΦ v w e u)
    (hu : u = 1) : RationalConfigurationBoundaryUnit k κ s t Ω₁ Ω₂ p Φ hΦ v w e' 1 := by
  intro z
  subst u
  let F := rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ p Φ hΦ
  let A := rationalConfigurationPrimaryBoundaryHom k κ s Ω₁ p v
  let B := rationalConfigurationPrimaryBoundaryHom k κ t Ω₂ p w
  obtain ⟨r, hr⟩ := e.surjective (e' (Multiplicative.ofAdd z))
  have hr₀ : e (Multiplicative.ofAdd (Multiplicative.toAdd r)) =
      e' (Multiplicative.ofAdd z) := hr
  have hL : F (A (e' (Multiplicative.ofAdd z))) =
      F (A (e (Multiplicative.ofAdd (Multiplicative.toAdd r)))) :=
    congrArg (fun b => F (A b)) hr₀.symm
  have hR : e (Multiplicative.ofAdd ((↑(1 : ℤ_[p]ˣ) : ℤ_[p]) * Multiplicative.toAdd r)) =
      e' (Multiplicative.ofAdd ((↑(1 : ℤ_[p]ˣ) : ℤ_[p]) * z)) :=
    (congrArg (fun a => e (Multiplicative.ofAdd a)) (one_mul _)).trans
      (hr₀.trans (congrArg (fun a => e' (Multiplicative.ofAdd a)) (one_mul _).symm))
  exact hL.trans ((h (Multiplicative.toAdd r)).trans (congrArg (fun b => B b) hR))

private theorem primaryMultiplier_one_of_reconstructed_boundary
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k))) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω]
    (ell : ℕ) [Fact ell.Prime] (σ : s ≃ t)
    (β : OverQuotientEquiv
      (rationalConfigurationRetainedProjection k κ s Ω ell).toMonoidHom
      (rationalConfigurationRetainedProjection k κ t Ω ell).toMonoidHom)
    (eRec e : Multiplicative ℤ_[ell] ≃ₜ*
      ((primeToRootsSystem κ κ).inverseLimit ⧸
        proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit))
    (uRec : ℤ_[ell]ˣ)
    (hRec : ∀ d : s, RationalConfigurationBoundaryUnit k κ s t Ω Ω ell β.val β.property
      (rationalConfigurationBoundaryPlace k κ s d)
      (rationalConfigurationBoundaryPlace k κ t (σ d)) eRec uRec)
    (huRec : uRec = 1) :
    let d₁ := rationalConfigurationBoundaryPlaceEquiv k κ s
    let d₂ := rationalConfigurationBoundaryPlaceEquiv k κ t
    RationalConfigurationPrimaryMultiplier k κ s t Ω Ω ell β (d₁.symm.trans (σ.trans d₂)) e 1 := by
  intro d₁ d₂ v z
  obtain ⟨d, rfl⟩ := d₁.surjective v
  have hτ : (d₁.symm.trans (σ.trans d₂)) (d₁ d) = d₂ (σ d) :=
    congrArg (d₂ ∘ σ) (d₁.symm_apply_apply d)
  rw [hτ]
  let compare := boundaryUnit_reparametrize_one k κ s t Ω Ω ell β.val β.property (d₁ d) (d₂ (σ d))
  exact compare eRec e uRec (hRec d) huRec z

/-- Recover the split finite-model isomorphism from the original marked
comparison at its native points. The recovered unit, expressed back in
those two original arithmetic markings, equals one. -/
theorem exists_normalized_rationalConfiguration_reconstruction
    (L κ : Type) [Field L] [CharZero L] [Field.FG L]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra L κ] [IsAlgClosure L κ]
    (s t : Finset (Projectivization L (L × L))) (hs : 3 ≤ s.card) (ht : 3 ≤ t.card)
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme L κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme L κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme L κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme L κ t).functionField Ω₂]
    (σ : s ≃ t) (a b c : s) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (ha : a.val = affinePoint 0) (hb : b.val = infinityPoint) (hc : c.val = affinePoint 1)
    (ha' : (σ a).val = affinePoint 0) (hb' : (σ b).val = infinityPoint)
    (hc' : (σ c).val = affinePoint 1)
    (ell r : ℕ) [Fact ell.Prime] (hm : 2 < ell ^ r) [HasEnoughRootsOfUnity L (ell ^ r)]
    (hRoots : ∀ x : Projectivization L (L × L), x ∈ s ∨ x ∈ t → x.rep.2 ≠ 0 →
      ∃ z : L, z ^ (ell ^ r) = x.rep.1 / x.rep.2)
    (β : OverQuotientEquiv
      (rationalConfigurationRetainedProjection L κ s Ω₁ ell).toMonoidHom
      (rationalConfigurationRetainedProjection L κ t Ω₂ ell).toMonoidHom)
    (e : Multiplicative ℤ_[ell] ≃ₜ*
      ((primeToRootsSystem κ κ).inverseLimit ⧸
        proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit))
    (u : ℤ_[ell]ˣ) :
    let d₁ := rationalConfigurationBoundaryPlaceEquiv L κ s
    let d₂ := rationalConfigurationBoundaryPlaceEquiv L κ t
    let τ := d₁.symm.trans (σ.trans d₂)
    RationalConfigurationPrimaryMultiplier L κ s t Ω₁ Ω₂ ell β τ e u →
    ∃ (H : (L × L) ≃ₗ[L] (L × L)),
      (∀ v : s, projectiveLinearEquiv H v.val = (σ v).val) ∧
      ∃ J : (rationalConfigurationOpen s : Scheme) ≅ (rationalConfigurationOpen t : Scheme),
        J.hom ≫ (rationalConfigurationOpen t).ι ≫ π L 1 =
          (rationalConfigurationOpen s).ι ≫ π L 1 ∧
        J.hom ≫ (rationalConfigurationOpen t).ι =
          (rationalConfigurationOpen s).ι ≫ (pairLinearCoordinateIso H).hom ∧
        cyclotomicCharacter κ ell (rationalConfigurationChosenKummerLabel L κ t Ω₂).toRingEquiv *
          u * (cyclotomicCharacter κ ell
            (rationalConfigurationChosenKummerLabel L κ s Ω₁).toRingEquiv)⁻¹ = 1 := by
  intro d₁ d₂ τ h
  let Ω := AlgebraicClosure (RatFunc κ)
  let : Field Ω := inferInstanceAs (Field (AlgebraicClosure (RatFunc κ)))
  let : Algebra (RatFunc κ) Ω := inferInstanceAs
    (Algebra (RatFunc κ) (AlgebraicClosure (RatFunc κ)))
  let : IsAlgClosure (RatFunc κ) Ω := inferInstanceAs
    (IsAlgClosure (RatFunc κ) (AlgebraicClosure (RatFunc κ)))
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc κ)
  let m := ell ^ r
  have hpos : 0 < m := lt_trans (by decide : 0 < 2) hm
  let : Algebra (originalFieldGeometricScheme L κ s).functionField Ω :=
    rationalConfigurationCyclicBaseAmbientAlgebra L κ Ω s m hpos
  let : Algebra (originalFieldGeometricScheme L κ t).functionField Ω :=
    rationalConfigurationCyclicBaseAmbientAlgebra L κ Ω t m hpos
  let : IsAlgClosure (originalFieldGeometricScheme L κ s).functionField Ω :=
    rationalConfigurationCyclicBaseAmbient_isAlgClosure L κ Ω s m hpos
  let : IsAlgClosure (originalFieldGeometricScheme L κ t).functionField Ω :=
    rationalConfigurationCyclicBaseAmbient_isAlgClosure L κ Ω t m hpos
  obtain ⟨β', hβ', hRanges⟩ := exists_rationalConfiguration_repointed_comparison
    L κ s t hs ht Ω₁ Ω₂ ell Ω β τ e u h
  let a₁ := rationalConfigurationChosenKummerLabel L κ s Ω₁
  let a₂ := rationalConfigurationChosenKummerLabel L κ t Ω₂
  let a₁' := rationalConfigurationChosenKummerLabel L κ s Ω
  let a₂' := rationalConfigurationChosenKummerLabel L κ t Ω
  let u' := cyclotomicCharacter κ ell ((a₂' * a₂⁻¹)⁻¹).toRingEquiv * u *
    (cyclotomicCharacter κ ell ((a₁' * a₁⁻¹)⁻¹).toRingEquiv)⁻¹
  have hτ (d : s) : τ (d₁ d) = d₂ (σ d) :=
    congrArg (d₂ ∘ σ) (d₁.symm_apply_apply d)
  have hMatch (d : s) := hRanges (d₁ d)
  have hMatch' (d : s) : (rationalConfigurationPrimaryInertia L κ s Ω ell
        (rationalConfigurationBoundaryPlace L κ s d)).map
      (rationalConfigurationMarkedPrimaryEquiv L κ s t Ω Ω ell β'.val β'.property).toMonoidHom =
      rationalConfigurationPrimaryInertia L κ t Ω ell
        (rationalConfigurationBoundaryPlace L κ t (σ d)) := by
    have hd := hMatch d
    rw [hτ d] at hd
    exact hd
  choose R₁ hR₁ using fun d : {d : s // d ≠ b} =>
    exists_normalized_crossRatio_root s a b c ha hb hc m
      (fun x hx => hRoots x (Or.inl hx)) d.val d.property
  choose R₂ hR₂ using fun d : {d : s // d ≠ b} =>
    exists_normalized_crossRatio_root t (σ a) (σ b) (σ c) ha' hb' hc' m
      (fun x hx => hRoots x (Or.inr hx)) (σ d.val) (σ.injective.ne d.property)
  obtain ⟨eRec, uRec, hRec, huRec, H, hH, J, hJchart, hJ⟩ :=
    rationalConfiguration_exists_splitCyclicRecovery L κ Ω s t hs ht σ a b c hab hca hcb
      ha hb hc ha' hb' hc' ell r hm β'.val β'.property hMatch' R₁ R₂ hR₁ hR₂
  have hOne := primaryMultiplier_one_of_reconstructed_boundary L κ s t Ω ell σ β'
    eRec e uRec hRec huRec
  have hu' : u' = 1 :=
    RationalConfigurationPrimaryMultiplier.unit_eq L κ s t ht Ω Ω ell β' τ e u' 1 (d₁ a) hβ' hOne
  have hLabels : a₁' = a₂' :=
    rationalConfigurationChosenKummerLabel_cyclicBase_eq L κ Ω s t m hpos
  exact ⟨H, hH, J, hJ, hJchart,
    normalized_repointing_reflect_unit_one L κ ell a₁ a₂ a₁' a₂' u hLabels hu'⟩

end AnabelianGeometry.WeightFiltration
