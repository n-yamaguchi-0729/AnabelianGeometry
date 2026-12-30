module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.RationalAffineComplementKummerFiber
public import Nyll.AnabelianGeometry.KummerTheory.RationalAffineComplementKummerUnits
public import Nyll.AnabelianGeometry.WeightFiltration.SplitNamedKummerAbelianComparison

/-! # The finite Kummer equality on the two actual marked rational charts -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve AlgebraicGeometry.ProjSpace
open ProCGroups ProCGroups.ProC ProCGroups.Abelian
open EtaleFundamentalGroups.Inertia AnabelianGeometry.KummerTheory
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] Classical.propDecidable MvPolynomial.gradedAlgebra Polynomial.algebra
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

/-- The four literal cusp labels used by a normalized affine-complement cover.
The evaluation cusp may itself be zero. -/
structure RationalAffineComplementCuspData (k : Type) [Field k]
    (s : Finset (Projectivization k (k × k))) where
  /-- The nonzero cusp at which the complement function vanishes. -/
  anchor : s
  /-- The cusp at which the complement function has its pole. -/
  infinity : s
  /-- The reference cusp at which the complement function has value one. -/
  zero : s
  /-- The finite cusp whose complement value is being compared. -/
  evaluation : s
  /-- The affine coordinate of the anchor cusp as a base-field unit. -/
  anchorUnit : kˣ
  /-- The complement value at the evaluation cusp as a base-field unit. -/
  value : kˣ
  /-- The anchor cusp lies in the finite coordinate chart. -/
  anchorFinite : anchor.val.rep.2 ≠ 0
  /-- The anchor's actual projective representative has the specified coordinate. -/
  anchorCoordinate : anchor.val.rep.1 / anchor.val.rep.2 = (anchorUnit : k)
  /-- The cusp at infinity is outside the finite coordinate chart. -/
  infinityCoordinate : infinity.val.rep.2 = 0
  /-- The reference cusp is disjoint from the zero of the complement function. -/
  zeroNeAnchor : zero ≠ anchor
  /-- The reference cusp is disjoint from the pole of the complement function. -/
  zeroNeInfinity : zero ≠ infinity
  /-- The reference cusp lies in the finite coordinate chart. -/
  zeroFinite : zero.val.rep.2 ≠ 0
  /-- The reference cusp has affine coordinate zero. -/
  zeroCoordinate : zero.val.rep.1 / zero.val.rep.2 = 0
  /-- The evaluation cusp is disjoint from the zero of the complement function. -/
  evaluationNeAnchor : evaluation ≠ anchor
  /-- The evaluation cusp is disjoint from the pole of the complement function. -/
  evaluationNeInfinity : evaluation ≠ infinity
  /-- The evaluation cusp lies in the finite coordinate chart. -/
  evaluationFinite : evaluation.val.rep.2 ≠ 0
  /-- The value is the literal affine complement at the evaluation cusp. -/
  evaluationValue : (value : k) = 1 -
    (evaluation.val.rep.1 / evaluation.val.rep.2) / (anchorUnit : k)

/-- The literal normalized coordinate equations construct all the data of
the marked chart, including the complement unit of any distinct evaluation. -/
def RationalAffineComplementCuspData.ofCoordinates
    {k : Type} [Field k] {s : Finset (Projectivization k (k × k))}
    (a i o c : s) (b : kˣ)
    (ha : a.val.rep.2 ≠ 0) (hb : a.val.rep.1 / a.val.rep.2 = (b : k))
    (hi : i.val.rep.2 = 0)
    (ho : o.val.rep.2 ≠ 0) (ho₀ : o.val.rep.1 / o.val.rep.2 = 0)
    (hc : c.val.rep.2 ≠ 0) (hcb : c.val.rep.1 / c.val.rep.2 ≠ (b : k)) :
    RationalAffineComplementCuspData k s where
  anchor := a
  infinity := i
  zero := o
  evaluation := c
  anchorUnit := b
  value := affineComplementUnit (c.val.rep.1 / c.val.rep.2) (b : k) b.ne_zero hcb
  anchorFinite := ha
  anchorCoordinate := hb
  infinityCoordinate := hi
  zeroNeAnchor := by
    intro h
    exact b.ne_zero (hb.symm.trans (h ▸ ho₀))
  zeroNeInfinity := fun h => ho (h.symm ▸ hi)
  zeroFinite := ho
  zeroCoordinate := ho₀
  evaluationNeAnchor := fun h => hcb (h.symm ▸ hb)
  evaluationNeInfinity := fun h => hc (h.symm ▸ hi)
  evaluationFinite := hc
  evaluationValue := rfl

/-- On the original primary boundary parameters, the marked first quotient
acts by one scalar and the specified cusp correspondence. -/
def SplitPrimaryBoundaryMultiplier
    (k κ : Type) [Field k] [CharZero k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k)))
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω₂]
    (p : ℕ) [Fact p.Prime]
    (β : rationalConfigurationArithmeticProPAbelianGroup k κ s Ω₁ p ≃ₜ*
      rationalConfigurationArithmeticProPAbelianGroup k κ t Ω₂ p)
    (hβ : ∀ g, rationalConfigurationArithmeticProPAbelianProjection k κ t Ω₂ p (β g) =
      rationalConfigurationArithmeticProPAbelianProjection k κ s Ω₁ p g)
    (τ : (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s) ≃
          (projectiveLineRatFuncModel κ).openBoundaryPlaces
            (rationalConfigurationBaseChangeChart k κ t))
    (e : Multiplicative ℤ_[p] ≃ₜ*
      ((primeToRootsSystem κ κ).inverseLimit ⧸
        proCResidualCore (FiniteGroupClass.pGroup p) (primeToRootsSystem κ κ).inverseLimit))
    (u : ℤ_[p]) : Prop :=
  ∀ v z, rationalConfigurationMarkedFirstPrimaryEquiv k κ s Ω₁ p t Ω₂ β hβ
      (rationalConfigurationPrimaryBoundaryHom k κ s Ω₁ p v (e (Multiplicative.ofAdd z))) =
    rationalConfigurationPrimaryBoundaryHom k κ t Ω₂ p (τ v)
      (e (Multiplicative.ofAdd (u * z)))

/-- Prove the actual finite complement Kummer equality from the marked first
arithmetic isomorphism, its common inertia multiplier, and the cusp matching
of the two original charts. The only adjustment is the fixed cyclotomic
ratio of the two original arithmetic basepoint labels. -/
theorem split_affineComplement_finitePowerClass_eq
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k)))
    (S : RationalAffineComplementCuspData k s) (T : RationalAffineComplementCuspData k t)
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω₂]
    (p : ℕ) [Fact p.Prime]
    (β : rationalConfigurationArithmeticProPAbelianGroup k κ s Ω₁ p ≃ₜ*
      rationalConfigurationArithmeticProPAbelianGroup k κ t Ω₂ p)
    (hβ : ∀ g, rationalConfigurationArithmeticProPAbelianProjection k κ t Ω₂ p (β g) =
      rationalConfigurationArithmeticProPAbelianProjection k κ s Ω₁ p g)
    (τ : (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s) ≃
          (projectiveLineRatFuncModel κ).openBoundaryPlaces
            (rationalConfigurationBaseChangeChart k κ t))
    (haτ : τ (rationalConfigurationBoundaryPlace k κ s S.anchor) =
      rationalConfigurationBoundaryPlace k κ t T.anchor)
    (hiτ : τ (rationalConfigurationBoundaryPlace k κ s S.infinity) =
      rationalConfigurationBoundaryPlace k κ t T.infinity)
    (e : Multiplicative ℤ_[p] ≃ₜ*
      ((primeToRootsSystem κ κ).inverseLimit ⧸
        proCResidualCore (FiniteGroupClass.pGroup p) (primeToRootsSystem κ κ).inverseLimit))
    (u : ℤ_[p])
    (hu : SplitPrimaryBoundaryMultiplier k κ s t Ω₁ Ω₂ p β hβ τ e u)
    (α₁ α₂ : Gal(κ/k))
    (hα₁ : RationalConfigurationKummerLabel k κ s Ω₁ α₁)
    (hα₂ : RationalConfigurationKummerLabel k κ t Ω₂ α₂)
    (c₀ c : rationalConfigurationArithmeticProPAbelianGroup k κ t Ω₂ p)
    (hc : rationalConfigurationArithmeticProPAbelianProjection k κ t Ω₂ p c = 1)
    (hD₀ : (rationalConfigurationProPAbelianDecomposition k κ s Ω₁ p S.zero).map
        β.toMonoidHom = (rationalConfigurationProPAbelianDecomposition k κ t Ω₂ p T.zero).map
          (MulAut.conj c₀).toMonoidHom)
    (hD : (rationalConfigurationProPAbelianDecomposition k κ s Ω₁ p S.evaluation).map
        β.toMonoidHom = (rationalConfigurationProPAbelianDecomposition k κ t Ω₂ p T.evaluation).map
          (MulAut.conj c).toMonoidHom)
    (r : ℕ) :
    let v := (cyclotomicCharacter κ p (α₂ * α₁⁻¹).toRingEquiv).val
    finitePowerClass (p ^ r) T.value = finitePowerClass (p ^ r) S.value ^
      ((v.toZModPow r).val * (u.toZModPow r).val) := by
  intro v
  let hprime : p.Prime := Fact.out
  let m : ℕ+ := ⟨p ^ r, pow_pos hprime.pos r⟩
  obtain ⟨u₁, w₁, huu₁, hunit₁, hgeom₁⟩ :=
    rationalConfiguration_affineComplementKummerUnits k κ s S.anchor S.infinity
      S.anchorUnit S.anchorFinite S.anchorCoordinate S.infinityCoordinate m
  obtain ⟨u₂, w₂, huu₂, hunit₂, hgeom₂⟩ :=
    rationalConfiguration_affineComplementKummerUnits k κ t T.anchor T.infinity
      T.anchorUnit T.anchorFinite T.anchorCoordinate T.infinityCoordinate m
  obtain ⟨t₁, act₁, hsem₁, hchar₁, S₀, Se, hS₀pow, hSepow,
      hS₀scale, hSescale, hS₀action, hSeaction⟩ :=
    rationalConfiguration_affineComplementKummerFiber k κ s Ω₁ α₁ hα₁ p r m rfl
      S.anchor S.infinity S.zero S.evaluation S.anchorUnit S.value
      S.zeroNeAnchor S.zeroNeInfinity S.zeroFinite S.zeroCoordinate
      S.evaluationNeAnchor S.evaluationNeInfinity S.evaluationFinite S.evaluationValue
      u₁ w₁ hunit₁ huu₁ hgeom₁
  obtain ⟨t₂, act₂, hsem₂, hchar₂, T₀, Te, hT₀pow, hTepow,
      hT₀scale, hTescale, hT₀action, hTeaction⟩ :=
    rationalConfiguration_affineComplementKummerFiber k κ t Ω₂ α₂ hα₂ p r m rfl
      T.anchor T.infinity T.zero T.evaluation T.anchorUnit T.value
      T.zeroNeAnchor T.zeroNeInfinity T.zeroFinite T.zeroCoordinate
      T.evaluationNeAnchor T.evaluationNeInfinity T.evaluationFinite T.evaluationValue
      u₂ w₂ hunit₂ huu₂ hgeom₂
  let q₁ := rationalConfigurationArithmeticProPAbelianProjection k κ s Ω₁ p
  let q₂ := rationalConfigurationArithmeticProPAbelianProjection k κ t Ω₂ p
  have hord (z) : (τ z).val.ord (w₂.val : RatFunc κ) = z.val.ord (w₁.val : RatFunc κ) := by
    rw [hgeom₂, hgeom₁, ← haτ, ← hiτ]
    have he (z' : _) : (τ z).val = (τ z').val ↔ z.val = z'.val := by
      constructor
      · intro h
        exact congrArg Subtype.val (τ.injective (Subtype.ext h))
      · intro h
        exact congrArg (fun y => (τ y).val) (Subtype.ext h)
    simp only [he]
  refine @finitePowerClass_eq_pow_of_marked_cusp_fibers k κ _ _ _ _
    _ _ _ _ _ _ _ _ p _ r (u.toZModPow r).val t₁ t₂ act₁ act₂
    q₁.toMonoidHom q₂.toMonoidHom β.toMulEquiv hβ hsem₁ hsem₂ ?_
    _ _ (rationalConfigurationProPAbelianDecomposition_surjective k κ s Ω₁ p S.zero)
    c₀ hD₀ _ _ (rationalConfigurationProPAbelianDecomposition_surjective k κ s Ω₁ p S.evaluation)
    c hc hD T.value S.value S₀ Se T₀ Te α₁ α₂ hS₀pow hT₀pow hS₀scale hT₀scale
    hS₀action hT₀action hSepow hTepow hSescale hTescale hSeaction hTeaction
  intro g hg x y
  obtain ⟨g₁, hg₁⟩ := rationalConfigurationArithmeticProPAbelian_geometric_mk_exists k κ s Ω₁ p g hg
  obtain ⟨g₂, hg₂⟩ := rationalConfigurationArithmeticProPAbelian_geometric_mk_exists k κ t Ω₂ p
    (β g) ((hβ g).trans hg)
  have h := rationalConfigurationMarkedFirstPrimaryEquiv_apply_mk k κ s Ω₁ p t Ω₂ β hβ g₁ g₂
    ((congrArg β hg₁).trans hg₂.symm)
  unfold SplitPrimaryBoundaryMultiplier at hu
  have hχ := splitNamedKummer_character_transport_of_primary k κ s t Ω₁ Ω₂ p r m rfl w₁ w₂
    (rationalConfigurationMarkedFirstPrimaryEquiv k κ s Ω₁ p t Ω₂ β hβ) τ hord e u hu g₁ g₂ h
  have h₁ := hchar₁ g₁ x
  have h₂ := hchar₂ g₂ y
  rw [hg₁] at h₁
  rw [hg₂] at h₂
  exact congrArg Subtype.val (h₂.trans (hχ.trans (congrArg (· ^ (u.toZModPow r).val) h₁.symm)))

end AnabelianGeometry.WeightFiltration
