/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.AffineCurves.MarkedFiniteFieldRealization
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.GenusOneTameMixed
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.HighGenusTameMixed
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.HyperbolicCases
public import Nyll.ProCGroups.Abelian.FirstQuotientGeometricKernel

/-! # The marked tame first action over finite fields -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory
open AnabelianGeometry.FiniteField
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension
  Inertia.smoothOpenCurve AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {C₁ X₁ C₂ X₂ : Scheme}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral X₁] [IsNormalIntegral X₁]
  [IsLocallyNoetherian X₁] [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [IsIntegral C₂] [IsNormalIntegral C₂] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsLocallyNoetherian X₂] [CompactSpace X₂] [QuasiSeparatedSpace X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  [GeometricallyIntegral c₁] [GeometricallyConnected c₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
  [GeometricallyIntegral c₂] [GeometricallyConnected c₂]
  (j₁ : X₁ ⟶ C₁) [IsOpenImmersion j₁] [GeometricallyConnected (j₁ ≫ c₁)]
  (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]

local notation "B₁" => GeometricBoundaryPoint k κ c₁ j₁

local notation "Ω₁" => SeparableClosure X₁.functionField

local notation "Ω₂" => SeparableClosure X₂.functionField

local notation "x₁" => X₁.genericExtensionMorphism Ω₁

local notation "x₂" => X₂.genericExtensionMorphism Ω₂

local notation "π₁" => tameArithmeticProjection k κ c₁ j₁ x₁

local notation "π₂" => tameArithmeticProjection k κ c₂ j₂ x₂

local notation "g₁" => SmoothProperCurve.geometricGenus k c₁

private theorem exists_tame_first_inner_of_hyperbolic
    (hHyper : 2 < 2 * g₁ + Nat.card B₁)
    (hExc : (g₁, Nat.card B₁) ≠ (1, 1))
    (sigma : Set ℕ) (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ z, arithmeticProjection sigma π₂ (Φ z) = arithmeticProjection sigma π₁ z) :
    ∃ (τ : k ≃+* k) (t : C₁ ≅ C₂) (f : X₁ ≅ X₂),
      (f.hom ≫ j₂ = j₁ ≫ t.hom) ∧
      (t.hom ≫ c₂ ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) = c₁) ∧
      (f.hom ≫ (j₂ ≫ c₂) ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) = j₁ ≫ c₁) ∧
      ∃ (s : fiber (x₁ ≫ f.hom) ≅ fiber x₂)
        (b : (arithmeticFirstProjection π₂).toMonoidHom.ker),
        ∀ g : π₁ᵉᵗ(x₁),
          arithmeticFirstMk (π₂).toMonoidHom.ker
              (tameProjection c₂ j₂ x₂ (continuousConjAut s (fundamentalGroupHom f.hom x₁ g))) =
            b.val⁻¹ * firstEquivOfMarked sigma π₁ π₂ Φ hΦ
              (arithmeticFirstMk (π₁).toMonoidHom.ker (tameProjection c₁ j₁ x₁ g)) * b.val := by
  rcases hyperbolic_types_except_one_one hHyper hExc with hr | ht | hg
  · obtain ⟨τ, t, f, _, htf, hc, hf, -, hfirst⟩ :=
      finiteField_tameMixed_curve_isomorphism k κ c₁ c₂ j₁ j₂ sigma hprime hr Φ hΦ
    exact ⟨τ, t, f, htf.symm, hc, hf, hfirst⟩
  · exact finiteField_tameMixed_firstRealization_of_type_one_two
      k κ c₁ c₂ j₁ j₂ sigma hprime ht Φ hΦ
  · exact finiteField_tameMixed_firstRealization_of_highGenus
      k κ c₁ c₂ j₁ j₂ sigma hprime hg Φ hΦ

private theorem geometric_first_inner_trivial
    {P Γ : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
    [Group Γ] [TopologicalSpace Γ] (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
    (b z : (arithmeticFirstProjection π).toMonoidHom.ker) :
    b.val⁻¹ * z.val * b.val = z.val := by
  have h : z.val * b.val = b.val * z.val := by
    suffices z * b = b * z from congrArg Subtype.val this
    apply (arithmeticFirstGeometricEquiv π).symm.injective
    rw [map_mul, map_mul, mul_comm]
  rw [mul_assoc, h, inv_mul_cancel_left]

/-- The marked tame mixed comparison on a hyperbolic curve outside type
(1,1) is realized by a semilinear isomorphism. On the geometric kernel
the prescribed first action is exact. A single geometric conjugator
works on the entire arithmetic first quotient. -/
theorem finiteField_tame_mixed_hyperbolic_reconstruction
    (hHyper : 2 < 2 * g₁ + Nat.card B₁)
    (hExc : (g₁, Nat.card B₁) ≠ (1, 1))
    (sigma : Set ℕ) (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ z, arithmeticProjection sigma π₂ (Φ z) = arithmeticProjection sigma π₁ z) :
    ∃ (τ : k ≃+* k) (t : C₁ ≅ C₂) (f : X₁ ≅ X₂),
      (f.hom ≫ j₂ = j₁ ≫ t.hom) ∧
      (t.hom ≫ c₂ ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) = c₁) ∧
      (f.hom ≫ (j₂ ≫ c₂) ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) = j₁ ≫ c₁) ∧
      ∃ s : fiber (x₁ ≫ f.hom) ≅ fiber x₂,
        let A := (arithmeticFirstMk (π₁).toMonoidHom.ker).comp (tameProjection c₁ j₁ x₁)
        let B := (arithmeticFirstMk (π₂).toMonoidHom.ker).comp (tameProjection c₂ j₂ x₂)
        let E := firstEquivOfMarked sigma π₁ π₂ Φ hΦ
        let T := fun g => continuousConjAut s (fundamentalGroupHom f.hom x₁ g)
        (∀ g : π₁ᵉᵗ(x₁), π₁ (tameProjection c₁ j₁ x₁ g) = 1 → B (T g) = E (A g)) ∧
        ∃ b : (arithmeticFirstProjection π₂).toMonoidHom.ker,
          ∀ g : π₁ᵉᵗ(x₁), B (T g) = b.val⁻¹ * E (A g) * b.val := by
  obtain ⟨τ, t, f, htf, hc, hf, s, b, hb⟩ :=
    exists_tame_first_inner_of_hyperbolic k κ c₁ c₂ j₁ j₂ hHyper hExc sigma hprime Φ hΦ
  refine ⟨τ, t, f, htf, hc, hf, s, ?_⟩
  intro A B E T
  refine ⟨?_, b, hb⟩
  intro g hg
  let z : (arithmeticFirstProjection π₂).toMonoidHom.ker :=
    ⟨E (A g), (firstEquivOfMarked_over_base sigma π₁ π₂ Φ hΦ (A g)).trans hg⟩
  have : CompactSpace (π₂).toMonoidHom.ker :=
    ProCGroups.ContinuousMonoidHom.compactSpace_ker π₂
  exact (hb g).trans (geometric_first_inner_trivial π₂ b z)

/-- Over a prime field the scalar twist is trivial. -/
theorem primeField_tameMixed_hyperbolic_reconstruction
    (p : ℕ) (hp : p.Prime) (hcard : Nat.card k = p)
    (hHyper : 2 < 2 * g₁ + Nat.card B₁)
    (hExc : (g₁, Nat.card B₁) ≠ (1, 1))
    (sigma : Set ℕ) (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a) :
    let first₁ := (arithmeticFirstMk (π₁).toMonoidHom.ker).comp (tameProjection c₁ j₁ x₁)
    let first₂ := (arithmeticFirstMk (π₂).toMonoidHom.ker).comp (tameProjection c₂ j₂ x₂)
    let expected := firstEquivOfMarked sigma π₁ π₂ Φ hΦ
    ∃ (T : C₁ ≅ C₂) (F : X₁ ≅ X₂),
      j₁ ≫ T.hom = F.hom ≫ j₂ ∧ (T.hom ≫ c₂ = c₁) ∧
      (F.hom ≫ (j₂ ≫ c₂) = j₁ ≫ c₁) ∧
      ∃ (s : fiber (x₁ ≫ F.hom) ≅ fiber x₂)
        (b : (arithmeticFirstProjection π₂).toMonoidHom.ker),
        ∀ u : π₁ᵉᵗ(x₁), first₂ (continuousConjAut s (fundamentalGroupHom F.hom x₁ u)) =
          b.val⁻¹ * expected (first₁ u) * b.val := by
  intro first₁ first₂ expected
  have hscalar (τ : k ≃+* k) : τ = RingEquiv.refl k := by
    let : NeZero p := ⟨hp.ne_zero⟩
    let : Fintype k := Fintype.ofFinite k
    let e := ZMod.ringEquivOfPrime k hp (Nat.card_eq_fintype_card.symm.trans hcard)
    ext a
    obtain ⟨z, rfl⟩ := e.surjective a
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective z
    simp only [map_natCast]
  have hid : Spec.map (CommRingCat.ofHom (RingEquiv.refl k).toRingHom) = 𝟙 (Spec (.of k)) :=
    Spec.map_id _
  obtain ⟨τ, T, F, hT, hc, hf, s, -, hreal⟩ :=
    finiteField_tame_mixed_hyperbolic_reconstruction
      k κ c₁ c₂ j₁ j₂ hHyper hExc sigma hprime Φ hΦ
  have hτ := hscalar τ
  subst τ
  rw [hid, Category.comp_id] at hc hf
  exact ⟨T, F, hT.symm, hc, hf, s, hreal⟩

end EtaleFundamentalGroups.Tame
