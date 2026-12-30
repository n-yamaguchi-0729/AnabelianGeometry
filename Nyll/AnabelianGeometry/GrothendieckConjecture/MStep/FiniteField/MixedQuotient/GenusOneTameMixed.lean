/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricAbelKernel
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricGenusOneField
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricPointRealizationOfPlaces
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedEquivariantAbelDiagram
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.AffineCurves.MarkedGeometricSchemeRealization
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.MarkedPointFirstRealization
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedTameType
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OuterUnivMixedComparison

/-! # Finite-field mixed reconstruction in type (1,2), including characteristic two -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory
open AlgebraicCurve AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration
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

local notation "D₁" => Subtype.val (Sigma.snd (tameBoundaryRelativeDivisor c₁ j₁))
local notation "D₂" => Subtype.val (Sigma.snd (tameBoundaryRelativeDivisor c₂ j₂))
local notation "hD₁" => Subtype.property (Sigma.snd (tameBoundaryRelativeDivisor c₁ j₁))
local notation "hD₂" => Subtype.property (Sigma.snd (tameBoundaryRelativeDivisor c₂ j₂))

/-- The first arithmetic action is realized by a semilinear isomorphism
of the compactifications carrying the two missing points to the boundary. -/
theorem finiteField_tameMixed_firstRealization_of_type_one_two
    (sigma : Set ℕ) (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (htype : (SmoothProperCurve.geometricGenus k c₁, Nat.card B₁) = (1, 2))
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
  let _ : Fintype k := Fintype.ofFinite k
  have : Field.FG k := ⟨⟨Finset.univ, by rw [Finset.coe_univ, Subfield.closure_univ]⟩⟩
  have hg : SmoothProperCurve.geometricGenus k c₁ = 1 := congrArg Prod.fst htype
  have hr : Nat.card B₁ = 2 := congrArg Prod.snd htype
  have hHyp : 2 < 2 * SmoothProperCurve.geometricGenus k c₁ + Nat.card B₁ := by
    rw [hg, hr]
    decide
  have hnum := (tameMarked_hyperbolic_iff_and_type
    k κ c₁ c₂ j₁ j₂ x₁ x₂ sigma Set.univ (Set.subset_univ _) hprime
    (TwoPrimeSet.outerUnivEquivOfMixed sigma π₁ π₂ Φ)
    (TwoPrimeSet.outerUnivEquivOfMixed_over_base sigma π₁ π₂ Φ hΦ)).2 hHyp
  obtain ⟨w, hs, hw, -, ψ, ⟨-, hψ, -⟩, -⟩ :=
    exists_markedEquivariantAbelDiagram_of_hyperbolic
      k κ c₁ c₂ j₁ j₂ sigma Φ hΦ hprime hHyp
  have hk := geometricJacobianPic0Kernel_iff_of_equivariant_abel
    κ c₁ c₂ j₁ j₂ D₁ D₂ hD₁ hD₂ w ψ hψ hw
  obtain ⟨e, σ, φ, he, hc, ho⟩ := exists_geometricGenusOneFieldRealization
    κ c₁ c₂ j₁ j₂ D₁ D₂ hD₁ hD₂ w ψ hψ hk hg (congrArg Prod.fst hnum) hr
  exact finiteField_tameMixed_firstRealization_of_points
    k κ c₁ c₂ j₁ j₂ sigma Φ hΦ w hs hw
    (geometricPointRealization_of_semilinear_placeEquiv
      κ c₁ c₂ j₁ j₂ D₁ D₂ hD₁ hD₂ w e he σ φ hc ho)

/-- The coefficient action is trivial over a prime field. This covers both
the three-boundary theorem and the new twice-punctured genus-one case. -/
theorem primeField_tameMixed_firstRealization_of_three_or_type_one_two
    (p : ℕ) (hp : p.Prime) (hcard : Nat.card k = p)
    (sigma : Set ℕ) (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hr : 3 ≤ Nat.card B₁ ∨
      (SmoothProperCurve.geometricGenus k c₁, Nat.card B₁) = (1, 2))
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
  rcases hr with h | h
  · obtain ⟨⟨T, F⟩, hTF, -⟩ :=
      primeField_tameMixed_unique_curve_isomorphism k κ c₁ c₂ j₁ j₂ p hp hcard sigma hprime h Φ hΦ
    exact ⟨T, F, hTF⟩
  obtain ⟨τ, T, F, hT, hc, hf, hreal⟩ :=
    finiteField_tameMixed_firstRealization_of_type_one_two k κ c₁ c₂ j₁ j₂ sigma hprime h Φ hΦ
  have hτ := hscalar τ
  subst τ
  rw [hid, Category.comp_id] at hc hf
  exact ⟨T, F, hT.symm, hc, hf, hreal⟩

end EtaleFundamentalGroups.Tame
