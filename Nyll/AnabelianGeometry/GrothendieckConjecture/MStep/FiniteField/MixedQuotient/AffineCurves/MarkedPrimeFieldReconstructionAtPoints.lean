/-
This file is part of NYLL. Released under the Apache 2.0 license described in LICENSE.
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.AffineCurves.MarkedGeometricSchemeRealization
public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricFiberMarkedTransport

/-! # Prime-field reconstruction on the specified arithmetic fibres -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.PreGaloisCategory
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.FiniteField
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

private theorem tameArithmeticBasepointChange_over_base
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosure k κ] [IsSepClosure k κ]
    {C X : Scheme} [IsIntegral C] [IsIntegral X]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] (j : X ⟶ C) [IsOpenImmersion j]
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ X) (t : fiber x ≅ fiber y)
    (ht : ∀ g : π₁ᵉᵗ(x),
      arithmeticFundamentalGroupHom k κ (j ≫ c) y (continuousConjAut t g) =
        arithmeticFundamentalGroupHom k κ (j ≫ c) x g) :
    ∀ g, tameArithmeticProjection k κ c j y (tameBasepointChange c j t g) =
      tameArithmeticProjection k κ c j x g := by
  intro g
  obtain ⟨g, rfl⟩ := tameProjection_surjective c j x g
  rw [tameBasepointChange_projection, tameArithmeticProjection_apply_projection,
    tameArithmeticProjection_apply_projection]
  exact ht g

private theorem kernelMap_eq_of_markedEquiv
    {P Q Γ : Type*} [Group P] [Group Q] [Group Γ]
    [TopologicalSpace P] [TopologicalSpace Q]
    (p : P →* Γ) (q : Q →* Γ) (e : P ≃ₜ* Q) (he : ∀ x, q (e x) = p x) :
    p.ker.map e.toMonoidHom = q.ker := by
  have h : q.comp e.toMonoidHom = p := MonoidHom.ext he
  rw [← h, ← MonoidHom.comap_ker]
  exact Subgroup.map_comap_eq_self_of_surjective e.surjective q.ker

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

local notation "B₂" => GeometricBoundaryPoint k κ c₂ j₂

variable {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  (x₁ : Spec (.of Ω₁) ⟶ X₁) (x₂ : Spec (.of Ω₂) ⟶ X₂)

local notation "π₁" => tameArithmeticProjection k κ c₁ j₁ x₁
local notation "π₂" => tameArithmeticProjection k κ c₂ j₂ x₂

/-- Prime-field reconstruction on the specified arithmetic fibres gives
the actual first-quotient comparison there. -/
theorem exists_primeField_tameMixed_curve_isomorphism_at_points
    (p : ℕ) (hp : p.Prime) (hcard : Nat.card k = p)
    (sigma : Set ℕ) (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hr : 3 ≤ Nat.card B₁) :
    let p₁ := π₁
    let p₂ := π₂
    ∀ (Φ : ArithmeticQuotient sigma p₁.ker ≃ₜ* ArithmeticQuotient sigma p₂.ker)
      (hΦ : ∀ a, arithmeticProjection sigma p₂ (Φ a) = arithmeticProjection sigma p₁ a),
    let first₁ := (arithmeticFirstMk p₁.ker).comp (tameProjection c₁ j₁ x₁)
    let first₂ := (arithmeticFirstMk p₂.ker).comp (tameProjection c₂ j₂ x₂)
    let expected := firstEquivOfMarked sigma p₁ p₂ Φ hΦ
    ∃ (T : C₁ ≅ C₂) (F : X₁ ≅ X₂),
      j₁ ≫ T.hom = F.hom ≫ j₂ ∧ T.hom ≫ c₂ = c₁ ∧ F.hom ≫ (j₂ ≫ c₂) = j₁ ≫ c₁ ∧
      ∃ (s : fiber (x₁ ≫ F.hom) ≅ fiber x₂)
        (b : (arithmeticFirstProjection p₂).ker),
        ∀ u : π₁ᵉᵗ(x₁), first₂ (continuousConjAut s (fundamentalGroupHom F.hom x₁ u)) =
          b.val⁻¹ * expected (first₁ u) * b.val := by
  intro p₁ p₂ Φ hΦ first₁ first₂ expected
  let z₁ := X₁.genericExtensionMorphism (SeparableClosure X₁.functionField)
  let z₂ := X₂.genericExtensionMorphism (SeparableClosure X₂.functionField)
  let ρ₁ := tameArithmeticProjection k κ c₁ j₁ z₁
  let ρ₂ := tameArithmeticProjection k κ c₂ j₂ z₂
  obtain ⟨t₁, ht₁⟩ := exists_arithmetic_preserving_fiberIso k κ (j₁ ≫ c₁) x₁ z₁
  obtain ⟨t₂, ht₂⟩ := exists_arithmetic_preserving_fiberIso k κ (j₂ ≫ c₂) x₂ z₂
  let e₁ := tameBasepointChange c₁ j₁ t₁
  let e₂ := tameBasepointChange c₂ j₂ t₂
  have he₁ := tameArithmeticBasepointChange_over_base k κ c₁ j₁ x₁ z₁ t₁ ht₁
  have he₂ := tameArithmeticBasepointChange_over_base k κ c₂ j₂ x₂ z₂ t₂ ht₂
  have hK₁ := kernelMap_eq_of_markedEquiv p₁.toMonoidHom ρ₁.toMonoidHom e₁ he₁
  have hK₂ := kernelMap_eq_of_markedEquiv p₂.toMonoidHom ρ₂.toMonoidHom e₂ he₂
  let eMixed₁ := arithmeticCongr sigma p₁.ker ρ₁.ker e₁ hK₁
  let eMixed₂ := arithmeticCongr sigma p₂.ker ρ₂.ker e₂ hK₂
  have heMixed₁ := arithmeticCongr_over_base sigma p₁ ρ₁ e₁ hK₁ he₁
  have heMixed₂ := arithmeticCongr_over_base sigma p₂ ρ₂ e₂ hK₂ he₂
  let Ψ := (eMixed₁.symm.trans Φ).trans eMixed₂
  have hΨ (u) : arithmeticProjection sigma ρ₂ (Ψ u) = arithmeticProjection sigma ρ₁ u := by
    change arithmeticProjection sigma ρ₂ (eMixed₂ (Φ (eMixed₁.symm u))) = _
    rw [heMixed₂, hΦ, ← heMixed₁, eMixed₁.apply_symm_apply]
  obtain ⟨⟨T, F⟩, ⟨hT, hbT, hbF, s₀, b₀, hIso⟩, _⟩ :=
    primeField_tameMixed_unique_curve_isomorphism k κ c₁ c₂ j₁ j₂ p hp hcard sigma hprime hr Ψ hΨ
  let A₁ := arithmeticFirstCongr p₁.ker ρ₁.ker e₁ hK₁
  let A₂ := arithmeticFirstCongr p₂.ker ρ₂.ker e₂ hK₂
  let ψ := firstEquivOfMarked sigma ρ₁ ρ₂ Ψ hΨ
  have hψ (v : ArithmeticFirstQuotient p₁.ker) : ψ (A₁ v) = A₂ (expected v) := by
    obtain ⟨a, rfl⟩ := firstProjection_surjective p₁.ker sigma v
    change ψ (A₁ (firstProjection p₁.ker sigma a)) =
      A₂ (firstEquivOfMarked sigma p₁ p₂ Φ hΦ (firstProjection p₁.ker sigma a))
    rw [← arithmeticCongr_firstProjection sigma p₁.ker ρ₁.ker e₁ hK₁,
      firstEquivOfMarked_firstProjection, firstEquivOfMarked_firstProjection,
      ← arithmeticCongr_firstProjection sigma p₂.ker ρ₂.ker e₂ hK₂]
    exact congrArg (firstProjection ρ₂.ker sigma)
      (congrArg (eMixed₂ ∘ Φ) (eMixed₁.symm_apply_apply a))
  have hA₂ (v : ArithmeticFirstQuotient p₂.ker) :
      arithmeticFirstProjection ρ₂ (A₂ v) = arithmeticFirstProjection p₂ v := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel p₂.ker) v
    exact he₂ g
  let b : (arithmeticFirstProjection p₂).ker :=
    ⟨A₂.symm b₀.val, (hA₂ _).symm.trans ((congrArg (arithmeticFirstProjection ρ₂)
      (A₂.apply_symm_apply b₀.val)).trans b₀.property)⟩
  let t := fiberIsoPushAlong F.hom x₁ z₁ t₁
  let s := (t ≪≫ s₀) ≪≫ t₂.symm
  have hs : s ≪≫ t₂ = t ≪≫ s₀ := by
    apply Iso.ext
    simp only [s, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h₁ (u) : A₁ (first₁ u) = arithmeticFirstMk ρ₁.ker
      (tameProjection c₁ j₁ z₁ (continuousConjAut t₁ u)) :=
    congrArg (arithmeticFirstMk ρ₁.ker) (tameBasepointChange_projection c₁ j₁ t₁ u)
  have h₂ (u) : A₂ (first₂ u) = arithmeticFirstMk ρ₂.ker
      (tameProjection c₂ j₂ z₂ (continuousConjAut t₂ u)) :=
    congrArg (arithmeticFirstMk ρ₂.ker) (tameBasepointChange_projection c₂ j₂ t₂ u)
  refine ⟨T, F, hT, hbT, hbF, s, b, ?_⟩
  intro u
  apply A₂.injective
  have hPath : continuousConjAut t₂ (continuousConjAut s (fundamentalGroupHom F.hom x₁ u)) =
      continuousConjAut s₀ (fundamentalGroupHom F.hom z₁ (continuousConjAut t₁ u)) := by
    change t₂.conjAut (s.conjAut (fundamentalGroupHom F.hom x₁ u)) =
      s₀.conjAut (fundamentalGroupHom F.hom z₁ (t₁.conjAut u))
    rw [← Iso.trans_conjAut s t₂, hs, Iso.trans_conjAut t s₀]
    exact congrArg s₀.conjAut (fundamentalGroupHom_conjAut F.hom x₁ z₁ t₁ u)
  have hb : A₂ b.val = b₀.val := A₂.apply_symm_apply _
  rw [h₂, hPath, map_mul, map_mul, map_inv, hb, ← hψ, h₁]
  exact hIso (continuousConjAut t₁ u)

end EtaleFundamentalGroups.Tame
