/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module


public import Nyll.AnabelianGeometry.WeightFiltration.SplitBoundaryGeometricGaloisAction
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CyclotomicBoundaryTate
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GeometricPrimaryGaloisRepresentation

/-! # Primary action on the actual split boundary classes -/

@[expose] public section

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicCurve
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open SchemeTheory EtaleFundamentalGroups.Inertia ProCGroups.Abelian NeronModelInfra
open AnabelianGeometry.ArithmeticIsomorphisms

open ProCGroups ProCGroups.ProC

namespace AnabelianGeometry.WeightFiltration

variable
    (k K : Type) [Field k] [Field K] [CharZero K] [IsAlgClosed K]
    [Algebra k K] [IsSepClosure k K]
    {C U : Scheme} [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of k)) (i : U ⟶ C)


variable
    [IsIntegral (Limits.pullback (specMap k K) (i ≫ c))] [CompactSpace ↑(Limits.pullback (specMap
      k K) (i ≫ c))]
    {F : Type} [Field F] [Algebra K F]
    (M : CurveModel K F)
    (eC : M.C ≅ pullback c (specMap k K))
    (heC : eC.hom ≫ pullback.snd c (specMap k K) = M.toBase)
    (j : (Limits.pullback (specMap k K) (i ≫ c)) ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hproj : j ≫ eC.hom ≫ pullback.fst c (specMap k K) = pullback.snd (specMap k K) (i ≫ c) ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (specMap k K) (i ≫ c))
    [Algebra F (Limits.pullback (specMap k K) (i ≫ c)).functionField]
    (hfield : algebraMap F (Limits.pullback (specMap k K) (i ≫ c)).functionField =
      (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra (Limits.pullback (specMap k K) (i ≫ c)).functionField Ω]
      [Algebra F Ω]
    [IsScalarTower F (Limits.pullback (specMap k K) (i ≫ c)).functionField Ω]
    [IsSepClosed Ω] [IsSepClosure (Limits.pullback (specMap k K) (i ≫ c)).functionField Ω]
      [IsSepClosure F Ω]
    [∀ p : M.openBoundaryPlaces j, Algebra p.val.toValuationSubring Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower p.val.toValuationSubring F Ω]
    [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower K p.val.toValuationSubring Ω]
    (Q : ∀ p : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω))
    [∀ p, (Q p).IsMaximal]

include eC heC hproj hbase in
/-- The split boundary Tate map is equivariant for the corrected primary action. -/
theorem splitBoundary_primary_action_conjugateLabel :
    let η := Spec.map (CommRingCat.ofHom (algebraMap (Limits.pullback (specMap k K) (i ≫
      c)).functionField Ω))
    let xi := η ≫ (Limits.pullback (specMap k K) (i ≫ c)).fromSpecStalk (genericPoint
      (↑(Limits.pullback (specMap k K) (i ≫ c)) : Type))
    ∀ (_hcoef : xi ≫ pullback.fst (specMap k K) (i ≫ c) = ξ K Ω)
      (hactualBase : (xi ≫ pullback.snd (specMap k K) (i ≫ c)) ≫ (i ≫ c) = ξ k Ω),
    (∀ p : M.openBoundaryPlaces j,
      ∃ (mark : SchemeHomOver (𝟙 (Spec (.of k))) c)
        (x : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase),
        M.pointEquivPlace x = p.val ∧
        x.val ≫ eC.hom ≫ pullback.fst c (specMap k K) = specMap k K ≫ mark.val) →
    let δ := coefficientProjectionConjugator k K Ω (i ≫ c)
      (xi ≫ pullback.snd (specMap k K) (i ≫ c)) hactualBase
    ∀ (q : ℕ) [Fact q.Prime],
    let ρ := geometricPrimaryGaloisRepresentation k K (i ≫ c) xi q
      (ContinuousMulEquiv.refl (AbelianProPQuotient q (π₁ᵉᵗ(xi))))
    ∀ (σ : K ≃ₐ[k] K) (p : M.openBoundaryPlaces j),
      (cyclotomicBoundaryLinear K q (boundaryPlaceInertiaHom M j hj hfield Q p)).comp
        (TateModule.rep q (Additive Kˣ) Gal(K/k) σ) =
      (ρ (δ * σ * δ⁻¹)).comp
        (cyclotomicBoundaryLinear K q (boundaryPlaceInertiaHom M j hj hfield Q p)) := by
  intro η xi hcoef hactualBase hsplit δ q _ ρ σ p
  let b := boundaryPlaceInertiaHom M j hj hfield Q p
  let A := geometricAbelianGaloisContinuousAut k K U (i ≫ c) xi (δ * σ * δ⁻¹)
  have h := splitBoundary_geometric_root_action_conjugateLabel
    k K c i M eC heC j hj hproj hbase hfield Q hcoef hactualBase hsplit σ p
  apply LinearMap.ext
  intro t
  apply Additive.toMul.injective
  change (cyclotomicBoundaryLinear K q b (TateModule.rep q (Additive Kˣ) Gal(K/k) σ t)).toMul =
    (ρ (δ * σ * δ⁻¹) (cyclotomicBoundaryLinear K q b t)).toMul
  rw [geometricPrimaryGaloisRepresentation_toMul]
  change (cyclotomicBoundaryLinear K q b (TateModule.rep q (Additive Kˣ) Gal(K/k) σ t)).toMul =
    residualQuotientContinuousMulEquiv (FiniteGroupClass.pGroup_hereditary q) A
      (cyclotomicBoundaryLinear K q b t).toMul
  exact cyclotomicBoundaryLinear_coeff K q σ b b A h t

include eC heC hproj hbase in
/-- Each original split boundary Tate map is equivariant for the primary action. -/
theorem splitBoundary_primary_action_of_alignedComparison :
    let η := Spec.map (CommRingCat.ofHom (algebraMap (Limits.pullback (specMap k K) (i ≫
      c)).functionField Ω))
    let xi := η ≫ (Limits.pullback (specMap k K) (i ≫ c)).fromSpecStalk (genericPoint
      (↑(Limits.pullback (specMap k K) (i ≫ c)) : Type))
    ∀ (_hcoef : xi ≫ pullback.fst (specMap k K) (i ≫ c) = ξ K Ω)
      (hactualBase : (xi ≫ pullback.snd (specMap k K) (i ≫ c)) ≫ (i ≫ c) = ξ k Ω)
      (_halign : fieldFiberExtensionIso k K Ω ≪≫
        (eqToIso (congrArg fiber hactualBase)).symm =
          ((nonempty_fiber_iso
            ((xi ≫ pullback.snd (specMap k K) (i ≫ c)) ≫ (i ≫ c))
            (ξ k K)).some).symm),
    (∀ p : M.openBoundaryPlaces j,
      ∃ (mark : SchemeHomOver (𝟙 (Spec (.of k))) c)
        (x : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase),
        M.pointEquivPlace x = p.val ∧
        x.val ≫ eC.hom ≫ pullback.fst c (specMap k K) = specMap k K ≫ mark.val) →
    ∀ (q : ℕ) [Fact q.Prime],
    let ρ := geometricPrimaryGaloisRepresentation k K (i ≫ c) xi q
      (ContinuousMulEquiv.refl (AbelianProPQuotient q (π₁ᵉᵗ(xi))))
    ∀ (σ : K ≃ₐ[k] K) (p : M.openBoundaryPlaces j),
      (cyclotomicBoundaryLinear K q (boundaryPlaceInertiaHom M j hj hfield Q p)).comp
        (TateModule.rep q (Additive Kˣ) Gal(K/k) σ) =
      (ρ σ).comp (cyclotomicBoundaryLinear K q (boundaryPlaceInertiaHom M j hj hfield Q p)) := by
  intro η xi hcoef hactualBase halign hsplit q _ ρ σ p
  let p₀ := pullback.snd (specMap k K) (i ≫ c)
  have H := splitBoundary_primary_action_conjugateLabel
    k K c i M eC heC j hj hproj hbase hfield Q hcoef hactualBase hsplit q σ p
  have hδ := coefficientProjectionConjugator_eq_one_of_aligned k K Ω
    (i ≫ c) (xi ≫ p₀) hactualBase halign
  dsimp only [p₀, xi, η] at hδ
  simpa only [hδ, _root_.one_mul, inv_one, _root_.mul_one] using H

end AnabelianGeometry.WeightFiltration
