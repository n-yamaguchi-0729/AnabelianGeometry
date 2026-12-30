module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.KernelRigidity
public import Nyll.ProCGroups.CrowellExactSequence.Applications.ActualFreeProPBasisOuterRigidity
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.CurveCuspConjugacy

/-!
# Geometric inner rigidity of the split genus-zero arithmetic quotient

An arithmetic automorphism over the original Galois group commutes with every
arithmetic conjugation on the geometric quotient up to geometric inner
conjugation. A rational cusp supplies the arithmetic lift and the two
cyclotomic formulas. The resulting IA rigidity on the geometric quotient and
its center-freeness determine the arithmetic automorphism up to the same
geometric inner conjugation.
-/

public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open CategoryTheory.PreGaloisCategory SchemeTheory EtaleFundamentalGroups.Inertia
open EtaleFundamentalGroups AlgebraicGeometry.SmoothProperCurve
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open ProCGroups.FiniteStepSolvableQuotients ProCGroups.Completion ProCGroups.FreeProC
open AnabelianGeometry.GeometricFundamentalGroup AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration
attribute [local instance] placeBaseAmbientAlgebra placeBaseAmbientTower
  placeConstantAmbientTower proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace
  actualCurveConjugacySMulRatFunc actualConjugacyAbelianTDS actualConjugacyMetabelianTDS
  compactActualConjugacyKernel

open scoped RatFunc
attribute [local instance] Polynomial.algebra

private theorem kernel_outer_commute_of_over_quotient
    {A G Γ : Type*} [Group A] [TopologicalSpace A] [Group G] [TopologicalSpace G] [Group Γ]
    (q : A →* Γ) (E : G ≃ₜ* q.ker) (Φ : OverQuotientEquiv q q)
    (γ : A) (φ : G ≃ₜ* G)
    (hφ : ∀ z, (E (φ z) : A) = γ * (E z : A) * γ⁻¹) :
    let ψ := (E.trans (kernelContinuousMulEquiv Φ.val q q Φ.property)).trans E.symm
    Commute (MulAut.toOuter G φ.toMulEquiv) (MulAut.toOuter G ψ.toMulEquiv) := by
  intro ψ
  let c : q.ker := ⟨γ * (Φ.val γ)⁻¹, by
    change q (γ * (Φ.val γ)⁻¹) = 1
    rw [map_mul, map_inv, Φ.property, mul_inv_cancel]⟩
  let d : G := E.symm c
  have hd : (E d : A) = γ * (Φ.val γ)⁻¹ :=
    congrArg Subtype.val (E.apply_symm_apply c)
  have hψ (z : G) : (E (ψ z) : A) = Φ.val (E z : A) :=
    congrArg Subtype.val (E.apply_symm_apply
      (kernelContinuousMulEquiv Φ.val q q Φ.property (E z)))
  apply (MulAut.commute_toOuter_iff φ.toMulEquiv ψ.toMulEquiv).mpr
  refine ⟨d, fun z => ?_⟩
  change φ (ψ z) = d * ψ (φ z) * d⁻¹
  apply E.injective
  apply Subtype.ext
  calc
    (E (φ (ψ z)) : A) = γ * Φ.val (E z : A) * γ⁻¹ := by rw [hφ, hψ]
    _ = (E d : A) * Φ.val (γ * (E z : A) * γ⁻¹) * (E d : A)⁻¹ := by
      rw [hd, map_mul, map_mul, map_inv]
      group
    _ = (E (d * ψ (φ z) * d⁻¹) : A) := by
      simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, hψ, hφ]

private theorem geometric_inner_of_kernel_inner
    {A G Γ : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group G] [TopologicalSpace G] [Group Γ]
    (q : A →* Γ) (E : G ≃ₜ* q.ker) (Φ : OverQuotientEquiv q q)
    (hcenter : Subgroup.center q.ker = ⊥) (d : G)
    (hd : ∀ z : G,
      ((E.trans (kernelContinuousMulEquiv Φ.val q q Φ.property)).trans E.symm) z =
        d * z * d⁻¹) :
    GeometricInnerRelated (OverQuotientEquiv.refl q) Φ := by
  apply geometricInnerRelated_of_kernel_conjugate
    (OverQuotientEquiv.refl q) Φ hcenter (E d : A) (E d).property
  intro n
  obtain ⟨z, rfl⟩ := E.surjective n
  change Φ.val (E z : A) = (E d : A) * (E z : A) * (E d : A)⁻¹
  calc
    Φ.val (E z : A) =
        (E (((E.trans (kernelContinuousMulEquiv Φ.val q q Φ.property)).trans E.symm) z) : A) :=
      (congrArg Subtype.val (E.apply_symm_apply
        (kernelContinuousMulEquiv Φ.val q q Φ.property (E z)))).symm
    _ = (E d : A) * (E z : A) * (E d : A)⁻¹ := by
      simp only [hd, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]

variable
    (k κ : Type) [Field k] [CharZero k] [Field κ] [CharZero κ] [IsAlgClosed κ]
    [Algebra k κ] [IsSepClosure k κ] [IsAlgClosure k κ]
    {C X₁ : Scheme} [IsIntegral C] [IsIntegral X₁]
    [CompactSpace X₁] [QuasiSeparatedSpace X₁]
    (c : C ⟶ Spec (.of k)) (i : X₁ ⟶ C)

variable
    [IsIntegral (Limits.pullback (specMap k κ) (i ≫ c))]
    [CompactSpace ↥(Limits.pullback (specMap k κ) (i ≫ c) : Scheme)]
    [ConnectedSpace ↥(Limits.pullback (specMap k κ) (i ≫ c) : Scheme)]
    (M : CurveModel κ (RatFunc κ))
    (eC : M.C ≅ Limits.pullback c (specMap k κ))
    (heC : eC.hom ≫ Limits.pullback.snd c (specMap k κ) = M.toBase)
    (j : (Limits.pullback (specMap k κ) (i ≫ c)) ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hproj : j ≫ eC.hom ≫ Limits.pullback.fst c (specMap k κ) = (Limits.pullback.snd (specMap k κ)
      (i ≫ c)) ≫ i)
    (hbase : j ≫ M.toBase = Limits.pullback.fst (specMap k κ) (i ≫ c))
    [Algebra (RatFunc κ) (Limits.pullback (specMap k κ) (i ≫ c)).functionField]
    (hfield : algebraMap (RatFunc κ) (Limits.pullback (specMap k κ) (i ≫ c)).functionField =
      (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    [Algebra (Limits.pullback (specMap k κ) (i ≫ c)).functionField Ω] [Algebra (RatFunc κ) Ω]
    [IsScalarTower (RatFunc κ) (Limits.pullback (specMap k κ) (i ≫ c)).functionField Ω]
    [IsSepClosure (Limits.pullback (specMap k κ) (i ≫ c)).functionField Ω]
    [IsSepClosure (RatFunc κ) Ω]
    [∀ p : M.openBoundaryPlaces j, Algebra p.val.toValuationSubring Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower p.val.toValuationSubring (RatFunc κ) Ω]
    [Algebra κ Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower κ p.val.toValuationSubring Ω]
    (Q : ∀ p : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω))
    [∀ p, (Q p).IsMaximal]
    [Finite (M.openBoundaryPlaces j)] [Nontrivial (M.openBoundaryPlaces j)]

attribute [local instance] actualCurveConjugacyCurve

variable
    [Algebra (RatFunc k) Ω] [IsScalarTower (RatFunc k) (RatFunc κ) Ω]
    [Algebra k Ω] [IsScalarTower k κ Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsScalarTower κ (RatFunc κ) Ω]
    [IsGalois (RatFunc k) Ω] [Algebra.IsAlgebraic (RatFunc κ) Ω]
    [IsSepClosure (RatFunc k) Ω]
    (V : Place k (RatFunc k)) (hV : V.IsRational)
    [Algebra V.toValuationSubring Ω]
    [IsScalarTower V.toValuationSubring (RatFunc k) Ω]

variable
    [IsNormalIntegral (Limits.pullback (specMap k κ) (i ≫ c) : Scheme)]
    [IsLocallyNoetherian (Limits.pullback (specMap k κ) (i ≫ c) : Scheme)]
    [QuasiCompact j] [QuasiSeparated j]
    [Algebra κ (Limits.pullback (specMap k κ) (i ≫ c)).functionField]
    [IsScalarTower κ (RatFunc κ) (Limits.pullback (specMap k κ) (i ≫ c)).functionField]
    [IsScalarTower κ (Limits.pullback (specMap k κ) (i ≫ c)).functionField Ω]


include eC heC hproj hbase hV hj hfield Q in
/-- A marked arithmetic automorphism of the split genus-zero pro-p metabelian
quotient acting trivially on its geometric abelianization is geometric inner. -/
theorem actual_genusZero_arithmeticProPMetabelian_inner_of_IA
    (hπ : DenseRange (eC.hom ≫ Limits.pullback.fst c (specMap k κ)))
    (e0 : RatFunc k ≃+* C.functionField)
    (hchart : ∀ x : RatFunc k,
      (eC.hom ≫ Limits.pullback.fst c (specMap k κ)).denseFieldMap hπ (e0 x) =
        M.ffEquiv (algebraMap (RatFunc k) (RatFunc κ) x))
    (p : M.openBoundaryPlaces j)
    (hord : ∀ x : RatFunc k,
      p.val.ord (algebraMap (RatFunc k) (RatFunc κ) x) = V.ord x)
    (jgeom : Spec (.of (RatFunc κ)) ⟶ (Limits.pullback (specMap k κ) (i ≫ c)))
    (jarith : Spec (.of (RatFunc k)) ⟶ X₁)
    (hchartpoint : ((Limits.pullback (specMap k κ) (i ≫ c)).genericExtensionMorphism Ω) ≫ 𝟙
      (Limits.pullback (specMap k κ) (i ≫ c)) =
      Spec.map (CommRingCat.ofHom (algebraMap (RatFunc κ) Ω)) ≫ jgeom)
    (hpoint : (Spec.map (CommRingCat.ofHom (algebraMap (RatFunc κ) Ω)) ≫ jgeom) ≫
      (Limits.pullback.snd (specMap k κ) (i ≫ c)) =
      Spec.map (CommRingCat.ofHom (algebraMap (RatFunc k) Ω)) ≫ jarith)
    (hbasearith : (Spec.map (CommRingCat.ofHom (algebraMap (RatFunc k) Ω)) ≫ jarith) ≫
      (i ≫ c) = Spec.map (CommRingCat.ofHom (algebraMap k Ω)))
    (hthree₁ : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    (hrational : ∀ v : M.openBoundaryPlaces j, ∃ W : Place k (RatFunc k),
      W.IsRational ∧ ∀ a : RatFunc k,
        v.val.ord (algebraMap (RatFunc k) (RatFunc κ) a) = W.ord a)
    (hfg : Field.FG k) (ell : ℕ) [Fact ell.Prime] :
    let xi := ((Limits.pullback (specMap k κ) (i ≫ c) : Scheme)).genericExtensionMorphism Ω
    let G := Aut (fiber xi)
    let P := G ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) G
    let q := arithmeticFundamentalGroupHom k κ (i ≫ c)
      (xi ≫ Limits.pullback.snd (specMap k κ) (i ≫ c))
    let r := (arithmeticProPMetabelianProjection ell q).toMonoidHom
    ∀ Φ : OverQuotientEquiv r r,
      let E := geometricProPMetabelianKernelEquiv k κ X₁ (i ≫ c) xi ell
      let ψ := (E.trans (kernelContinuousMulEquiv Φ.val r r Φ.property)).trans E.symm
      (∀ z : MaxSolvQuot P 2,
        metabelianAbelianProjection P (ψ z) = metabelianAbelianProjection P z) →
      GeometricInnerRelated (OverQuotientEquiv.refl r) Φ := by
  intro xi G P q r Φ E ψ hψ
  let π : G →ₜ* P := ContinuousMonoidHom.quotientMk
    (proCResidualCore (FiniteGroupClass.pGroup ell) G)
  obtain ⟨σ, hσ⟩ := KummerTheory.exists_infiniteOrder_cyclotomic_in_closure_of_fg
    k κ hfg ell
  obtain ⟨γ, hlabel, haction⟩ := actual_rationalCusp_geometricMetabelian_cyclotomic
    k κ c i M eC heC j hj hproj hbase hfield Q V hV hπ e0 hchart p hord
    jgeom jarith hchartpoint hpoint hbasearith hthree₁ ell σ
  obtain ⟨w, hwp⟩ := exists_ne p
  have hπmax : IsMaximalProCQuotient (FiniteGroupClass.pGroup ell) π.toMonoidHom :=
    isMaximalProCQuotient_residualCore
      (FiniteGroupClass.pGroup_formation ell) (FiniteGroupClass.pGroup_hereditary ell)
  obtain ⟨I, μ, hcard, hμ, b, hgen⟩ := exists_freeProPBasis_generating_boundaryInertia
    M j hj hfield p w hwp.symm (Q p) ell P π hπmax
  let φ := geometricProPMetabelianConjugation k κ X₁ (i ≫ c) xi ell γ
  have hφ (z : MaxSolvQuot P 2) : metabelianAbelianProjection P (φ z) =
      padicPowerHom ell
        (abelianization_hasPGroupOpenNormalBasis P ell hμ.hasOpenNormalBasisInClass)
        (metabelianAbelianProjection P z)
        (Multiplicative.ofAdd (cyclotomicCharacter κ ell σ.toRingEquiv : ℤ_[ell])) := by
    have hs := genusZero_geometricMetabelianConjugation_abelian_cyclotomic
      k κ c i M eC heC j hj hproj hbase hfield Q hπ e0 hchart hrational ell γ z
    have hs' : metabelianAbelianProjection P (φ z) =
        padicPowerHom ell
          (abelianization_hasPGroupOpenNormalBasis P ell hμ.hasOpenNormalBasisInClass)
          (metabelianAbelianProjection P z) (Multiplicative.ofAdd
            (cyclotomicCharacter κ ell
              (arithmeticProPMetabelianProjection ell q γ).toRingEquiv : ℤ_[ell])) := hs
    exact hs'.trans (congrArg (fun s : Gal(κ/k) => padicPowerHom ell
      (abelianization_hasPGroupOpenNormalBasis P ell hμ.hasOpenNormalBasisInClass)
      (metabelianAbelianProjection P z)
      (Multiplicative.ofAdd (cyclotomicCharacter κ ell s.toRingEquiv : ℤ_[ell]))) hlabel)
  have hmem : μ b ∈
      (genericPlaceInertia (Limits.pullback (specMap k κ) (i ≫ c)) p.val (Q p)).map
        π.toMonoidHom := by
    exact hgen.le
      ((Subgroup.zpowers (μ b)).le_topologicalClosure (Subgroup.mem_zpowers (μ b)))
  obtain ⟨g, hg, hgμ⟩ := hmem
  obtain ⟨t, ht⟩ := (boundaryPlaceInertiaLift_range M j hj hfield Q p).ge hg
  have hμt : π (boundaryPlaceInertiaLift M j hj hfield Q p t) = μ b :=
    (congrArg π ht).trans hgμ
  have hx : φ (toMaxSolvQuot P 2 (μ b)) =
      padicPowerHom ell
        (metabelian_hasPGroupOpenNormalBasis P ell hμ.hasOpenNormalBasisInClass)
        (toMaxSolvQuot P 2 (μ b))
        (Multiplicative.ofAdd (cyclotomicCharacter κ ell σ.toRingEquiv : ℤ_[ell])) := by
    rw [← hμt]
    exact haction t
  have houter : Commute (MulAut.toOuter (MaxSolvQuot P 2) φ.toMulEquiv)
      (MulAut.toOuter (MaxSolvQuot P 2) ψ.toMulEquiv) :=
    kernel_outer_commute_of_over_quotient r E Φ γ φ
      (geometricProPMetabelianConjugation_apply k κ X₁ (i ≫ c) xi ell γ)
  have hr : 2 ≤ 2 * genusFF κ (RatFunc κ) + (Nat.card (M.openBoundaryPlaces j) - 1) := by
    omega
  obtain ⟨d, hd⟩ := actualFreeProPBasis_IA_inner_of_commuting_outer_classes
    hμ hcard hr b φ ψ (cyclotomicCharacter κ ell σ.toRingEquiv) hσ hφ hψ hx houter
  have hcenter : Subgroup.center r.ker = ⊥ :=
    center_eq_bot_arithmeticProPMetabelianKernel k κ X₁ (i ≫ c) xi ell M j
      ⟨p.val, p.property⟩ hr
  exact geometric_inner_of_kernel_inner r E Φ hcenter d
    (fun z => (congrArg (fun e : MulAut (MaxSolvQuot P 2) => e z) hd).symm)

end AnabelianGeometry.WeightFiltration
