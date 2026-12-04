/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.CyclotomicType
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.CurveArithmeticMetabelianKernel
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.MetabelianOuterSchemeIsomorphism
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PrimaryBoundarySeparation
public import Nyll.AnabelianGeometry.WeightFiltration.RetainedCandidateAllOpenTests
public import Nyll.ProCGroups.Abelian.MaximalProPAbelianization
public import Nyll.ProCGroups.Abelian.PrimaryBoundaryRelations
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.MetabelianAbelianEquivalence
public import Nyll.ProCGroups.ProC.MaximalQuotients.UniversalProperty

/-! # The cusp and normal generator of a metabelian cyclotomic element

This is the first recognition step of Proposition 5.4 of Naganori Yamaguchi,
*Metabelian geometry over hyperbolic curves*. The integral tests on the
original abelian covers find a unique cusp and a unique element of its
chosen inertia lift having the same nontrivial abelian class.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AlgebraicGeometry.SmoothProperCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open ProCGroups.Abelian.MixedAbelianProSigma AnabelianGeometry.GeometricFundamentalGroup
open AnabelianGeometry.CuspidalInertia NeronModelInfra SchemeTheory
open scoped commutatorElement

namespace AnabelianGeometry.WeightFiltration

attribute [local instance]
  placeBaseAmbientAlgebra placeBaseAmbientTower
  extendingPlaceAmbientAlgebra extendingPlaceAmbientTower
  placeConstantAmbientTower
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

variable
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ]
    [Algebra k κ] [IsSepClosure k κ]
    {C₀ X : Scheme} [IsIntegral X]
    [CompactSpace X] [QuasiSeparatedSpace X]
    (c₀ : C₀ ⟶ Spec (.of k))
    [IsProper c₀] [SmoothOfRelativeDimension 1 c₀] [GeometricallyIntegral c₀]
    (jX : X ⟶ C₀) [IsOpenImmersion jX]

variable
    [IsIntegral (Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme)] [IsNormalIntegral
      (Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme)] [IsLocallyNoetherian (Limits.pullback
      (specMap k κ) (jX ≫ c₀) : Scheme)]
    [ConnectedSpace (Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme)] [CompactSpace
      (Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme)]
    [Algebra κ ((Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme)).functionField] [IsCurveOver κ
      ((Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme)).functionField]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    [Algebra ((Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme)).functionField Ω] [IsSepClosure
      ((Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme)).functionField Ω]
    [Algebra κ Ω] [IsScalarTower κ ((Limits.pullback (specMap k κ) (jX ≫ c₀) :
      Scheme)).functionField Ω]
    (M : CurveModel κ ((Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme)).functionField)
    (jU : (Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme) ⟶ M.C) [IsOpenImmersion jU]
    [QuasiCompact jU] [QuasiSeparated jU]
    (hjU : DenseRange jU)
    (hfield : algebraMap ((Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme)).functionField
      ((Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme)).functionField =
      (jU.functionFieldMap hjU).comp M.ffEquiv.toRingHom)
    (hUbase : jU ≫ M.toBase = Limits.pullback.fst (specMap k κ) (jX ≫ c₀))
    (Qfamily : ∀ p : M.openBoundaryPlaces jU,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω))
    [hQfamily : ∀ p, (Qfamily p).IsMaximal]

local notation "retainedPoint" =>
  Scheme.genericExtensionMorphism (Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme) Ω

omit [CharZero k] [Field.FG k] [IsSepClosure k κ]
  [CompactSpace X] [QuasiSeparatedSpace X] [IsProper c₀] [SmoothOfRelativeDimension 1 c₀]
  [IsNormalIntegral (Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme)]
  [IsLocallyNoetherian (Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme)]
  [ConnectedSpace (Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme)]
  [QuasiCompact jU] [QuasiSeparated jU] in
/-- Each original retained inertia group injects into the abelianization,
and two distinct original cusp lines have trivial intersection. -/
theorem retainedCuspInertia_abelianization_properties
    (p : ℕ) [Fact p.Prime]
    {Q : Type 1} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (π : π₁ᵉᵗ(retainedPoint) →ₜ* Q)
    (hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom)
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces jU)) :
    let G := MaxSolvQuot Q 2
    let I := retainedCuspInertia k κ c₀ jX M jU hjU hfield Qfamily π
    (∀ s, Set.InjOn (TopologicalAbelianization.mk G) (I s : Set G)) ∧
      Pairwise fun s t =>
        Disjoint ((I s : Subgroup G).map (TopologicalAbelianization.mk G))
          ((I t : Subgroup G).map (TopologicalAbelianization.mk G)) := by
  classical
  intro G I
  let P := π₁ᵉᵗ(retainedPoint)
  let : TotallyDisconnectedSpace (TopologicalAbelianization P) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator P) (Subgroup.isClosed_closedCommutator P)
  let A := AbelianProPQuotient p P
  let R := (primeToRootsSystem κ κ).inverseLimit
  let N := proCResidualCore (FiniteGroupClass.pGroup p) R
  let q := QuotientGroup.mk' N
  let e : A ≃ₜ* TopologicalAbelianization G :=
    (maximalProPAbelianizationEquiv p π hπ).trans (metabelianAbelianizationEquiv Q)
  let m := (continuousToMaxSolvQuot Q 2).comp π
  let b (s : M.openBoundaryPlaces jU) : R →ₜ* P :=
    boundaryPlaceInertiaLift M jU hjU hfield Qfamily s
  let bA (s : M.openBoundaryPlaces jU) : R →ₜ* TopologicalAbelianization P :=
    boundaryPlaceInertiaHom M jU hjU hfield Qfamily s
  let χ (s : M.openBoundaryPlaces jU) : R ⧸ N →ₜ* A := primaryQuotientMap p (bA s)
  have hab (s : M.openBoundaryPlaces jU) (t : R) :
      e (χ s (q t)) = TopologicalAbelianization.mk G (m (b s t)) := by
    calc
      e (χ s (q t)) = e (AbelianProPQuotient.mk p P (b s t)) :=
        congrArg e (primaryQuotientMap_apply_mk p (bA s) t)
      _ = metabelianAbelianizationEquiv Q (TopologicalAbelianization.mk Q (π (b s t))) :=
        congrArg (metabelianAbelianizationEquiv Q)
          (maximalProPAbelianizationEquiv_apply_mk p π hπ (b s t))
      _ = _ := metabelianAbelianizationEquiv_apply_mk Q (π (b s t))
  have hrange (s : M.openBoundaryPlaces jU) :
      ((I s : Subgroup G) : Set G) = Set.range (m.comp (b s)) := by
    change (((genericPlaceInertia (Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme)
      s.val (Qfamily s)).map m.toMonoidHom : Subgroup G) : Set G) = _
    rw [← boundaryPlaceInertiaLift_range M jU hjU hfield Qfamily s]
    exact congrArg SetLike.coe (MonoidHom.range_comp m.toMonoidHom (b s).toMonoidHom).symm
  let : Fintype (M.openBoundaryPlaces jU) := (M.openBoundaryPlaces_finite jU).fintype
  have hcard : 3 ≤ Fintype.card (M.openBoundaryPlaces jU) := by
    simpa only [Nat.card_eq_fintype_card] using hthree
  have hother (s t : M.openBoundaryPlaces jU) :
      ∃ v : M.openBoundaryPlaces jU, v ≠ s ∧ v ≠ t := by
    have hlt : ({s, t} : Finset (M.openBoundaryPlaces jU)).card <
        (Finset.univ : Finset (M.openBoundaryPlaces jU)).card := by
      have h := Finset.card_le_two (a := s) (b := t)
      simp only [Finset.card_univ]
      omega
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨v, by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hv⟩
  constructor
  · intro s x hx y hy hxy
    change x ∈ ((I s : Subgroup G) : Set G) at hx
    change y ∈ ((I s : Subgroup G) : Set G) at hy
    rw [hrange s] at hx hy
    obtain ⟨t, rfl⟩ := hx
    obtain ⟨u, rfl⟩ := hy
    obtain ⟨v, hv, _⟩ := hother s s
    have hχ : Function.Injective (χ s) := primaryQuotientMap_injective p (bA s)
      (boundaryPlaceInertiaHom_injective_of_ne M jU hjU hfield Qfamily s v hv.symm)
    have heq : q t = q u := hχ (e.injective ((hab s t).trans (hxy.trans (hab s u).symm)))
    let f := ProCGroups.QuotientGroup.liftₜ N (m.comp (b s))
      (primaryResidual_le_proP_kernel p
        (metabelian_hasPGroupOpenNormalBasis Q p hπ.hasOpenNormalBasisInClass) (m.comp (b s)))
    exact congrArg f heq
  · intro s t hst
    rw [disjoint_iff, eq_bot_iff]
    rintro x ⟨⟨y, hy, rfl⟩, z, hz, he⟩
    change y ∈ ((I s : Subgroup G) : Set G) at hy
    change z ∈ ((I t : Subgroup G) : Set G) at hz
    rw [hrange s] at hy
    rw [hrange t] at hz
    obtain ⟨u, rfl⟩ := hy
    obtain ⟨v, rfl⟩ := hz
    obtain ⟨l, hls, hlt⟩ := hother s t
    have hsep : (χ s).toMonoidHom.range ⊓ (χ t).toMonoidHom.range = ⊥ :=
      primaryQuotientMap_range_inf_eq_bot p (bA s) (bA t)
        (boundaryPlaceInertiaHom_range_inf_eq_bot M jU hjU hfield Qfamily
          s t l hst hls.symm hlt.symm)
    have he' : χ t (q v) = χ s (q u) :=
      e.injective ((hab t v).trans (he.trans (hab s u).symm))
    have hmem : χ s (q u) ∈ (χ s).toMonoidHom.range ⊓ (χ t).toMonoidHom.range :=
      ⟨⟨q u, rfl⟩, ⟨q v, he'⟩⟩
    rw [hsep] at hmem
    apply Subgroup.mem_bot.mpr
    exact (hab s u).symm.trans ((congrArg e (Subgroup.mem_bot.mp hmem)).trans (map_one e))

include hjU hfield hUbase in
/-- A cyclotomic candidate determines its unique original cusp and its
normal generator. In particular its abelian class is nontrivial. -/
theorem retainedCandidate_exists_unique_cuspNormalGenerator
    (p : ℕ) [Fact p.Prime]
    {Q B : Type 1} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]
    (π : π₁ᵉᵗ(retainedPoint) →ₜ* Q)
    (hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom)
    (β : π₁ᵉᵗ(retainedPoint ≫ Limits.pullback.snd (specMap k κ) (jX ≫ c₀)) →ₜ* B)
    (hβsurj : Function.Surjective β) (qB : B →ₜ* Gal(κ/k))
    (hβ : ∀ γ, qB (β γ) =
      arithmeticFundamentalGroupHom k κ (jX ≫ c₀)
        (retainedPoint ≫ Limits.pullback.snd (specMap k κ) (jX ≫ c₀)) γ)
    (ι : MaxSolvQuot Q 2 →ₜ* B) (hι : Function.Injective ι)
    (hdiagram : ∀ g : π₁ᵉᵗ(retainedPoint),
      β (fundamentalGroupHom (Limits.pullback.snd (specMap k κ) (jX ≫ c₀)) retainedPoint g) =
        ι (toMaxSolvQuot Q 2 (π g)))
    (J : ClosedSubgroup B)
    (hN : IsOpen ((Subgroup.normalizer (J : Set B)).map qB.toMonoidHom : Set Gal(κ/k)))
    (ψ : (primeToRootsSystem κ κ).inverseLimit →ₜ* MaxSolvQuot Q 2)
    (hcycl : ∀ γ ∈ Subgroup.normalizer (J : Set B), ∀ t,
      ι (ψ (primeToRootsCoefficientMap κ κ (qB γ).toRingHom t)) =
        γ * ι (ψ t) * γ⁻¹)
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces jU))
    (z : MaxSolvQuot Q 2) (hz : z ≠ 1)
    (hgen : ψ.toMonoidHom.range = (Subgroup.zpowers z).topologicalClosure) :
    let G := MaxSolvQuot Q 2
    let I := retainedCuspInertia k κ c₀ jX M jU hjU hfield Qfamily π
    TopologicalAbelianization.mk G z ≠ 1 ∧
      ∃! ix : M.openBoundaryPlaces jU × G, ix.2 ∈ I ix.1 ∧
        TopologicalAbelianization.mk G ix.2 = TopologicalAbelianization.mk G z ∧
        z ∈ (Subgroup.normalClosure ({ix.2} : Set G)).topologicalClosure := by
  intro G I
  let r : Q →ₜ* G := continuousToMaxSolvQuot Q 2
  let : TotallyDisconnectedSpace G :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (topDerivedTop Q 2) (topDerivedTop_isClosedInst (G := Q) (m := 2))
  let : Finite (M.openBoundaryPlaces jU) := M.openBoundaryPlaces_finite jU
  have h2 : topDerivedTop G 2 = ⊥ :=
    (topDerived_map_eq_of_surj r (continuousToMaxSolvQuot_surjective Q 2)
      (closedCommutator_topDerived_map_isClosed_of_compact r) 2).symm.trans
      (QuotientGroup.map_mk'_self (topDerivedTop Q 2))
  have hmet (a : G) (ha : a ∈ Subgroup.closedCommutator G)
      (b : G) (hb : b ∈ Subgroup.closedCommutator G) : a * b = b * a := by
    have hcomm : ⁅a, b⁆ ∈ topDerivedTop G 2 :=
      Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator ha hb)
    rw [h2] at hcomm
    exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp hcomm)
  obtain ⟨hinj, hsep⟩ := retainedCuspInertia_abelianization_properties k κ c₀ jX
    M jU hjU hfield Qfamily p π hπ hthree
  apply (abelianCoverTests_iff_unique_cuspNormalGenerator
    (metabelian_hasPGroupOpenNormalBasis Q p hπ.hasOpenNormalBasisInClass)
    I hmet hinj hsep z hz).mp
  intro H hH hzH
  have hψH : ψ.toMonoidHom.range ≤ (H : Subgroup G) := by
    rw [hgen]
    exact (Subgroup.zpowers z).topologicalClosure_minimal (Subgroup.zpowers_le.mpr hzH)
      H.isClosed
  have hmem : z ∈ ψ.toMonoidHom.range := by
    rw [hgen]
    exact Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers z)
  obtain ⟨t, ht⟩ := hmem
  rw [← ht]
  exact retainedCandidate_mem_cuspNormalClosure_of_open_cover k κ c₀ jX
    M jU hjU hfield hUbase Qfamily p π hπ β hβsurj qB hβ ι hι hdiagram
    J hN ψ.toMonoidHom hcycl H hH hψH t

include hjU hfield hUbase in
/-- The first recognition conclusion of Proposition 5.4 for the original
arithmetic projection. The cusp label and element in the chosen inertia
lift are constructed from the nontrivial cyclotomic subgroup. -/
theorem cyclotomicType_exists_unique_cuspNormalGenerator
    (p : ℕ) [Fact p.Prime] (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces jU)) :
    let F := π₁ᵉᵗ(retainedPoint)
    let Q := F ⧸ proCResidualCore (FiniteGroupClass.pGroup p) F
    let : T2Space Q := inferInstanceAs
      (T2Space (F ⧸ proCResidualCore (FiniteGroupClass.pGroup p) F))
    let : TotallyDisconnectedSpace Q := inferInstanceAs
      (TotallyDisconnectedSpace (F ⧸ proCResidualCore (FiniteGroupClass.pGroup p) F))
    let G := MaxSolvQuot Q 2
    let π : F →ₜ* Q := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
    let q := arithmeticFundamentalGroupHom k κ (jX ≫ c₀)
      (retainedPoint ≫ Limits.pullback.snd (specMap k κ) (jX ≫ c₀))
    let a := arithmeticProPMetabelianProjection p q
    let e := geometricProPMetabelianKernelEquiv k κ X (jX ≫ c₀) retainedPoint p
    let : TotallyDisconnectedSpace G := ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (topDerivedTop Q 2) (topDerivedTop_isClosedInst (G := Q) (m := 2))
    let : TotallyDisconnectedSpace a.toMonoidHom.ker :=
      e.toHomeomorph.totallyDisconnectedSpace
    let : CompactSpace a.toMonoidHom.ker := e.toHomeomorph.compactSpace
    let hP := HasOpenNormalBasisInClass.of_surjective (FiniteGroupClass.pGroup_formation p)
      (metabelian_hasPGroupOpenNormalBasis Q p
        (proCResidualCoreQuotient_hasOpenNormalBasisInClass (FiniteGroupClass.pGroup_formation p)))
      (ContinuousMonoidHom.toContinuousMonoidHom e) e.surjective
    let D := retainedCuspInertia k κ c₀ jX M jU hjU hfield Qfamily π
    ∀ (I : ClosedSubgroup a.toMonoidHom.ker) (z : G),
      z ≠ 1 →
      (Subgroup.zpowers (e z)).topologicalClosure = (I : Subgroup a.toMonoidHom.ker) →
      IsCyclotomicType p a hP I →
      TopologicalAbelianization.mk G z ≠ 1 ∧
        ∃! ix : M.openBoundaryPlaces jU × G, ix.2 ∈ D ix.1 ∧
          TopologicalAbelianization.mk G ix.2 = TopologicalAbelianization.mk G z ∧
          z ∈ (Subgroup.normalClosure ({ix.2} : Set G)).topologicalClosure := by
  intro F Q hQ hQdisc G π q a e hG hdisc hcompact hP D I z hz hgen hcycl
  obtain ⟨α, hα⟩ := exists_rootsParameter_of_closedZpowers (κ := κ) p hP (e z)
  have hαI : α.toMonoidHom.range = (I : Subgroup a.toMonoidHom.ker) := hα.trans hgen
  obtain ⟨hN, haction⟩ :=
    (isCyclotomicType_iff_roots_action p a hP I α hαI).mp hcycl
  let J : ClosedSubgroup (ArithmeticProPMetabelianQuotient p q) :=
    ⟨(I : Subgroup a.toMonoidHom.ker).map a.toMonoidHom.ker.subtype,
      (I.isClosed'.isCompact.image continuous_subtype_val).isClosed⟩
  let ι := (ContinuousMonoidHom.subtype a.toMonoidHom.ker).comp
    (ContinuousMonoidHom.toContinuousMonoidHom e)
  let ψ := (ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp α
  have hψ : ψ.toMonoidHom.range = (Subgroup.zpowers z).topologicalClosure := by
    change (e.symm.toMonoidHom.comp α.toMonoidHom).range = _
    rw [MonoidHom.range_comp, hα]
    exact (ContinuousMonoidHom.map_closure_zpowers
      (ContinuousMonoidHom.toContinuousMonoidHom e.symm) (e z)).trans
      (congrArg (fun x : G => (Subgroup.zpowers x).topologicalClosure) (e.symm_apply_apply z))
  have hι (t : (primeToRootsSystem κ κ).inverseLimit) :
      ι (ψ t) = (α t : ArithmeticProPMetabelianQuotient p q) :=
    congrArg Subtype.val (e.apply_symm_apply (α t))
  have hψcycl (γ : ArithmeticProPMetabelianQuotient p q)
      (hγ : γ ∈ Subgroup.normalizer (J : Set _)) (t : (primeToRootsSystem κ κ).inverseLimit) :
      ι (ψ (primeToRootsCoefficientMap κ κ (a γ).toRingHom t)) =
        γ * ι (ψ t) * γ⁻¹ := by
    calc
      ι (ψ (primeToRootsCoefficientMap κ κ (a γ).toRingHom t)) =
          (α (primeToRootsCoefficientMap κ κ (a γ).toRingHom t) :
            ArithmeticProPMetabelianQuotient p q) := hι _
      _ = γ * (α t : ArithmeticProPMetabelianQuotient p q) * γ⁻¹ := haction γ hγ t
      _ = γ * ι (ψ t) * γ⁻¹ :=
        congrArg (fun x : ArithmeticProPMetabelianQuotient p q => γ * x * γ⁻¹) (hι t).symm
  have hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom :=
    isMaximalProCQuotient_residualCore (FiniteGroupClass.pGroup_formation p)
      (FiniteGroupClass.pGroup_hereditary p)
  let β := arithmeticProPMetabelianMk p q
  exact retainedCandidate_exists_unique_cuspNormalGenerator k κ c₀ jX
    M jU hjU hfield hUbase Qfamily p π hπ β (arithmeticProPMetabelianMk_surjective p q)
    a (fun _ => rfl) ι (Subtype.val_injective.comp e.injective)
    (fun g => (geometricProPMetabelianKernelEquiv_apply_mk k κ X (jX ≫ c₀)
      retainedPoint p g).symm) J hN ψ hψcycl hthree z hz hψ

end AnabelianGeometry.WeightFiltration
