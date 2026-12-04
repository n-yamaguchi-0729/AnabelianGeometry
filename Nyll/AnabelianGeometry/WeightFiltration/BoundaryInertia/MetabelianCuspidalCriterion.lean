/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MetabelianCuspidalFrobenius
public import Nyll.AnabelianGeometry.CuspidalInertia.CyclotomicTypeTransport
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.ClosedCuspCyclotomicType
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.ClosedCuspConstantAmbientClosure
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MetabelianCuspGenerator
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MetabelianCyclotomicCuspRecognition
public import Nyll.AnabelianGeometry.WeightFiltration.RetainedCoverCuspIndependence

/-! # Recognition of cuspidal inertia for Proposition 5.4 -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve SchemeTheory NeronModelInfra
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.Abelian ProCGroups.ProC ProCGroups.Completion
open ProCGroups.FiniteGeneration ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.CuspidalInertia AnabelianGeometry.GeometricFundamentalGroup
open scoped commutatorElement

namespace AnabelianGeometry.WeightFiltration

attribute [local instance]
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

local instance cuspCriterionAbelianTDS (Gₘ : Type*) [Group Gₘ] [TopologicalSpace Gₘ]
    [IsTopologicalGroup Gₘ] [CompactSpace Gₘ] [TotallyDisconnectedSpace Gₘ] :
    TotallyDisconnectedSpace (TopologicalAbelianization Gₘ) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator Gₘ) (Subgroup.isClosed_closedCommutator Gₘ)

private theorem criterion_metabelian
    (P : Type*) [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] :
    ∀ a ∈ Subgroup.closedCommutator (MaxSolvQuot P 2),
      ∀ b ∈ Subgroup.closedCommutator (MaxSolvQuot P 2),
      a * b = b * a := by
  let rG : P →ₜ* MaxSolvQuot P 2 := continuousToMaxSolvQuot P 2
  have h2 : topDerivedTop (MaxSolvQuot P 2) 2 = ⊥ :=
    (topDerived_map_eq_of_surj rG (continuousToMaxSolvQuot_surjective P 2)
      (closedCommutator_topDerived_map_isClosed_of_compact rG) 2).symm.trans
      (QuotientGroup.map_mk'_self (topDerivedTop P 2))
  intro a ha b hb
  have hcomm : ⁅a, b⁆ ∈ topDerivedTop (MaxSolvQuot P 2) 2 :=
    Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator ha hb)
  rw [h2] at hcomm
  exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp hcomm)

private theorem terminal_eq_conj_of_cusp_generator
    {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    (e : G ≃ₜ* K) (J : ClosedSubgroup G) (I : ClosedSubgroup K)
    (g x z : G) (hx : x ∈ J) (hz : z = g * x * g⁻¹)
    (hgen : (Subgroup.zpowers (e z)).topologicalClosure = I.toSubgroup)
    (hterm : IsNormallyTerminal I.toSubgroup)
    (hcomm : ∀ a ∈ J, ∀ b ∈ J, a * b = b * a) :
    I.toSubgroup = (J.toSubgroup.map (MulAut.conj g).toMonoidHom).map e.toMonoidHom := by
  let F := (J.toSubgroup.map (MulAut.conj g).toMonoidHom).map e.toMonoidHom
  have hclosed : IsClosed (F : Set K) := by
    change IsClosed (((J.toSubgroup.map (MulAut.conj g).toMonoidHom).map e.toMonoidHom) : Set K)
    rw [Subgroup.map_map, Subgroup.coe_map]
    exact (J.isClosed'.isCompact.image
      (e.continuous.comp ((continuous_const.mul continuous_id).mul continuous_const) :
        Continuous (fun a : G => e (g * a * g⁻¹)))).isClosed
  have hle : (Subgroup.zpowers (e z)).topologicalClosure ≤ F :=
    Subgroup.topologicalClosure_minimal _
      (Subgroup.zpowers_le.mpr ⟨g * x * g⁻¹, ⟨x, hx, rfl⟩, congrArg e hz.symm⟩) hclosed
  exact eq_of_isNormallyTerminal_of_le_commutative hterm
    ((le_of_eq hgen.symm).trans hle) (by
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩ _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      let f := e.toMonoidHom.comp (MulAut.conj g).toMonoidHom
      exact ((f.map_mul a b).symm.trans (congrArg f (hcomm a ha b hb))).trans (f.map_mul b a))

variable
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsSepClosure k κ]
    {C X : Scheme} [IsIntegral C] [IsIntegral X]
    [CompactSpace X] [QuasiSeparatedSpace X]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (i : X ⟶ C) [IsOpenImmersion i]
    [IsIntegral (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [IsNormalIntegral (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [IsLocallyNoetherian (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [ConnectedSpace (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [CompactSpace (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [Algebra κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField]
    [IsCurveOver κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField]
    [Algebra.EssFiniteType κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] [IsAlgClosed Ω]
    [Algebra (pullback (specMap k κ) (i ≫ c) : Scheme).functionField Ω]
    [IsSepClosure (pullback (specMap k κ) (i ≫ c) : Scheme).functionField Ω]
    [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
    [IsScalarTower κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField Ω]
    (M : CurveModel κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField)
    (Miso : M.C ≅ pullback c (specMap k κ))
    (hMiso : Miso.hom ≫ pullback.snd c (specMap k κ) = M.toBase)
    (j : (pullback (specMap k κ) (i ≫ c) : Scheme) ⟶ M.C) [IsOpenImmersion j]
    [QuasiCompact j] [QuasiSeparated j] (hj : DenseRange j)
    (hfield : algebraMap (pullback (specMap k κ) (i ≫ c) : Scheme).functionField
      (pullback (specMap k κ) (i ≫ c) : Scheme).functionField =
       (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    (hproj : j ≫ Miso.hom ≫ pullback.fst c (specMap k κ) =
      pullback.snd (specMap k κ) (i ≫ c) ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (specMap k κ) (i ≫ c))
    (Q : ∀ s : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat s.val.toValuationSubring Ω))
    [∀ s, (Q s).IsMaximal]
    (p : ℕ) [Fact p.Prime]

local notation "Y" => (pullback (specMap k κ) (i ≫ c) : Scheme)
local notation "ξY" => Scheme.genericExtensionMorphism Y Ω
local notation "u" => pullback.snd (specMap k κ) (i ≫ c)
local notation "Δ" => π₁ᵉᵗ(ξY)
local notation "P" => Δ ⧸ proCResidualCore (FiniteGroupClass.pGroup p) Δ
local notation "Gₘ" => MaxSolvQuot P 2
local notation "q" => arithmeticFundamentalGroupHom k κ (i ≫ c) (ξY ≫ u)
local notation "r" => arithmeticProPMetabelianProjection p q
local notation "e" => geometricProPMetabelianKernelEquiv k κ X (i ≫ c) ξY p
local notation "π" => (ContinuousMonoidHom.quotientMk
  (proCResidualCore (FiniteGroupClass.pGroup p) Δ))
local notation "D" => retainedCuspInertia k κ c i M j hj hfield Q π
local notation "Aₘ" => TopologicalAbelianization Gₘ
local notation "μ" => proPMetabelianMk p Δ

local instance cuspCriterionGeometricTDS : TotallyDisconnectedSpace Gₘ :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (topDerivedTop P 2) (topDerivedTop_isClosedInst (G := P) (m := 2))

local instance cuspCriterionKernelTDS : TotallyDisconnectedSpace (r).toMonoidHom.ker :=
  (e).toHomeomorph.totallyDisconnectedSpace

local instance cuspCriterionKernelCompact : CompactSpace (r).toMonoidHom.ker :=
  (e).toHomeomorph.compactSpace

local notation "hG" => proPMetabelian_hasPGroupOpenNormalBasis p Δ
local notation "rho" => geometricProPMetabelianConjugation k κ X (i ≫ c) ξY p
local notation "hP" => HasOpenNormalBasisInClass.of_surjective
  (FiniteGroupClass.pGroup_formation p) hG (ContinuousMonoidHom.toContinuousMonoidHom e)
    (ContinuousMulEquiv.surjective e)

omit [CharZero k] [Field.FG k] [IsSepClosure k κ] [IsIntegral C]
  [CompactSpace X] [QuasiSeparatedSpace X] [IsProper c] [SmoothOfRelativeDimension 1 c]
  [IsAlgClosed Ω]
  [Algebra k Ω] [IsScalarTower k κ Ω] in
include hj hfield in
private theorem criterion_cusp_powerCover_coefficients
    (hA : TopologicallyFinitelyGenerated Aₘ)
    (s t : M.openBoundaryPlaces j) (ht : t ≠ s) (x : Gₘ) (hxI : x ∈ D s)
    (hxA : TopologicalAbelianization.mk Gₘ x ≠ 1)
    (hxcomm : ∀ y ∈ D s, Commute y x) (n : ℕ) :
    let C' : ClosedSubgroup Aₘ :=
      ⟨(Subgroup.zpowers (TopologicalAbelianization.mk Gₘ x)).topologicalClosure,
        Subgroup.isClosed_topologicalClosure _⟩
    let H := cuspPowerCover (p := p) hA C' n
    let : (H : Subgroup Gₘ).Normal := inferInstanceAs
      (((cuspPowerCoverAbelian (p := p) hA C' n : Subgroup Aₘ).comap
        (TopologicalAbelianization.mk Gₘ)).Normal)
    let : CompactSpace (H : Subgroup Gₘ) :=
      isCompact_iff_compactSpace.mp H.isClosed.isCompact
    let : Module ℤ_[p] (Additive (TopologicalAbelianization (H : Subgroup Gₘ))) :=
      abelianProPModule p (cuspCoverAbelianization_hasOpenNormalBasis hG H)
    ∀ hx : x ∈ H, Function.Injective (Finsupp.linearCombination ℤ_[p]
      (fun w => Additive.ofMul (abelianCoverCuspClass (H : Subgroup Gₘ) (D s) x hx hxcomm w))) := by
  intro C' H hnormal hcompact hmodule hx
  have hfirst : topDerivedTop P 1 ≤ (H : Subgroup Gₘ).comap (toMaxSolvQuot P 2) := by
    intro b hb
    change TopologicalAbelianization.mk Gₘ (toMaxSolvQuot P 2 b) ∈
      (cuspPowerCoverAbelian (p := p) hA C' n : Subgroup Aₘ)
    have hb' : TopologicalAbelianization.mk P b = 1 :=
      TopologicalAbelianization.mk_eq_one_iff.mpr (topDerivedTop_one_eq_closedCommutator P ▸ hb)
    rw [← metabelianAbelianizationEquiv_apply_mk, hb', map_one]
    exact (cuspPowerCoverAbelian (p := p) hA C' n).one_mem
  let S := abelianCoverCuspFiberSystem (cuspPowerCoverAbelian (p := p) hA C')
    (cuspPowerCoverAbelian_antitone (p := p) hA C') (D s : Subgroup Gₘ)
  let : Finite (DoubleCoset.Quotient ((H : Subgroup Gₘ) : Set Gₘ)
      ((genericPlaceInertia Y s.val (Q s)).map
        ((continuousToMaxSolvQuot P 2).comp π).toMonoidHom : Set Gₘ)) :=
    inferInstanceAs (Finite (S.X n))
  have hp : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) (π).toMonoidHom :=
    isMaximalProCQuotient_residualCore (FiniteGroupClass.pGroup_formation p)
      (FiniteGroupClass.pGroup_hereditary p)
  exact retainedCover_cuspClasses_linearCombination_injective M j hj hfield Q p π hp
    H hfirst s t ht x hx hxI hxA hxcomm

include hj hfield hbase hproj hMiso in
/-- A nontrivial cyclotomic generator in the original metabelian quotient
is conjugate into the inertia of a geometric cusp. -/
theorem metabelian_cyclotomic_generator_conj_cusp_of_marked_model
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    (hconst : ξY ≫ pullback.fst (specMap k κ) (i ≫ c) = ξ κ Ω)
    (hactual : (ξY ≫ u) ≫ (i ≫ c) = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hactual)).symm =
      ((nonempty_fiber_iso ((ξY ≫ u) ≫ (i ≫ c)) (ξ k κ)).some).symm)
    (hCusp : ∀ s, IsCyclotomicType p r hP (criterionCuspKernel k κ c i M j hj hfield Q p s))
    (I : ClosedSubgroup (r).toMonoidHom.ker) (z : Gₘ) (hz : z ≠ 1)
    (hgen : (Subgroup.zpowers (e z)).topologicalClosure = (I : Subgroup (r).toMonoidHom.ker))
    (hcyc : IsCyclotomicType p r hP I) :
    ∃ (s : M.openBoundaryPlaces j) (g x : Gₘ), x ∈ D s ∧ z = g * x * g⁻¹ := by
  classical
  have hzmem : e z ∈ (I : Subgroup (r).toMonoidHom.ker) := by
    have hm : e z ∈ (Subgroup.zpowers (e z)).topologicalClosure :=
      Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers (e z))
    exact (congrArg (fun L : Subgroup (r).toMonoidHom.ker => e z ∈ L) hgen).mp hm
  obtain ⟨hzA, hw⟩ :=
    cyclotomicType_exists_unique_cuspNormalGenerator k κ c i M j hj hfield hbase Q p hthree I z
      hz hgen hcyc
  obtain ⟨w, hw, _⟩ := hw
  let s : M.openBoundaryPlaces j := w.1
  let x : Gₘ := w.2
  obtain ⟨hxI, hxz, hzclose⟩ := hw
  let Iₛ := criterionCuspKernel k κ c i M j hj hfield Q p s
  obtain ⟨h, d, q₀, hh, hd, hlabel, hq, hχ, hproper⟩ :=
    criterion_common_frobenius k κ c i (Ω := Ω) p I Iₛ hcyc (hCusp s)
  let χ := cyclotomicCharacter κ p (r h).toRingEquiv
  obtain ⟨a, heI, hzp, hxp⟩ := criterion_marked_lifts k κ c i M j hj hfield Q p
    s x z hxI I hzmem hcyc (hCusp s) (r h) q₀ hχ h d hh hd rfl hlabel
  let : Finite (M.openBoundaryPlaces j) := M.openBoundaryPlaces_finite j
  let : Nontrivial (M.openBoundaryPlaces j) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t₀, ht₀⟩ := exists_ne s
  have hlin := criterion_cusp_linear_no_periodic k κ c i M Miso hMiso j hj hfield
    hproj hbase Q p s t₀ ht₀ hconst hactual halign h a q₀ hq hχ heI hproper
  have hfin := criterion_finite_free k κ c i (Ω := Ω) M j p
  let hA := hfin.1
  let hApro := HasOpenNormalBasisInClass.of_surjective (FiniteGroupClass.pGroup_formation p)
    hG (TopologicalAbelianization.mkₜ Gₘ) (TopologicalAbelianization.surjective_mk Gₘ)
  let : Module ℤ_[p] (Additive Aₘ) := abelianProPModule p hApro
  let : Module.IsTorsionFree ℤ_[p] (Additive Aₘ) := hfin.2
  have hxA : TopologicalAbelianization.mk Gₘ x ≠ 1 := fun hx => hzA (hxz.symm.trans hx)
  have comm : ∀ a ∈ D s, ∀ b ∈ D s, a * b = b * a :=
    criterion_inertia_comm k κ c i M j hj hfield Q p s
  let hxcomm : ∀ i ∈ D s, Commute i x := fun i hi => comm i hi x hxI
  obtain ⟨g, hg⟩ := exists_cusp_conjugate_of_marked_cyclotomic_powerCovers hG hA
    (criterion_metabelian P) (D s : Subgroup Gₘ) (D s).isClosed'
    x z hxI hxz.symm hxcomm hzclose (rho h) a q₀ χ hχ heI hzp hxp
    (smul_left_injective ℤ_[p]
      (show Additive.ofMul (TopologicalAbelianization.mk Gₘ x) ≠ 0 from hxA))
    hlin (fun n hx => criterion_cusp_powerCover_coefficients k κ c i M j hj hfield Q p hA
      s t₀ ht₀ x hxI hxA hxcomm n hx)
  exact ⟨s, g, x, hxI, hg⟩

include hj hfield hbase hproj hMiso in
/-- The reverse direction of Proposition 5.4 for the original curve.
The same Frobenius controls the actual abelian cusp fibre and all finite
power-cover coefficients. The cusp normalizer condition is supplied by
the forward implication on the same marked curve. -/
theorem metabelian_cyclotomic_normallyTerminal_is_cusp_of_marked_model
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    (hconst : ξY ≫ pullback.fst (specMap k κ) (i ≫ c) = ξ κ Ω)
    (hactual : (ξY ≫ u) ≫ (i ≫ c) = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hactual)).symm =
      ((nonempty_fiber_iso ((ξY ≫ u) ≫ (i ≫ c)) (ξ k κ)).some).symm)
    (hCusp : ∀ s, IsCyclotomicType p r hP (criterionCuspKernel k κ c i M j hj hfield Q p s))
    (I : ClosedSubgroup (r).toMonoidHom.ker) (z : Gₘ) (hz : z ≠ 1)
    (hgen : (Subgroup.zpowers (e z)).topologicalClosure = (I : Subgroup (r).toMonoidHom.ker))
    (hcyc : IsCyclotomicType p r hP I) (hterm : IsNormallyTerminal I.toSubgroup) :
    ∃ (s : M.openBoundaryPlaces j) (g : Gₘ),
      (I : Subgroup (r).toMonoidHom.ker) =
        ((D s : Subgroup Gₘ).map (MulAut.conj g).toMonoidHom).map (e).toMonoidHom := by
  obtain ⟨s, g, x, hxI, hg⟩ :=
    metabelian_cyclotomic_generator_conj_cusp_of_marked_model k κ c i M Miso hMiso
      j hj hfield hproj hbase Q p hthree hconst hactual halign hCusp I z hz hgen hcyc
  refine ⟨s, g, ?_⟩
  exact terminal_eq_conj_of_cusp_generator e (D s) I g x z hxI hg hgen hterm
    (criterion_inertia_comm k κ c i M j hj hfield Q p s)

omit [Field.FG k] [IsProper c] [Algebra.EssFiniteType κ (Y).functionField] [IsAlgClosed Ω] in
include hj hfield hproj hbase hMiso in
/-- A chosen cusp on the original marked compactification has both
recognition properties. -/
theorem criterion_cusp_conditions
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    (hconst : ξY ≫ pullback.fst (specMap k κ) (i ≫ c) = ξ κ Ω)
    (hactual : (ξY ≫ u) ≫ (i ≫ c) = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hactual)).symm =
      ((nonempty_fiber_iso ((ξY ≫ u) ≫ (i ≫ c)) (ξ k κ)).some).symm)
    (s : M.openBoundaryPlaces j) :
    let I := criterionCuspKernel k κ c i M j hj hfield Q p s
    IsCyclotomicType p r hP I ∧ IsNormallyTerminal I.toSubgroup := by
  intro I
  let L := (Y).functionField
  let F := C.functionField
  let : CharZero L := Algebra.charZero_of_charZero (R := κ) (A := L)
  let : Algebra k F := (baseToFunctionField c).toAlgebra
  let : CharZero F := Algebra.charZero_of_charZero (R := k) (A := F)
  let : Algebra F L := (M.constantBaseEmbedding c Miso).toAlgebra
  let : Algebra F Ω := ((algebraMap L Ω).comp (algebraMap F L)).toAlgebra
  let : IsScalarTower F L Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : IsAlgClosure F Ω := M.isAlgClosure_constantBaseEmbedding c Miso hMiso Ω
  let : IsScalarTower k F Ω := M.constantBaseEmbedding_ambient_scalarTower c Miso hMiso Ω
  let eL := M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion
  let jgeom := (Y).functionFieldChartPoint eL
  let jarith := X.functionFieldChartPoint
    ((RingEquiv.refl F).trans i.functionFieldRingEquivOfIsOpenImmersion)
  have hchart : ξY ≫ 𝟙 Y = ξ L Ω ≫ jgeom :=
    Scheme.functionFieldChartPoint_hchartpoint_of_hfield Y eL hfield
  have hpoint : (ξ L Ω ≫ jgeom) ≫ u = ξ F Ω ≫ jarith :=
    (M.constantBaseEmbedding_openChart_ambient c Miso i j u hproj hMiso Ω).1
  let s₀ := M.pointEquivPlace.symm s.val
  have hs₀ : M.pointEquivPlace s₀ ∈ M.openBoundaryPlaces j := by
    rw [M.pointEquivPlace.apply_symm_apply]
    exact s.property
  have hs : (⟨M.pointEquivPlace s₀, hs₀⟩ : M.openBoundaryPlaces j) = s :=
    Subtype.ext (M.pointEquivPlace.apply_symm_apply s.val)
  exact native_closedCusp_isCyclotomicType_and_isNormallyTerminal k κ c i M Miso hMiso
    j hj hproj hbase hfield Q rfl rfl hthree p s₀ hs₀ jgeom jarith
    hconst hactual halign hchart hpoint I (by rw [hs]; rfl)

include hj hfield hproj hbase hMiso in
/-- Proposition 5.4 on the original marked model, in the original
arithmetic pro-p metabelian quotient. -/
theorem metabelian_cusp_iff_cyclotomic_and_normallyTerminal
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    (hconst : ξY ≫ pullback.fst (specMap k κ) (i ≫ c) = ξ κ Ω)
    (hactual : (ξY ≫ u) ≫ (i ≫ c) = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hactual)).symm =
      ((nonempty_fiber_iso ((ξY ≫ u) ≫ (i ≫ c)) (ξ k κ)).some).symm)
    (I : ClosedSubgroup (r).toMonoidHom.ker) (z : Gₘ) (hz : z ≠ 1)
    (hgen : (Subgroup.zpowers (e z)).topologicalClosure = (I : Subgroup (r).toMonoidHom.ker)) :
    (∃ (s : M.openBoundaryPlaces j) (g : Gₘ),
      (I : Subgroup (r).toMonoidHom.ker) =
        ((D s : Subgroup Gₘ).map (MulAut.conj g).toMonoidHom).map (e).toMonoidHom) ↔
      IsCyclotomicType p r hP I ∧ IsNormallyTerminal I.toSubgroup := by
  have hCusp (s : M.openBoundaryPlaces j) := criterion_cusp_conditions k κ c i M Miso hMiso
    j hj hfield hproj hbase Q p hthree hconst hactual halign s
  constructor
  · rintro ⟨s, g, hs⟩
    let Iₛ := criterionCuspKernel k κ c i M j hj hfield Q p s
    exact cyclotomic_terminal_of_geometric_conj p r hP e (D s : Subgroup Gₘ)
      Iₛ I rfl g hs (hCusp s)
  · rintro ⟨hcyc, hterm⟩
    exact metabelian_cyclotomic_normallyTerminal_is_cusp_of_marked_model k κ c i M Miso hMiso
      j hj hfield hproj hbase Q p hthree hconst hactual halign (fun s => (hCusp s).1)
      I z hz hgen hcyc hterm

omit [Field.FG k] [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c]
  [IsNormalIntegral Y] [IsLocallyNoetherian Y] [Algebra.EssFiniteType κ (Y).functionField]
  [IsAlgClosed Ω] [Algebra k Ω] [IsScalarTower k κ Ω] [QuasiCompact j] [QuasiSeparated j] in
include hj hfield in
/-- Each named cusp inertia has a nontrivial topological generator in the
original arithmetic kernel. -/
theorem criterion_cuspKernel_exists_generator
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j)) (s : M.openBoundaryPlaces j) :
    ∃ z : (r).toMonoidHom.ker, z ≠ 1 ∧ (Subgroup.zpowers z).topologicalClosure =
      (criterionCuspKernel k κ c i M j hj hfield Q p s).toSubgroup := by
  let : Finite (M.openBoundaryPlaces j) := M.openBoundaryPlaces_finite j
  let : Nontrivial (M.openBoundaryPlaces j) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t, ht⟩ := exists_ne s
  obtain ⟨z, hz, hgen⟩ :=
    curveMetabelianCusp_exists_nonidentity_generator M j hj hfield Q p s t ht.symm
  refine ⟨e z, fun h => hz ((e).injective (h.trans (map_one e).symm)), ?_⟩
  exact (ContinuousMonoidHom.map_closure_zpowers
    (ContinuousMonoidHom.toContinuousMonoidHom e) z).symm.trans
      (congrArg (fun J : Subgroup Gₘ => J.map (e).toMonoidHom) hgen)

end AnabelianGeometry.WeightFiltration
