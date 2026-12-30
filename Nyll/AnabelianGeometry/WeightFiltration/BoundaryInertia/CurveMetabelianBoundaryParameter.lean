/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertiaEmbedding
public import Nyll.EtaleFundamentalGroups.Inertia.PrimeToRootsSurjectivity
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveMetabelianConjugation
public import Nyll.ProCGroups.Abelian.MaximalProPAbelianization
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.MetabelianAbelianEquivalence
public import Nyll.ProCGroups.Abelian.PrimaryBoundaryRelations

/-! # The actual primary roots parameter in the geometric metabelian quotient -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory
open SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

local instance boundaryParameterAbelianTDS
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (TopologicalAbelianization G) :=
  totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)

local instance boundaryParameterMetabelianTDS
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (MaxSolvQuot G 2) :=
  totallyDisconnectedSpace_quotient_closedNormal _
    (topDerivedTop_isClosedInst (G := G) (m := 2))

/-- The original lift of roots of unity factors through the primary roots
quotient and has image equal to the original metabelian inertia. -/
def curveMetabelianBoundaryParameter
    {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F]
    [IsCurveOver K F] (M : CurveModel K F)
    {Y : Scheme} [IsIntegral Y] [CompactSpace Y]
    (j : Y ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    [Algebra F Y.functionField]
    (hfield : algebraMap F Y.functionField = (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra Y.functionField Ω] [Algebra F Ω]
    [IsScalarTower F Y.functionField Ω] [IsSepClosed Ω]
    [IsSepClosure Y.functionField Ω] [IsSepClosure F Ω]
    [∀ v : M.openBoundaryPlaces j, Algebra v.val.toValuationSubring Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower v.val.toValuationSubring F Ω]
    [Algebra K Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower K v.val.toValuationSubring Ω]
    (Q : ∀ v : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))
    [∀ v, (Q v).IsMaximal]
    (ell : ℕ) [Fact ell.Prime] (v : M.openBoundaryPlaces j) :
    let T := (primeToRootsSystem K K).inverseLimit
    let R := T ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) T
    let G := Aut (fiber (Y.genericExtensionMorphism Ω))
    let P := G ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) G
    let μ := proPMetabelianMk ell G
    { b : R →ₜ* MaxSolvQuot P 2 //
      b.toMonoidHom.range = (genericPlaceInertia Y v.val (Q v)).map μ.toMonoidHom } := by
  intro T R G P μ
  have : Finite (M.openBoundaryPlaces j) := M.openBoundaryPlaces_finite j
  let t : T →ₜ* G := boundaryPlaceInertiaLift M j hj hfield Q v
  let h := μ.comp t
  let hM := proPMetabelian_hasPGroupOpenNormalBasis ell G
  let q := QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup ell) T)
  let b : R →ₜ* MaxSolvQuot P 2 := ProCGroups.QuotientGroup.liftₜ _ h
    (primaryResidual_le_proP_kernel ell hM h)
  have hb (a : T) : b (q a) = h a := rfl
  have hr : b.toMonoidHom.range = h.toMonoidHom.range := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective _ a
      exact ⟨z, (hb z).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨q a, hb a⟩
  have ht : t.toMonoidHom.range = genericPlaceInertia Y v.val (Q v) :=
    boundaryPlaceInertiaLift_range M j hj hfield Q v
  exact ⟨b, hr.trans ((MonoidHom.range_comp μ.toMonoidHom t.toMonoidHom).trans
    (congrArg (fun I => I.map μ.toMonoidHom) ht))⟩

/-- The parameter of a roots representative is exactly its original
geometric monodromy image in the metabelian quotient. -/
theorem curveMetabelianBoundaryParameter_apply_mk
    {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F]
    [IsCurveOver K F] (M : CurveModel K F)
    {Y : Scheme} [IsIntegral Y] [CompactSpace Y]
    (j : Y ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    [Algebra F Y.functionField]
    (hfield : algebraMap F Y.functionField = (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra Y.functionField Ω] [Algebra F Ω]
    [IsScalarTower F Y.functionField Ω] [IsSepClosed Ω]
    [IsSepClosure Y.functionField Ω] [IsSepClosure F Ω]
    [∀ v : M.openBoundaryPlaces j, Algebra v.val.toValuationSubring Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower v.val.toValuationSubring F Ω]
    [Algebra K Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower K v.val.toValuationSubring Ω]
    (Q : ∀ v : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))
    [∀ v, (Q v).IsMaximal]
    (ell : ℕ) [Fact ell.Prime] (v : M.openBoundaryPlaces j) :
    let T := (primeToRootsSystem K K).inverseLimit
    let G := Aut (fiber (Y.genericExtensionMorphism Ω))
    let : Finite (M.openBoundaryPlaces j) := M.openBoundaryPlaces_finite j
    ∀ a : T,
      (curveMetabelianBoundaryParameter M j hj hfield Q ell v).val
          (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup ell) T) a) =
        proPMetabelianMk ell G (boundaryPlaceInertiaLift M j hj hfield Q v a) := by
  intro T G hfinite a
  rfl

/-- The abelian projection of the original metabelian parameter is the
primary map of the original abelian boundary parameter. -/
theorem curveMetabelianBoundaryParameter_abelian
    {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F]
    [IsCurveOver K F] (M : CurveModel K F)
    {Y : Scheme} [IsIntegral Y] [CompactSpace Y]
    (j : Y ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    [Algebra F Y.functionField]
    (hfield : algebraMap F Y.functionField = (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra Y.functionField Ω] [Algebra F Ω]
    [IsScalarTower F Y.functionField Ω] [IsSepClosed Ω]
    [IsSepClosure Y.functionField Ω] [IsSepClosure F Ω]
    [∀ v : M.openBoundaryPlaces j, Algebra v.val.toValuationSubring Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower v.val.toValuationSubring F Ω]
    [Algebra K Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower K v.val.toValuationSubring Ω]
    (Q : ∀ v : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))
    [∀ v, (Q v).IsMaximal]
    (ell : ℕ) [Fact ell.Prime] (v : M.openBoundaryPlaces j) :
    let T := (primeToRootsSystem K K).inverseLimit
    let R := T ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) T
    let G := Aut (fiber (Y.genericExtensionMorphism Ω))
    let P := G ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) G
    let π : G →ₜ* P := ContinuousMonoidHom.quotientMk
      (proCResidualCore (FiniteGroupClass.pGroup ell) G)
    ∀ (hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup ell) π.toMonoidHom),
    let : Finite (M.openBoundaryPlaces j) := M.openBoundaryPlaces_finite j
    let A : T →ₜ* TopologicalAbelianization G := boundaryPlaceInertiaHom M j hj hfield Q v
    let e := maximalProPAbelianizationEquiv ell π hπ
    ∀ a : R, metabelianAbelianProjection P
        ((curveMetabelianBoundaryParameter M j hj hfield Q ell v).val a) =
      e (primaryQuotientMap ell A a) := by
  intro T R G P π hπ hfinite A e a
  let b := (curveMetabelianBoundaryParameter M j hj hfield Q ell v).val
  let t : T →ₜ* G := boundaryPlaceInertiaLift M j hj hfield Q v
  let q := QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup ell) T)
  let f := primaryQuotientMap ell A
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ a
  have hA : A x = TopologicalAbelianization.mk G (t x) := rfl
  have hmk := curveMetabelianBoundaryParameter_apply_mk M j hj hfield Q ell v x
  have hprop : f (q x) = AbelianProPQuotient.mk ell G (t x) :=
    (primaryQuotientMap_apply_mk ell A x).trans (congrArg (QuotientGroup.mk' _) hA)
  calc
    metabelianAbelianProjection P (b (q x)) = TopologicalAbelianization.mk P (π (t x)) :=
      (congrArg (metabelianAbelianProjection P) hmk).trans
        (metabelianAbelianProjection_apply_mk P (π (t x)))
    _ = e (AbelianProPQuotient.mk ell G (t x)) :=
      (maximalProPAbelianizationEquiv_apply_mk ell π hπ (t x)).symm
    _ = e (f (q x)) := congrArg e hprop.symm

/-- The primary roots parameter is recovered from its original abelian
image when the geometric open curve has a second cusp. -/
theorem curveMetabelianBoundaryParameter_abelian_injective
    {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F]
    [IsCurveOver K F] (M : CurveModel K F)
    {Y : Scheme} [IsIntegral Y] [CompactSpace Y]
    (j : Y ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    [Algebra F Y.functionField]
    (hfield : algebraMap F Y.functionField = (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra Y.functionField Ω] [Algebra F Ω]
    [IsScalarTower F Y.functionField Ω] [IsSepClosed Ω]
    [IsSepClosure Y.functionField Ω] [IsSepClosure F Ω]
    [∀ v : M.openBoundaryPlaces j, Algebra v.val.toValuationSubring Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower v.val.toValuationSubring F Ω]
    [Algebra K Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower K v.val.toValuationSubring Ω]
    (Q : ∀ v : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))
    [∀ v, (Q v).IsMaximal]
    (ell : ℕ) [Fact ell.Prime] (v w : M.openBoundaryPlaces j) (hvw : v ≠ w) :
    let G := Aut (fiber (Y.genericExtensionMorphism Ω))
    let P := G ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) G
    let b := (curveMetabelianBoundaryParameter M j hj hfield Q ell v).val
    Function.Injective (fun a => metabelianAbelianProjection P (b a)) := by
  intro G P b
  have : Finite (M.openBoundaryPlaces j) := M.openBoundaryPlaces_finite j
  let T := (primeToRootsSystem K K).inverseLimit
  let A : T →ₜ* TopologicalAbelianization G := boundaryPlaceInertiaHom M j hj hfield Q v
  let π : G →ₜ* P := ContinuousMonoidHom.quotientMk
    (proCResidualCore (FiniteGroupClass.pGroup ell) G)
  have hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup ell) π.toMonoidHom :=
    isMaximalProCQuotient_residualCore (FiniteGroupClass.pGroup_formation ell)
      (FiniteGroupClass.pGroup_hereditary ell)
  let e := maximalProPAbelianizationEquiv ell π hπ
  have h := curveMetabelianBoundaryParameter_abelian M j hj hfield Q ell v hπ
  intro x y hxy
  exact primaryQuotientMap_injective ell A
    (boundaryPlaceInertiaHom_injective_of_ne M j hj hfield Q v w hvw)
    (e.injective ((h x).symm.trans (hxy.trans (h y))))

/-- A reparameterization of the entire original inertia parameter proves
the subgroup transport under the same conjugating automorphism. -/
theorem subgroupMap_eq_of_inertiaParameter
    {T G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (b : T → G) (c : T → H) (m : T ≃ T)
    (J : Subgroup G) (I : Subgroup H)
    (hb : ∀ x, x ∈ J ↔ ∃ t, b t = x) (hc : ∀ y, y ∈ I ↔ ∃ t, c t = y)
    (h : ∀ t, e (b t) = c (m t)) :
    J.map e.toMonoidHom = I := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, rfl⟩ := (hb x).mp hx
    exact (hc _).mpr ⟨m t, (h t).symm⟩
  · intro hy
    obtain ⟨t, rfl⟩ := (hc y).mp hy
    obtain ⟨s, rfl⟩ := m.surjective t
    exact ⟨b s, (hb _).mpr ⟨s, rfl⟩, h s⟩

/-- The original metabelian conjugator intertwines the full roots parameters
whenever it carries the inertia subgroups and their abelian parameters match. -/
theorem inertiaParameter_eq_of_mapped_subgroup
    {P Q T : Type*}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
    (f : MaxSolvQuot P 2 ≃ₜ* MaxSolvQuot Q 2)
    (J : Subgroup (MaxSolvQuot P 2)) (I : Subgroup (MaxSolvQuot Q 2))
    (b : T → MaxSolvQuot P 2) (c : T → MaxSolvQuot Q 2)
    (a : MaxSolvQuot Q 2)
    (hb : ∀ t, b t ∈ J) (hc : ∀ y ∈ I, ∃ t, c t = y)
    (hi : Function.Injective (fun t => metabelianAbelianProjection Q (c t)))
    (h : (J.map f.toMonoidHom).map (MulAut.conj a).toMonoidHom = I)
    (x y : T)
    (hxy : metabelianInducedAbelianEquiv f (metabelianAbelianProjection P (b x)) =
      metabelianAbelianProjection Q (c y)) :
    MulAut.conj a (f (b x)) = c y := by
  have hmem : MulAut.conj a (f (b x)) ∈ I :=
    h.le ⟨f (b x), ⟨b x, hb x, rfl⟩, rfl⟩
  obtain ⟨t, ht⟩ := hc _ hmem
  let ρ := metabelianAbelianProjection Q
  have hconj : ρ (MulAut.conj a (f (b x))) = ρ (f (b x)) := by
    change ρ (a * f (b x) * a⁻¹) = ρ (f (b x))
    rw [map_mul, map_mul, map_inv, mul_comm (ρ a), mul_inv_cancel_right]
  have hty : t = y := hi ((congrArg ρ ht).trans
    (hconj.trans ((metabelianInducedAbelianEquiv_projection f (b x)).symm.trans hxy)))
  exact ht.symm.trans (congrArg c hty)

/-- Geometric inertia conjugacy carries the corresponding abelian ranges. -/
theorem primaryRanges_of_metabelianConjugacy
    {P Q : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
    (f : MaxSolvQuot P 2 ≃ₜ* MaxSolvQuot Q 2)
    (J : Subgroup (MaxSolvQuot P 2)) (I : Subgroup (MaxSolvQuot Q 2))
    (a : MaxSolvQuot Q 2)
    (h : (J.map f.toMonoidHom).map (MulAut.conj a).toMonoidHom = I) :
    (J.map (metabelianAbelianProjection P).toMonoidHom).map
        (metabelianInducedAbelianEquiv f).toMonoidHom =
      I.map (metabelianAbelianProjection Q).toMonoidHom := by
  let π := metabelianAbelianProjection P
  let ρ := metabelianAbelianProjection Q
  let α := metabelianInducedAbelianEquiv f
  have hcomp : α.toMonoidHom.comp π.toMonoidHom =
      (ρ.toMonoidHom.comp (MulAut.conj a).toMonoidHom).comp f.toMonoidHom := by
    apply MonoidHom.ext
    intro x
    change α (π x) = ρ (a * f x * a⁻¹)
    rw [map_mul, map_mul, map_inv, mul_comm (ρ a), mul_inv_cancel_right]
    exact metabelianInducedAbelianEquiv_projection f x
  change (J.map π.toMonoidHom).map α.toMonoidHom = I.map ρ.toMonoidHom
  calc
    (J.map π.toMonoidHom).map α.toMonoidHom = J.map (α.toMonoidHom.comp π.toMonoidHom) :=
      Subgroup.map_map J α.toMonoidHom π.toMonoidHom
    _ = J.map ((ρ.toMonoidHom.comp (MulAut.conj a).toMonoidHom).comp f.toMonoidHom) :=
      congrArg (fun q => J.map q) hcomp
    _ = ((J.map f.toMonoidHom).map (MulAut.conj a).toMonoidHom).map ρ.toMonoidHom :=
      (Subgroup.map_map J (ρ.toMonoidHom.comp (MulAut.conj a).toMonoidHom) f.toMonoidHom).symm.trans
        (Subgroup.map_map (J.map f.toMonoidHom) ρ.toMonoidHom (MulAut.conj a).toMonoidHom).symm
    _ = I.map ρ.toMonoidHom := congrArg (fun A => A.map ρ.toMonoidHom) h

/-- The original primary abelian range is the abelianization of its metabelian image. -/
theorem primaryRange_eq_mapped_metabelian
    (ell : ℕ) [Fact ell.Prime] (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (I : Subgroup G) :
    let P := G ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) G
    let π : G →ₜ* P :=
      ContinuousMonoidHom.quotientMk (proCResidualCore (FiniteGroupClass.pGroup ell) G)
    (I.map (proPMetabelianMk ell G).toMonoidHom).map (metabelianAbelianProjection P).toMonoidHom =
      I.map ((TopologicalAbelianization.mkₜ P).comp π).toMonoidHom := by
  intro P π
  exact (Subgroup.map_map I (metabelianAbelianProjection P).toMonoidHom
    (proPMetabelianMk ell G).toMonoidHom).trans
      (congrArg (fun f => I.map f) (MonoidHom.ext
        (fun g => metabelianAbelianProjection_apply_mk P (π g))))

end AnabelianGeometry.WeightFiltration
