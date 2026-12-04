/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MetabelianCuspFrobeniusRecognition
public import Nyll.AnabelianGeometry.CuspidalInertia.CuspMarkedPowerConjugacy
public import Nyll.AnabelianGeometry.CuspidalInertia.CyclotomicCuspMarkedLift
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveMetabelianConjugationLifts
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveProPRank
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PrimaryBoundaryFrobenius
public import Nyll.AnabelianGeometry.WeightFiltration.RetainedCandidateAllOpenTests
public import Nyll.AnabelianGeometry.WeightFiltration.NormalLocalFrobeniusFixedTate
public import Mathlib.LinearAlgebra.FreeModule.Basic

/-! # The actual arithmetic Frobenius on a marked metabelian cusp tower -/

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

local instance criterionAbelianTDS (Gₘ : Type*) [Group Gₘ] [TopologicalSpace Gₘ]
    [IsTopologicalGroup Gₘ] [CompactSpace Gₘ] [TotallyDisconnectedSpace Gₘ] :
    TotallyDisconnectedSpace (TopologicalAbelianization Gₘ) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator Gₘ) (Subgroup.isClosed_closedCommutator Gₘ)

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
local notation "B" => AbelianProPQuotient p Δ
local notation "E" => metabelianPrimaryAbelianEquiv k κ (i ≫ c) ξY p

local instance criterionGeometricTDS : TotallyDisconnectedSpace Gₘ :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (topDerivedTop P 2) (topDerivedTop_isClosedInst (G := P) (m := 2))

local instance criterionKernelTDS : TotallyDisconnectedSpace (r).toMonoidHom.ker :=
  (e).toHomeomorph.totallyDisconnectedSpace

local instance criterionKernelCompact : CompactSpace (r).toMonoidHom.ker :=
  (e).toHomeomorph.compactSpace

local notation "hG" => proPMetabelian_hasPGroupOpenNormalBasis p Δ
local notation "hP" => HasOpenNormalBasisInClass.of_surjective
  (FiniteGroupClass.pGroup_formation p) hG (ContinuousMonoidHom.toContinuousMonoidHom e)
    (ContinuousMulEquiv.surjective e)

omit [CharZero k] [Field.FG k] [IsSepClosure k κ] [IsIntegral C]
  [CompactSpace X] [QuasiSeparatedSpace X] [IsProper c] [SmoothOfRelativeDimension 1 c]
  [IsNormalIntegral Y] [IsLocallyNoetherian Y] [ConnectedSpace Y] [CompactSpace Y]
  [IsCurveOver κ (Y).functionField] [Algebra.EssFiniteType κ (Y).functionField]
  [IsAlgClosed Ω] [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
  [IsScalarTower κ (Y).functionField Ω] [QuasiCompact j] [QuasiSeparated j] in
include hj hfield in
theorem criterion_inertia_comm (s : M.openBoundaryPlaces j) :
    ∀ a ∈ D s, ∀ b ∈ D s, a * b = b * a := by
  let ρ := (μ).comp (boundaryPlaceInertiaLift M j hj hfield Q s)
  have hr : ρ.toMonoidHom.range = (D s : Subgroup Gₘ) := by
    change ((μ).toMonoidHom.comp (boundaryPlaceInertiaLift M j hj hfield Q s).toMonoidHom).range = _
    let t := boundaryPlaceInertiaLift M j hj hfield Q s
    exact (MonoidHom.range_comp (μ).toMonoidHom t.toMonoidHom).trans
      (congrArg (fun J => J.map (μ).toMonoidHom)
        (boundaryPlaceInertiaLift_range M j hj hfield Q s))
  change ∀ a ∈ (D s : Subgroup Gₘ), ∀ b ∈ (D s : Subgroup Gₘ), a * b = b * a
  rw [← hr]
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact ((map_mul ρ a b).symm.trans (congrArg ρ (mul_comm a b))).trans (map_mul ρ b a)

omit [CharZero k] [Field.FG k] [IsSepClosure k κ] [IsIntegral C]
  [CompactSpace X] [QuasiSeparatedSpace X] [IsProper c] [SmoothOfRelativeDimension 1 c]
  [IsNormalIntegral Y] [IsLocallyNoetherian Y] [ConnectedSpace Y] [CompactSpace Y]
  [IsCurveOver κ (Y).functionField] [Algebra.EssFiniteType κ (Y).functionField]
  [IsAlgClosed Ω] [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
  [IsScalarTower κ (Y).functionField Ω] [QuasiCompact j] [QuasiSeparated j] in
include hj hfield in
theorem criterion_primary_line (s : M.openBoundaryPlaces j) :
    ((primaryQuotientMap p (boundaryPlaceInertiaHom M j hj hfield Q s)).toMonoidHom.range).map
      (E).toMonoidHom = (D s : Subgroup Gₘ).map (TopologicalAbelianization.mk Gₘ) := by
  let t := boundaryPlaceInertiaLift M j hj hfield Q s
  let b := boundaryPlaceInertiaHom M j hj hfield Q s
  let R := (primeToRootsSystem κ κ).inverseLimit
  let qR := QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p) R)
  let f := TopologicalAbelianization.mk Gₘ
  have h (a : R) : E (primaryQuotientMap p b (qR a)) = f (μ (t a)) := by
    rw [primaryQuotientMap_apply_mk]
    exact metabelianPrimaryAbelianEquiv_apply_mk k κ (i ≫ c) ξY p (t a)
  have hD : ((μ).comp t).toMonoidHom.range = (D s : Subgroup Gₘ) := by
    change ((μ).toMonoidHom.comp t.toMonoidHom).range = _
    exact (MonoidHom.range_comp (μ).toMonoidHom t.toMonoidHom).trans
      (congrArg (fun J => J.map (μ).toMonoidHom)
        (boundaryPlaceInertiaLift_range M j hj hfield Q s))
  rw [← hD]
  ext a
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective _ v
    exact ⟨μ (t w), ⟨w, rfl⟩, (h w).symm⟩
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨_, ⟨qR w, rfl⟩, h w⟩

omit [CharZero k] [Field.FG k] [IsSepClosure k κ] [IsIntegral C]
  [CompactSpace X] [QuasiSeparatedSpace X] [IsProper c] [SmoothOfRelativeDimension 1 c]
  [IsNormalIntegral Y] [IsLocallyNoetherian Y] [ConnectedSpace Y]
  [IsCurveOver κ (Y).functionField] [Algebra.EssFiniteType κ (Y).functionField]
  [IsAlgClosed Ω] [IsSepClosure (Y).functionField Ω] [Algebra κ Ω] [Algebra k Ω]
  [IsScalarTower k κ Ω] [IsScalarTower κ (Y).functionField Ω] [QuasiCompact j] [QuasiSeparated j] in
include M j in
theorem criterion_finite_free :
    let hA := HasOpenNormalBasisInClass.of_surjective (FiniteGroupClass.pGroup_formation p)
      hG (TopologicalAbelianization.mkₜ Gₘ) (TopologicalAbelianization.surjective_mk Gₘ)
    let : Module ℤ_[p] (Additive Aₘ) := abelianProPModule p hA
    TopologicallyFinitelyGenerated Aₘ ∧ Module.IsTorsionFree ℤ_[p] (Additive Aₘ) := by
  intro hA moduleA
  have hp : IsUnit (p : κ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  obtain ⟨hfree, hfin⟩ := finite_free_abelianProP_curve M j p hp ξY
  let vs := AbelianProPQuotient.hasOpenNormalBasisInClass p Δ
  let b := continuousHom_padicLinearMap p vs hA (ContinuousMonoidHom.toContinuousMonoidHom E)
  let b' := continuousHom_padicLinearMap p hA vs
    (ContinuousMonoidHom.toContinuousMonoidHom (E).symm)
  have hb : Function.Surjective b := fun x => ⟨Additive.ofMul ((E).symm x.toMul),
    congrArg Additive.ofMul ((E).apply_symm_apply x.toMul)⟩
  have hb' : Function.Injective b' := fun x w h => Additive.toMul.injective
    ((E).symm.injective (congrArg Additive.toMul h))
  refine ⟨topologicallyFinitelyGenerated_of_finite_padicModule p hA
    (Module.Finite.of_surjective b hb), ?_⟩
  exact Function.Injective.moduleIsTorsionFree b' hb' b'.map_smul


local notation "J₀" => coefficientModelMap (specMap k κ) c i
local notation "rho" => geometricProPMetabelianConjugation k κ X (i ≫ c) ξY p

omit [Field.FG k] [IsIntegral C] [IsNormalIntegral Y] [IsLocallyNoetherian Y]
  [IsAlgClosed Ω] [QuasiCompact j] [QuasiSeparated j] in
include hj hfield hMiso hproj hbase in
theorem criterion_cusp_linear_no_periodic
    (s t₀ : M.openBoundaryPlaces j) (ht₀ : t₀ ≠ s)
    (hconst : ξY ≫ pullback.fst (specMap k κ) (i ≫ c) = ξ κ Ω)
    (hactual : (ξY ≫ u) ≫ (i ≫ c) = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hactual)).symm =
      ((nonempty_fiber_iso ((ξY ≫ u) ≫ (i ≫ c)) (ξ k κ)).some).symm)
    (h : ArithmeticProPMetabelianQuotient p q) (a : Gₘ) (q₀ : ℕ) (hq : 1 < q₀)
    (hχ : (cyclotomicCharacter κ p (r h).toRingEquiv : ℤ_[p]) = (q₀ : ℤ_[p]))
    (hI : ((D s : Subgroup Gₘ).map (rho h).toMonoidHom).map (MulAut.conj a).toMonoidHom = D s) :
    let : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
    let : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated c
    let : IsIntegral (pullback (specMap k κ) c) :=
      IsIntegral.of_isIso (pullbackSymmetry c (specMap k κ)).hom
    (∀ (n : ℕ), 0 < n → ∀ v,
      geometricPrimaryGaloisAut k κ c (ξY ≫ J₀) p ((r h) ^ n) v = v → v = 1) →
    let b := cuspFiberAffineEquiv (rho h) a (D s : Subgroup Gₘ) hI
    ∀ n : ℕ, 0 < n → ∀ v, (b.linear ^ n) v = v → v = 0 := by
  intro hcompact hqs hint hproper b n hn v hv
  let W := (D s : Subgroup Gₘ).map (TopologicalAbelianization.mk Gₘ)
  let V := (primaryQuotientMap p (boundaryPlaceInertiaHom M j hj hfield Q s)).toMonoidHom.range
  let F := TopologicalAbelianization.congr (rho h)
  let f := geometricPrimaryGaloisAut k κ (i ≫ c) ξY p (r h)
  have hline : V.map (E).toMonoidHom = W := criterion_primary_line k κ c i M j hj hfield Q p s
  have he (x : B) : E (f x) = F (E x) :=
    metabelianPrimaryAbelianEquiv_action k κ (i ≫ c) ξY p h x
  have hW : W.map F.toMonoidHom = W :=
    cuspInertiaLine_map_eq (rho h) a (D s : Subgroup Gₘ) hI
  let cbar := pullback.fst (specMap k κ) c
  let : Smooth cbar := inferInstance
  let : IsIntegrallyClosed Γ(Spec (.of κ), ⊤) := IsIntegrallyClosed.of_equiv
    (Scheme.ΓSpecIso (.of κ)).symm.commRingCatIsoToRingEquiv
  let : IsNormalIntegral (pullback (specMap k κ) c) := IsNormalIntegral.of_stalks _
    (fun z => (Smooth.isDomain_and_isIntegrallyClosed_stalk cbar z).2)
  let : IsLocallyNoetherian (pullback (specMap k κ) c) :=
    LocallyOfFiniteType.isLocallyNoetherian cbar
  have hfix : ∀ (hV : V.map f.toMonoidHom = V) (n : ℕ), 0 < n → ∀ w : B ⧸ V,
      (QuotientGroup.congr V V f.toMulEquiv hV ^ n) w = w → w = 1 :=
    primaryCuspQuotient_no_periodic_of_aligned_frobenius k κ c i M Miso hMiso
      j hj hproj hbase hfield Q p s t₀ ht₀ hconst hactual halign (r h) q₀ hq hχ hproper
  have hfix' := eq_one_of_periodic_mod_cuspLine_of_equiv_symm W V (E).toMulEquiv hline
    F.toMulEquiv f.toMulEquiv hW he hfix n hn v.toMul
  apply Additive.toMul.injective
  exact hfix' (Additive.ofMul.injective
    ((cuspFiberAffineEquiv_linear_pow (rho h) a (D s) hI n v.toMul).symm.trans hv))

include hj hfield in
/-- The original inertia group at one marked geometric cusp, inside the
kernel of the original metabelian arithmetic projection. -/
def criterionCuspKernel (s : M.openBoundaryPlaces j) : ClosedSubgroup (r).toMonoidHom.ker :=
  ⟨(D s : Subgroup Gₘ).map (e).toMonoidHom,
    ((D s).isClosed'.isCompact.image (e).continuous).isClosed⟩

omit [Field.FG k] [CharZero κ] [IsAlgClosed κ] [IsIntegral C]
  [IsProper c] [SmoothOfRelativeDimension 1 c] [IsNormalIntegral Y] [IsLocallyNoetherian Y]
  [CompactSpace Y] [Algebra κ (Y).functionField] [IsCurveOver κ (Y).functionField]
  [Algebra.EssFiniteType κ (Y).functionField] [IsAlgClosed Ω] [IsSepClosure (Y).functionField Ω]
  [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω] [IsScalarTower κ (Y).functionField Ω] in
private theorem criterion_marked_element_exponent
    (h : ArithmeticProPMetabelianQuotient p q) (x : Gₘ)
    (q₀ : ℕ) (hχ : (cyclotomicCharacter κ p (r h).toRingEquiv : ℤ_[p]) = (q₀ : ℤ_[p]))
    (hx : ProCGroups.Subgroup.conjNormalContinuousMulEquiv (r).toMonoidHom.ker h (e x) =
      padicPowerHom p hP (e x)
        (Multiplicative.ofAdd (cyclotomicCharacter κ p (r h).toRingEquiv : ℤ_[p]))) :
    rho h x = x ^ q₀ := by
  apply (e).injective
  have hh : e (rho h x) =
      ProCGroups.Subgroup.conjNormalContinuousMulEquiv (r).toMonoidHom.ker h (e x) :=
    (e).apply_symm_apply _
  have hPower := padicPowerHom_int p hP (e x) (q₀ : ℤ)
  have hPower' : padicPowerHom p hP (e x) (Multiplicative.ofAdd (q₀ : ℤ_[p])) = (e x) ^ q₀ := by
    simpa only [Int.cast_natCast, zpow_natCast] using hPower
  exact hh.trans (hx.trans ((congrArg (fun a : ℤ_[p] =>
    padicPowerHom p hP (e x) (Multiplicative.ofAdd a)) hχ).trans
    (hPower'.trans (map_pow e x q₀).symm)))

omit [Field.FG k] [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c]
  [IsNormalIntegral Y] [IsLocallyNoetherian Y] [CompactSpace Y]
  [IsCurveOver κ (Y).functionField] [Algebra.EssFiniteType κ (Y).functionField]
  [IsAlgClosed Ω] [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
  [IsScalarTower κ (Y).functionField Ω] [QuasiCompact j] [QuasiSeparated j] in
include hj hfield in
private theorem criterion_marked_inertia_preserved
    (s : M.openBoundaryPlaces j) (d : ArithmeticProPMetabelianQuotient p q)
    (hd : d ∈ Subgroup.normalizer ((((D s : Subgroup Gₘ).map (e).toMonoidHom).map
      (r).toMonoidHom.ker.subtype) : Set (ArithmeticProPMetabelianQuotient p q))) :
    (D s : Subgroup Gₘ).map (rho d).toMonoidHom = D s := by
  let ι := (r).toMonoidHom.ker.subtype.comp (e).toMonoidHom
  have hc : ι.comp (rho d).toMonoidHom = (MulAut.conj d).toMonoidHom.comp ι :=
    MonoidHom.ext (geometricProPMetabelianConjugation_apply k κ X (i ≫ c) ξY p d)
  have hD : (D s : Subgroup Gₘ).map ι =
      ((D s : Subgroup Gₘ).map (e).toMonoidHom).map (r).toMonoidHom.ker.subtype :=
    (Subgroup.map_map _ _ _).symm
  apply Subgroup.map_injective (f := ι) (Subtype.val_injective.comp (e).injective)
  rw [Subgroup.map_map, hc, ← Subgroup.map_map, hD]
  exact Subgroup.mem_normalizer_iff_map_conj_eq.mp hd


omit [CompactSpace X] [QuasiSeparatedSpace X]
  [IsNormalIntegral Y] [IsLocallyNoetherian Y] [ConnectedSpace Y] [CompactSpace Y]
  [Algebra κ (Y).functionField] [IsCurveOver κ (Y).functionField]
  [Algebra.EssFiniteType κ (Y).functionField]
  [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
  [IsScalarTower κ (Y).functionField Ω] in
private theorem criterion_frobenius_for_open (V : OpenSubgroup Gal(κ/k)) :
    let : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
    let : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated c
    let : IsIntegral (pullback (specMap k κ) c) :=
      IsIntegral.of_isIso (pullbackSymmetry c (specMap k κ)).hom
    ∃ (σ : Gal(κ/k)) (q₀ : ℕ), σ ∈ V ∧ 1 < q₀ ∧
      (cyclotomicCharacter κ p σ.toRingEquiv : ℤ_[p]) = (q₀ : ℤ_[p]) ∧
      ∀ (n : ℕ), 0 < n → ∀ v,
        geometricPrimaryGaloisAut k κ c (ξY ≫ J₀) p (σ ^ n) v = v → v = 1 := by
  intro hcompact hqs hint
  let : IsOpenImmersion J₀ := MorphismProperty.of_isPullback
    (coefficientBaseChange_isPullback (specMap k κ) c i).flip (inferInstance : IsOpenImmersion i)
  obtain ⟨σ, q₀, hσ, hq, hroots, hproper⟩ :=
    exists_proper_frobenius_no_periodic_primary_classes_without_section k κ c p V Y J₀ Ω
  let χ := cyclotomicCharacter κ p σ.toRingEquiv
  have hχ : (χ : ℤ_[p]) = (q₀ : ℤ_[p]) := by
    apply cyclotomicCharacter_eq_natCast_of_root_powers (K := κ) p σ.toRingEquiv q₀
    intro n a ha
    let m : sigmaTorsionIndices ({p} : Set ℕ) :=
      ⟨⟨p ^ n, pow_pos (Fact.out : p.Prime).pos n⟩,
        FiniteGroupClass.IsSigmaNumber.prime_pow_of_mem (Set.mem_singleton p) Fact.out⟩
    exact hroots m a ha
  exact ⟨σ, q₀, hσ, hq, hχ, hproper⟩

omit [Field.FG k] [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c]
  [IsNormalIntegral Y] [IsLocallyNoetherian Y] [CompactSpace Y]
  [IsCurveOver κ (Y).functionField] [Algebra.EssFiniteType κ (Y).functionField]
  [IsAlgClosed Ω] [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
  [IsScalarTower κ (Y).functionField Ω] [QuasiCompact j] [QuasiSeparated j] in
include hj hfield in
theorem criterion_marked_lifts
    (s : M.openBoundaryPlaces j) (x z : Gₘ) (hxI : x ∈ D s)
    (I : ClosedSubgroup (r).toMonoidHom.ker) (hzmem : e z ∈ I)
    (hcyc : IsCyclotomicType p r hP I)
    (hCusp : IsCyclotomicType p r hP (criterionCuspKernel k κ c i M j hj hfield Q p s))
    (σ : Gal(κ/k)) (q₀ : ℕ)
    (hχ : (cyclotomicCharacter κ p σ.toRingEquiv : ℤ_[p]) = (q₀ : ℤ_[p]))
    (h d : ArithmeticProPMetabelianQuotient p q)
    (hh : h ∈ Subgroup.normalizer
      (I.toSubgroup.map (r).toMonoidHom.ker.subtype : Set (ArithmeticProPMetabelianQuotient p q)))
    (hd : d ∈ Subgroup.normalizer
      ((criterionCuspKernel k κ c i M j hj hfield Q p s).toSubgroup.map
        (r).toMonoidHom.ker.subtype : Set (ArithmeticProPMetabelianQuotient p q)))
    (hhσ : r h = σ) (hdσ : r d = σ) :
    ∃ a : Gₘ, (((D s : Subgroup Gₘ).map (rho h).toMonoidHom).map (MulAut.conj a).toMonoidHom =
      D s) ∧ rho h z = z ^ q₀ ∧ a * rho h x * a⁻¹ = x ^ q₀ := by
  let Iₛ := criterionCuspKernel k κ c i M j hj hfield Q p s
  obtain ⟨a, ha⟩ := geometricProPMetabelianConjugation_same_label k κ X (i ≫ c) ξY p h d
    (hdσ.trans hhσ.symm)
  have heI : ((D s : Subgroup Gₘ).map (rho h).toMonoidHom).map (MulAut.conj a).toMonoidHom =
      D s := by
    rw [Subgroup.map_map, show (MulAut.conj a).toMonoidHom.comp (rho h).toMonoidHom =
      (rho d).toMonoidHom from MonoidHom.ext ha]
    exact criterion_marked_inertia_preserved k κ c i M j hj hfield Q p s d
      (by simpa only [Iₛ, criterionCuspKernel] using hd)
  have hzp : rho h z = z ^ q₀ := by
    apply criterion_marked_element_exponent k κ c i (Ω := Ω) p h z q₀
    · rw [hhσ]; exact hχ
    · apply Subtype.ext
      exact hcyc.2 h hh (e z) hzmem
  have hxp : a * rho h x * a⁻¹ = x ^ q₀ := by
    rw [ha x]
    apply criterion_marked_element_exponent k κ c i (Ω := Ω) p d x q₀
    · rw [hdσ]; exact hχ
    · apply Subtype.ext
      exact hCusp.2 d hd (e x) (show e x ∈ Iₛ from ⟨x, hxI, rfl⟩)
  exact ⟨a, heI, hzp, hxp⟩

omit [IsNormalIntegral Y] [IsLocallyNoetherian Y] [CompactSpace Y]
  [Algebra κ (Y).functionField] [IsCurveOver κ (Y).functionField]
  [Algebra.EssFiniteType κ (Y).functionField]
  [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
  [IsScalarTower κ (Y).functionField Ω] in
/-- A single actual Frobenius has lifts in both open cyclotomic normalizers. -/
theorem criterion_common_frobenius
    (I J : ClosedSubgroup (r).toMonoidHom.ker)
    (hI : IsCyclotomicType p r hP I) (hJ : IsCyclotomicType p r hP J) :
    let N (L : ClosedSubgroup (r).toMonoidHom.ker) :=
      Subgroup.normalizer (L.toSubgroup.map (r).toMonoidHom.ker.subtype :
        Set (ArithmeticProPMetabelianQuotient p q))
    let : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
    let : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated c
    let : IsIntegral (pullback (specMap k κ) c) :=
      IsIntegral.of_isIso (pullbackSymmetry c (specMap k κ)).hom
    ∃ (h d : ArithmeticProPMetabelianQuotient p q) (q₀ : ℕ),
      h ∈ N I ∧ d ∈ N J ∧ r d = r h ∧ 1 < q₀ ∧
      (cyclotomicCharacter κ p (r h).toRingEquiv : ℤ_[p]) = (q₀ : ℤ_[p]) ∧
      ∀ (n : ℕ), 0 < n → ∀ v,
        geometricPrimaryGaloisAut k κ c (ξY ≫ J₀) p ((r h) ^ n) v = v → v = 1 := by
  intro N hcompact hqs hint
  let V := (N I).map (r).toMonoidHom ⊓ (N J).map (r).toMonoidHom
  have hV : IsOpen (V : Set Gal(κ/k)) := hI.1.inter hJ.1
  let V' : OpenSubgroup Gal(κ/k) := ⟨V, hV⟩
  obtain ⟨σ, q₀, hσ, hq, hχ, hproper⟩ :=
    criterion_frobenius_for_open k κ c i p V' (Ω := Ω)
  obtain ⟨⟨h, hh, hhσ⟩, ⟨d, hd, hdσ⟩⟩ := (show σ ∈ V from hσ)
  have he : r h = σ := hhσ
  let PeriodicFree (τ : Gal(κ/k)) : Prop :=
    ∀ (n : ℕ), 0 < n → ∀ v,
      geometricPrimaryGaloisAut k κ c (ξY ≫ J₀) p (τ ^ n) v = v → v = 1
  have hproper' : PeriodicFree (r h) := (congrArg PeriodicFree he.symm).mp hproper
  have hχ' : (cyclotomicCharacter κ p (r h).toRingEquiv : ℤ_[p]) = (q₀ : ℤ_[p]) :=
    (congrArg (fun τ : Gal(κ/k) => (cyclotomicCharacter κ p τ.toRingEquiv : ℤ_[p])) he).trans hχ
  exact ⟨h, d, q₀, hh, hd, hdσ.trans he.symm, hq, hχ', hproper'⟩

end AnabelianGeometry.WeightFiltration
