/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.FunctionFields.OpenPairFunctionField
public import Nyll.AlgebraicCurves.Models.Ramification.BoundaryNormalizationPrimes
public import Nyll.AnabelianGeometry.WeightFiltration.SeparableGenericPointAlgebra
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.DescendedOpenBoundaryProjections
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.DescendedOpenPrimaryInertiaKernelTransfer
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitBoundaryValuationKernel
public import Nyll.EtaleFundamentalGroups.GaloisCovers.RelativeMarkedFibreSplitSections

/-! # Inertia on the actual split boundary of the descended open -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory Limits
open AnabelianGeometry.ArithmeticIsomorphisms EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open NeronModelInfra EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

variable {R E K Ω : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
  [Field E] [Field K] [CharZero K] [IsAlgClosed K]
  [Algebra R E] [IsFractionRing R E] [Algebra E K] [Algebra R K] [IsScalarTower R E K]
  [IsSepClosure E K] [Field Ω] [IsSepClosed Ω]
  [Algebra E Ω] [Algebra K Ω] [IsScalarTower E K Ω]
  {C U : Scheme} (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (i : U ⟶ Limits.pullback c (Spec.algebraMap R E)) [IsOpenImmersion i]
  [CompactSpace U] [QuasiSeparatedSpace U]
  [IsIntegral (Limits.pullback c (Spec.algebraMap R K))]

local notation "bRE" => Spec.algebraMap R E
local notation "bRK" => Spec.algebraMap R K
local notation "bEK" => Spec.algebraMap E K
local notation "cE" => pullback.snd c bRE
local notation "cK" => pullback.snd c bRK
local notation "s" => i ≫ cE
local notation "Ubar" => Limits.pullback bEK s

variable [IsIntegral (Limits.pullback (Spec.algebraMap E K)
  (i ≫ Limits.pullback.snd c (Spec.algebraMap R E)))]
variable [CompactSpace (Limits.pullback (Spec.algebraMap E K)
  (i ≫ Limits.pullback.snd c (Spec.algebraMap R E)) : Scheme)]
variable [Algebra (Limits.pullback (Spec.algebraMap E K)
  (i ≫ Limits.pullback.snd c (Spec.algebraMap R E))).functionField Ω]
variable [IsSepClosure (Limits.pullback (Spec.algebraMap E K)
  (i ≫ Limits.pullback.snd c (Spec.algebraMap R E))).functionField Ω]
variable (V : ValuationSubring K) [Algebra R V] [IsScalarTower R V K]
  [IsLocalHom (algebraMap R V)]
variable (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]

/-- For the literal geometric fibre of the split marked curve, the kernel of
its map to the proper fibre vanishes in the tame torsion-free coinvariants. -/
theorem descendedOpen_splitBoundary_tameKernel
    (h : bRK = bEK ≫ bRE) {I : Type} (m : I → (Spec (.of E) ⟶ Limits.pullback c bRE))
    (hm : ∀ k, m k ≫ cE = 𝟙 _)
    (hdisj : ∀ k l, k ≠ l → Disjoint (Set.range (m k)) (Set.range (m l)))
    (hmarks : (Set.range i)ᶜ = ⋃ k, Set.range (m k)) :
    let x := (Ubar).genericExtensionMorphism Ω
    ∀ (_hcoef : x ≫ pullback.fst bEK s = ξ K Ω)
      (hbase : (x ≫ pullback.snd bEK s) ≫ s = ξ E Ω),
    let δ := coefficientProjectionConjugator E K Ω s (x ≫ pullback.snd bEK s) hbase
    ∀ f : V.inertiaSubgroup E →* V.inertiaSubgroup E,
    (∀ d : V.inertiaSubgroup E, (f d).val.val = δ * d.val.val * δ⁻¹) →
    let j := descendedOpenEtaInclusion c bRE bRK h i
    let _ : IsOpenImmersion j := descendedOpen_isOpenImmersion c bRE bRK h i
    let T := π₁ᵗ(cK, j, x)
    let e := tameProjectionEquivOfCharZero cK j x
    let op := (fundamentalGroupHom j x).comp (ContinuousMonoidHom.toContinuousMonoidHom e.symm)
    let l := ((V.decompositionSubgroup E).subtype.comp (V.inertiaSubgroup E).subtype).comp f
    let ρ := (geometricPrimaryGaloisRepresentation E K s x p (TwoPrimeSet.primaryCongr p e)).comp l
    LinearMap.ker (AbelianProPQuotient.mapLinear p T op) ≤
      LinearMap.ker (inertiaTorsionFreeProjection p ρ) := by
  intro x hcoef hbase δ f hf j hj T e op l ρ
  let : IsOpenImmersion j := hj
  let : IsProper cK := MorphismProperty.of_isPullback (P := @IsProper)
    (CategoryTheory.IsPullback.of_hasPullback c bRK) inferInstance
  let : SmoothOfRelativeDimension 1 cK := SmoothOfRelativeDimension.pullback_snd 1 c bRK
  let F := (Ubar).functionField
  let : Algebra K F := (baseToFunctionField (j ≫ cK)).toAlgebra
  let M : CurveModel K F := literalOpenPairModel cK j
  let eC := descendedOpenProperIso c bRE bRK h ≪≫ pullbackSymmetry bEK cE
  obtain ⟨he, hproj, hbaseC⟩ := descendedOpenEtaInclusion_boundaryProjections c i h
  have hJbase : j ≫ cK = pullback.fst bEK s := hbaseC
  let : IsScalarTower K F Ω := genericExtensionMorphism_scalarTower_of_coefficient
    (j ≫ cK) ((congrArg (x ≫ ·) hJbase).trans hcoef)
  let jM : (Ubar) ⟶ M.C := j
  let : IsOpenImmersion jM := hj
  have hfield : algebraMap F F =
      (j.functionFieldMap (Scheme.Hom.denseRange_of_isOpenImmersion j)).comp
        M.ffEquiv.toRingHom := by
    apply RingHom.ext
    intro z
    exact (j.functionFieldRingEquivOfIsOpenImmersion.apply_symm_apply z).symm
  have hSplit := relativeMarkedFibre_splitBoundarySections cE i m hm hdisj hmarks
    M eC he jM hproj hbaseC
  let : ∀ P : M.openBoundaryPlaces jM, IsScalarTower K P.val.toValuationSubring Ω :=
    fun P => IsScalarTower.of_algebraMap_eq (fun t => by
      change algebraMap K Ω t = algebraMap F Ω (algebraMap K F t)
      exact IsScalarTower.algebraMap_apply K F Ω t)
  let Q := M.boundaryNormalizationPrimes (Ω := Ω) jM
  let : ∀ P, (Q P).IsMaximal := fun P =>
    M.boundaryNormalizationPrimes_isMaximal jM P
  have hBoundary := splitBoundary_valuationInertia_compactificationKernel_conjugateLabel (R := R)
    E K cE i M eC he jM (Scheme.Hom.denseRange_of_isOpenImmersion jM) hproj hbaseC hfield Q
    V p hcoef hbase hSplit f hf
  exact descendedOpen_geometricPrimary_tameBoundaryKernel s cK j x p l hBoundary

end AnabelianGeometry.WeightFiltration
