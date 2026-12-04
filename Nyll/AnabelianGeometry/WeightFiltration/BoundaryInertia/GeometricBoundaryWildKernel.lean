/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.LiteralGeometricBoundaryWildPrime
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.ClosedCuspNormalizationPrimeCoverage
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.LiteralFieldWildImage
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.SuppliedPlaceWildImage
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildGenerators

/-! # Wild inertia under constant base change -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory AlgebraicGeometry.SmoothProperCurve AlgebraicCurve
open SchemeTheory EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame
open NeronModelInfra AnabelianGeometry.CuspidalInertia

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] normalizationCommAlgGaloisAction
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

variable (k κ : Type) [Field k] [Field κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
  {C U : Scheme} [IsIntegral C] [IsIntegral U] (c : C ⟶ Spec (.of k))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (i : U ⟶ C) [IsOpenImmersion i]

local notation "Z" => pullback c (specMap k κ)
local notation "Y" => pullback (specMap k κ) (i ≫ c)
local notation "d" => pullback.snd c (specMap k κ)
local notation "a" => pullback.fst c (specMap k κ)
local notation "u" => pullback.snd (specMap k κ) (i ≫ c)

variable [IsIntegral (pullback c (specMap k κ))] [IsIntegral (pullback (specMap k κ) (i ≫ c))]
  (j : pullback (specMap k κ) (i ≫ c) ⟶ pullback c (specMap k κ)) [IsOpenImmersion j]
  [IsProper (pullback.snd c (specMap k κ))]
  [SmoothOfRelativeDimension 1 (pullback.snd c (specMap k κ))]

local notation "L" => Scheme.functionField (pullback c (specMap k κ))
local notation "F" => C.functionField

variable (Ω : Type) [Field Ω] [IsSepClosed Ω]
  [Algebra (Scheme.functionField (pullback c (specMap k κ))) Ω]
  [IsSepClosure (Scheme.functionField (pullback c (specMap k κ))) Ω]
  [Algebra C.functionField Ω] [IsSepClosure C.functionField Ω] [Algebra κ Ω] [Algebra k Ω]
  [Algebra C.functionField (Scheme.functionField (pullback c (specMap k κ)))]
  [Algebra k C.functionField]
  [IsScalarTower C.functionField (Scheme.functionField (pullback c (specMap k κ))) Ω]
  [IsScalarTower k κ Ω] [IsScalarTower k C.functionField Ω]
  [Algebra (Scheme.functionField (pullback c (specMap k κ)))
    (Scheme.functionField (pullback (specMap k κ) (i ≫ c)))]
  [Algebra (Scheme.functionField (pullback (specMap k κ) (i ≫ c))) Ω]
  [IsSepClosure (Scheme.functionField (pullback (specMap k κ) (i ≫ c))) Ω]
  [IsScalarTower (Scheme.functionField (pullback c (specMap k κ)))
    (Scheme.functionField (pullback (specMap k κ) (i ≫ c))) Ω]

local notation "M" => CurveModel.ofSmoothProperCurve (k := κ) (C := Z) d

/-- The native kernel of tame restriction on the geometric open maps onto
the native kernel of tame restriction on the original arithmetic open. -/
theorem boundaryWildKernel_map_constantBaseChange
    (r : ℕ) [Fact r.Prime] [CharP k r]
    (hRange : Set.range (⇑j : (Y : Scheme) → (Z : Scheme)) = (⇑a) ⁻¹' Set.range i)
    (pg : Spec L ⟶ Y) [IsDominant pg] [IsPreimmersion pg] [QuasiCompact pg]
    (pa : Spec F ⟶ U) [IsDominant pa] [IsPreimmersion pa] [QuasiCompact pa]
    [IsNormalIntegral (Y : Scheme)] [IsNormalIntegral U]
    (hpg : pg ≫ j = (Z : Scheme).fromSpecStalk (genericPoint (Z : Scheme)))
    (hpa : pa ≫ i = C.fromSpecStalk (genericPoint C))
    (hj : DenseRange (⇑j : (Y : Scheme) → (Z : Scheme)))
    (hfield : algebraMap L (Scheme.functionField (pullback (specMap k κ) (i ≫ c))) =
      j.functionFieldMap hj)
    (hchart : (Y : Scheme).genericExtensionMorphism Ω ≫ 𝟙 Y = ξ L Ω ≫ pg)
    (hpoint : (ξ L Ω ≫ pg) ≫ u = ξ F Ω ≫ pa)
    (hk : algebraMap k F = baseToFunctionField c)
    (hκ : ∀ t : κ, algebraMap L Ω (baseToFunctionField d t) = algebraMap κ Ω t) :
    let _ : Algebra κ L := (baseToFunctionField d).toAlgebra
    ∀ (_hF : algebraMap F L = (M).constantBaseEmbedding c (Iso.refl Z)),
      (boundaryWildKernel κ L Ω d j pg).map
        (pointedFundamentalGroupHom u (ξ L Ω ≫ pg) (ξ F Ω ≫ pa) hpoint).toMonoidHom =
      boundaryWildKernel k F Ω c i pa := by
  intro alg hF
  let : CharP κ r := charP_of_injective_ringHom (algebraMap k κ).injective r
  let : IsScalarTower κ L Ω := IsScalarTower.of_algebraMap_eq (fun t => (hκ t).symm)
  let (v : (M).openBoundaryPlaces j) : Algebra v.val.toValuationSubring Ω :=
    Algebra.ofSubsemiring v.val.toValuationSubring
  let (v : (M).openBoundaryPlaces j) : IsScalarTower v.val.toValuationSubring L Ω :=
    IsScalarTower.of_algebraMap_eq' rfl
  let a₀ := pointedFundamentalGroupHom u (ξ L Ω ≫ pg) (ξ F Ω ≫ pa) hpoint
  let G := boundaryWildKernel κ L Ω d j pg
  let A := boundaryWildKernel k F Ω c i pa
  let Zp := SchemeHomOver (𝟙 (Spec (.of κ))) d
  let x (s : Zp) : closedPoints (Z : Scheme) := pointEquivClosedPoint d s
  have hx (s : Zp) : (M).pointEquivPlace s ∈ (M).openBoundaryPlaces j ↔
      (x s).val ∉ Set.range j := by
    let E : closedPoints (Z : Scheme) ≃ Place κ L := (M).placeEquiv
    change (E.symm (E (x s))).val ∉ Set.range j ↔ _
    exact (congrArg (fun z : closedPoints (Z : Scheme) => z.val ∉ Set.range j)
      (E.symm_apply_apply (x s))).to_iff
  have hboundary (s : Zp) : (M).pointEquivPlace s ∈ (M).openBoundaryPlaces j ↔
      a (x s).val ∉ Set.range i := by
    rw [hx s, hRange]
    rfl
  have hClosed (s : Zp) : IsClosed ({a (x s).val} : Set C) := by
    have h := (M).constantPullbackProjection_isClosedPoint c (Iso.refl Z) (x s)
    have hh : IsClosed ({((𝟙 (Z : Scheme)) ≫ a) (x s).val} : Set C) := h
    exact (congrArg (fun f : Z ⟶ C => IsClosed ({f (x s).val} : Set C))
      (Category.id_comp a)) ▸ hh
  have hgeom_base : (pg ≫ j) ≫ d = ξ κ L := by
    rw [hpg]
    exact fromSpecStalk_genericPoint_comp_base d
  let WG (v : Place κ L) : Subgroup (π₁ᵉᵗ(ξ L Ω ≫ pg)) := by
    let R := v.toValuationSubring
    let _ : Algebra R Ω := Algebra.ofSubsemiring R
    let _ : IsScalarTower R L Ω := IsScalarTower.of_algebraMap_eq' rfl
    exact ⨆ Q : MaximalSpectrum (normalizationCommAlgCat R Ω),
      let _ : Q.asIdeal.IsMaximal := Q.isMaximal
      (actualNormalizationWildSubgroup R L Ω Q.asIdeal).map
        ((fieldSourceAbsoluteGaloisHom L Ω pg).toMonoidHom.comp
          (actualNormalizationInertiaInclusion R L Ω Q.asIdeal).hom')
  have hgeom (s : Zp) :
      normalizationWildImageAt κ L Ω d j pg (x s).val
        (mem_closedPoints_iff.mp (x s).property) = WG ((M).pointEquivPlace s) := by
    have hp := closedPointSourcePlace_eq_literal_model d (x s) (pg ≫ j) hpg hgeom_base
    have hW := normalizationWildImageAt_eq_iSup_suppliedPlaceWild
      κ L Ω d j pg hgeom_base r (x s)
    exact hW.trans (congrArg WG hp)
  have ha₀ (s : Zp) (hs : (M).pointEquivPlace s ∈ (M).openBoundaryPlaces j) :=
    native_geometricWild_at_contractedPrime k κ c i j Ω r pg pa hj hfield hchart hpoint
      hk hκ hF s hs (hClosed s)
  have hG : G ≤ A.comap a₀.toMonoidHom := by
    change boundaryWildKernel κ L Ω d j pg ≤ A.comap a₀.toMonoidHom
    rw [boundaryWildKernel_eq_closed_generator_subgroup κ L Ω d j pg r]
    apply Subgroup.topologicalClosure_minimal
    · apply (Subgroup.closure_le (K := _)).2
      rintro g ⟨z, hz, hb, hg⟩
      let z' : closedPoints (Z : Scheme) := ⟨z, mem_closedPoints_iff.mpr hz⟩
      let s : Zp := (pointEquivClosedPoint d).symm z'
      have hx' : x s = z' := (pointEquivClosedPoint d).apply_symm_apply z'
      have hsz : (x s).val = z := congrArg Subtype.val hx'
      have hs : (M).pointEquivPlace s ∈ (M).openBoundaryPlaces j :=
        (hx s).mpr (hsz.symm ▸ hb)
      have hg' : g ∈ normalizationWildImageAt κ L Ω d j pg (x s).val
          (mem_closedPoints_iff.mp (x s).property) := by
        simpa only [hsz] using hg
      rw [hgeom s] at hg'
      change a₀ g ∈ A
      have hW : (WG ((M).pointEquivPlace s)).map a₀.toMonoidHom ≤ A := by
        dsimp only [WG]
        rw [Subgroup.map_iSup]
        apply iSup_le
        intro Q
        obtain ⟨Qa, hQa, _, hI⟩ := ha₀ s hs Q.asIdeal Q.isMaximal
        rw [hI]
        let A₀ := C.presheaf.stalk (a (x s).val)
        let : IsDiscreteValuationRing A₀ :=
          SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed
            c (a (x s).val) (hClosed s)
        let : Algebra A₀ Ω := ((algebraMap F Ω).comp (algebraMap A₀ F)).toAlgebra
        let : IsScalarTower A₀ F Ω := IsScalarTower.of_algebraMap_eq' rfl
        let W (P : MaximalSpectrum (normalizationCommAlgCat A₀ Ω)) := by
          let _ : P.asIdeal.IsMaximal := P.isMaximal
          exact (actualNormalizationWildSubgroup A₀ F Ω P.asIdeal).map
            ((fieldSourceAbsoluteGaloisHom F Ω pa).toMonoidHom.comp
              (actualNormalizationInertiaInclusion A₀ F Ω P.asIdeal).hom')
        have hW := normalizationWildImageAt_eq_iSup_literalField
          k Ω c i pa hpa (a (x s).val) (hClosed s)
        have hle : W ⟨Qa, hQa⟩ ≤ normalizationWildImageAt k F Ω c i pa
            (a (x s).val) (hClosed s) := (le_iSup W ⟨Qa, hQa⟩).trans hW.ge
        intro g₀ hg₀
        have hb₀ : g₀ ∈ boundaryWildGenerators k F Ω c i pa :=
          ⟨a (x s).val, hClosed s, (hboundary s).mp hs, hle hg₀⟩
        exact Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure hb₀)
      exact hW ⟨g, hg', rfl⟩
    · exact (boundaryWildKernel_isClosed k F Ω c i pa).preimage a₀.continuous
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr hG) ?_
  change boundaryWildKernel k F Ω c i pa ≤ G.map a₀.toMonoidHom
  rw [boundaryWildKernel_eq_closed_generator_subgroup k F Ω c i pa r]
  apply Subgroup.topologicalClosure_minimal
  · apply (Subgroup.closure_le (K := _)).2
    rintro g ⟨y, hy, hb, hg⟩
    let A₀ := C.presheaf.stalk y
    let : IsDiscreteValuationRing A₀ :=
      SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c y hy
    let : Algebra A₀ Ω := ((algebraMap F Ω).comp (algebraMap A₀ F)).toAlgebra
    let : IsScalarTower A₀ F Ω := IsScalarTower.of_algebraMap_eq' rfl
    let WA (P : MaximalSpectrum (normalizationCommAlgCat A₀ Ω)) := by
      let _ : P.asIdeal.IsMaximal := P.isMaximal
      exact (actualNormalizationWildSubgroup A₀ F Ω P.asIdeal).map
        ((fieldSourceAbsoluteGaloisHom F Ω pa).toMonoidHom.comp
          (actualNormalizationInertiaInclusion A₀ F Ω P.asIdeal).hom')
    have hA := normalizationWildImageAt_eq_iSup_literalField k Ω c i pa hpa y hy
    have hle : (⨆ P, WA P) ≤ G.map a₀.toMonoidHom := by
      apply iSup_le
      intro P
      obtain ⟨s, hsy, Q, hQ, hQP⟩ :=
        exists_geometric_place_prime_contracting_original k κ c Ω hk hκ y hy
          hF P.asIdeal P.isMaximal
      change a (s.val (IsLocalRing.closedPoint κ)) = y at hsy
      have hs : (M).pointEquivPlace s ∈ (M).openBoundaryPlaces j :=
        (hboundary s).mpr (hsy.symm ▸ hb)
      -- Compare the contracted prime after transporting the original stalk along hsy.
      revert hQP
      revert P
      subst y
      intro P hQP
      obtain ⟨Qa, hQa, hQaQ, hI⟩ := ha₀ s hs Q hQ
      let R := ((M).pointEquivPlace s).toValuationSubring
      let _ : Algebra R Ω := Algebra.ofSubsemiring R
      have hEq : Qa = P.asIdeal :=
        NormalizationPrimeContractsAlongAmbient.unique (A := A₀) (R := R) hQaQ hQP
      have hP : (⟨Qa, hQa⟩ : MaximalSpectrum (normalizationCommAlgCat A₀ Ω)) = P :=
        MaximalSpectrum.ext hEq
      rw [← hP]
      have hI' : _ = WA ⟨Qa, hQa⟩ := hI
      rw [← hI']
      apply Subgroup.map_mono
      have hG' : WG ((M).pointEquivPlace s) ≤ G := by
        rw [← hgeom s]
        intro g₀ hg₀
        have hb₀ : g₀ ∈ boundaryWildGenerators κ L Ω d j pg :=
          ⟨(x s).val, mem_closedPoints_iff.mp (x s).property, (hx s).mp hs, hg₀⟩
        exact Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure hb₀)
      let v := (M).pointEquivPlace s
      let _ : IsScalarTower R L Ω := IsScalarTower.of_algebraMap_eq' rfl
      let Wr (P : MaximalSpectrum (normalizationCommAlgCat R Ω)) := by
        let _ : P.asIdeal.IsMaximal := P.isMaximal
        exact (actualNormalizationWildSubgroup R L Ω P.asIdeal).map
          ((fieldSourceAbsoluteGaloisHom L Ω pg).toMonoidHom.comp
            (actualNormalizationInertiaInclusion R L Ω P.asIdeal).hom')
      have hQQ : Wr ⟨Q, hQ⟩ ≤ WG v := le_iSup Wr ⟨Q, hQ⟩
      exact hQQ.trans hG'
    exact hle (hA ▸ hg)
  · exact ((boundaryWildKernel_isClosed κ L Ω d j pg).isCompact.image a₀.continuous).isClosed

end AnabelianGeometry.WeightFiltration
