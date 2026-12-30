/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.GenericFieldSourceWildScalarComparison
public import Nyll.EtaleFundamentalGroups.Tame.WildKernelComparison
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceStalkComparison

/-! # The tame kernel in a supplied generic field chart -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open CategoryTheory.PreGaloisCategory
open ProCGroups SchemeTheory NeronModelInfra

namespace EtaleFundamentalGroups.Tame

universe u

attribute [local instance] Inertia.normalizationCommAlgGaloisAction
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

variable (k F K Ω : Type u) [Field k] [Field F] [Field K] [Field Ω]
  [Algebra F K] [Algebra F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  [IsSepClosure F Ω] [IsSepClosure K Ω] [IsSepClosed Ω]
  {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ C) [IsOpenImmersion j]
  (p : Spec (.of F) ⟶ U) (q : Spec (.of K) ⟶ U)
  [IsDominant p] [IsDominant q] [IsPreimmersion p] [IsPreimmersion q]

/-- The entire wild subgroup at an actual closed point is unchanged
under the literal isomorphism of the two generic field charts. -/
theorem normalizationWildImageAt_map_generic_fieldComparison
    (r : ℕ) [Fact r.Prime] [CharP k r]
    (h : Spec.map (CommRingCat.ofHom (algebraMap F K)) ≫ p = q)
    (hsurj : Function.Surjective (algebraMap F K))
    (x : C) (hx : IsClosed ({x} : Set C))
    (hpoint : (ξ K Ω ≫ q) ≫ 𝟙 U = ξ F Ω ≫ p) :
    let i := pointedFundamentalGroupHom (𝟙 U) (ξ K Ω ≫ q) (ξ F Ω ≫ p) hpoint
    (normalizationWildImageAt k K Ω c j q x hx).map i.toMonoidHom =
      normalizationWildImageAt k F Ω c j p x hx := by
  intro i
  let A := C.presheaf.stalk x
  have : IsDiscreteValuationRing A :=
    SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c x hx
  let : Algebra A F := genericFieldSourceStalkAlgebra (p ≫ j) x
  have : IsFractionRing A F := genericFieldSourceStalk_isFractionRing (p ≫ j) x
  let : Algebra A K := genericFieldSourceStalkAlgebra (q ≫ j) x
  have : IsFractionRing A K := genericFieldSourceStalk_isFractionRing (q ≫ j) x
  let aF : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
  let aK : Algebra A Ω := ((algebraMap K Ω).comp (algebraMap A K)).toAlgebra
  have hcomp : (algebraMap F K).comp (algebraMap A F) = algebraMap A K :=
    genericFieldSourceStalk_algebraMap_comp (p ≫ j) (q ≫ j)
      ((Category.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ j) h)) x
  have hEq : aF = aK := by
    apply congrArg RingHom.toAlgebra
    calc
      (algebraMap F Ω).comp (algebraMap A F) =
          ((algebraMap K Ω).comp (algebraMap F K)).comp (algebraMap A F) :=
        congrArg (fun f : F →+* Ω => f.comp (algebraMap A F))
          (IsScalarTower.algebraMap_eq F K Ω)
      _ = _ := (RingHom.comp_assoc _ _ _).trans (congrArg ((algebraMap K Ω).comp) hcomp)
  have tF : @IsScalarTower A F Ω _ _ aF.toSMul := by
    let _ : Algebra A Ω := aF
    exact IsScalarTower.of_algebraMap_eq' rfl
  have tK : @IsScalarTower A K Ω _ _ aK.toSMul := by
    let _ : Algebra A Ω := aK
    exact IsScalarTower.of_algebraMap_eq' rfl
  let W (a : Algebra A Ω) (t : @IsScalarTower A K Ω _ _ a.toSMul) :
      Subgroup (π₁ᵉᵗ(ξ K Ω ≫ q)) := by
    let _ : Algebra A Ω := a
    let _ : IsScalarTower A K Ω := t
    exact ⨆ Q : MaximalSpectrum (normalizationCommAlgCat A Ω),
      let _ : Q.asIdeal.IsMaximal := Q.isMaximal
      (Inertia.actualNormalizationWildSubgroup A K Ω Q.asIdeal).map
        ((fieldSourceAbsoluteGaloisHom K Ω q).toMonoidHom.comp
          (Inertia.actualNormalizationInertiaInclusion A K Ω Q.asIdeal).hom')
  have eW (a b : Algebra A Ω) (hab : a = b) (t : @IsScalarTower A K Ω _ _ a.toSMul)
      (s : @IsScalarTower A K Ω _ _ b.toSMul) : W a t = W b s := by
    subst b
    rfl
  have tK' : @IsScalarTower A K Ω _ _ aF.toSMul := hEq.symm ▸ tK
  have hW : normalizationWildImageAt k K Ω c j q x hx = W aF tK' :=
    eW aK aF hEq.symm tK tK'
  rw [hW]
  let : Algebra A Ω := aF
  let : IsScalarTower A F Ω := tF
  let : IsScalarTower A K Ω := tK'
  let : Algebra k A := stalkAlgebra c x
  have : CharP (IsLocalRing.ResidueField A) r :=
    charP_of_injective_ringHom ((IsLocalRing.residue A).comp (algebraMap k A)).injective r
  change (⨆ Q : MaximalSpectrum (normalizationCommAlgCat A Ω),
      let _ : Q.asIdeal.IsMaximal := Q.isMaximal
      (Inertia.actualNormalizationWildSubgroup A K Ω Q.asIdeal).map
        ((fieldSourceAbsoluteGaloisHom K Ω q).toMonoidHom.comp
          (Inertia.actualNormalizationInertiaInclusion A K Ω Q.asIdeal).hom')).map
      i.toMonoidHom = _
  rw [Subgroup.map_iSup]
  apply iSup_congr
  intro Q
  let : Q.asIdeal.IsMaximal := Q.isMaximal
  exact Inertia.actualNormalizationWild_map_fieldSource_of_scalarComparison
    Q.asIdeal r hsurj p q hpoint

omit [IsIntegral U] in
private theorem pointedId_bijective [ConnectedSpace U]
    (x y : Spec (.of Ω) ⟶ U) (h : x ≫ 𝟙 U = y) :
    Function.Bijective (pointedFundamentalGroupHom (𝟙 U) x y h) := by
  have he : x = y := (Category.comp_id x).symm.trans h
  cases he
  rw [pointedFundamentalGroupHom_id]
  exact Function.bijective_id

/-- At the original common point, the generic field-source identification
carries the closed boundary wild subgroup to the closed boundary wild subgroup. -/
theorem boundaryWildKernel_map_generic_fieldComparison
    (r : ℕ) [Fact r.Prime] [CharP k r]
    (h : Spec.map (CommRingCat.ofHom (algebraMap F K)) ≫ p = q)
    (hsurj : Function.Surjective (algebraMap F K))
    (hpoint : (ξ K Ω ≫ q) ≫ 𝟙 U = ξ F Ω ≫ p) :
    let i := pointedFundamentalGroupHom (𝟙 U) (ξ K Ω ≫ q) (ξ F Ω ≫ p) hpoint
    (boundaryWildKernel k K Ω c j q).map i.toMonoidHom = boundaryWildKernel k F Ω c j p := by
  intro i
  let Sq := boundaryWildGenerators k K Ω c j q
  let Sp := boundaryWildGenerators k F Ω c j p
  have hS : i '' Sq = Sp := by
    ext z
    constructor
    · rintro ⟨w, ⟨x, hx, hb, hw⟩, rfl⟩
      have hW := normalizationWildImageAt_map_generic_fieldComparison
        k F K Ω c j p q r h hsurj x hx hpoint
      exact ⟨x, hx, hb, hW ▸ ⟨w, hw, rfl⟩⟩
    · rintro ⟨x, hx, hb, hz⟩
      have hW := normalizationWildImageAt_map_generic_fieldComparison
        k F K Ω c j p q r h hsurj x hx hpoint
      obtain ⟨w, hw, rfl⟩ := hW.symm ▸ hz
      exact ⟨w, ⟨x, hx, hb, hw⟩, rfl⟩
  have hi := pointedId_bijective (Ω := Ω) (ξ K Ω ≫ q) (ξ F Ω ≫ p) hpoint
  have hN := Subgroup.map_normalClosure Sq i.toMonoidHom hi.surjective
  change ((Subgroup.normalClosure Sq).topologicalClosure).map i.toMonoidHom =
    (Subgroup.normalClosure Sp).topologicalClosure
  apply SetLike.coe_injective
  change i '' closure (Subgroup.normalClosure Sq : Set (π₁ᵉᵗ(ξ K Ω ≫ q))) =
    closure (Subgroup.normalClosure Sp : Set (π₁ᵉᵗ(ξ F Ω ≫ p)))
  have hc := i.continuous.isClosedMap.closure_image_eq_of_continuous i.continuous
    (Subgroup.normalClosure Sq : Set (π₁ᵉᵗ(ξ K Ω ≫ q)))
  have hmap : i '' (Subgroup.normalClosure Sq : Set (π₁ᵉᵗ(ξ K Ω ≫ q))) =
      (Subgroup.normalClosure Sp : Set (π₁ᵉᵗ(ξ F Ω ≫ p))) :=
    congrArg (fun S : Subgroup (π₁ᵉᵗ(ξ F Ω ≫ p)) =>
      (S : Set (π₁ᵉᵗ(ξ F Ω ≫ p))))
      (hN.trans (congrArg Subgroup.normalClosure hS))
  exact hc.symm.trans (congrArg closure hmap)

end EtaleFundamentalGroups.Tame
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open CategoryTheory.PreGaloisCategory
open ProCGroups

namespace EtaleFundamentalGroups.Tame

universe u

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

private theorem tameProjection_ker_map_pointedId
    {k Ω : Type u} [Field k] [Field Ω] [IsSepClosed Ω]
    {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ C) [IsOpenImmersion j]
    (x y : Spec (.of Ω) ⟶ U) (h : x ≫ 𝟙 U = y) :
    (tameProjection c j x).ker.map
        (pointedFundamentalGroupHom (𝟙 U) x y h).toMonoidHom =
      (tameProjection c j y).ker := by
  have he : x = y := (Category.comp_id x).symm.trans h
  cases he
  rw [pointedFundamentalGroupHom_id]
  exact Subgroup.map_id _

/-- The original tame projection has the actual boundary wild kernel also
on a generic chart with a supplied function field isomorphic to the canonical one. -/
theorem tameProjection_ker_of_supplied_generic_field
    {k F Ω : Type u} [Field k] [Field F] [Field Ω] [IsSepClosed Ω]
    {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ C) [IsOpenImmersion j]
    [Algebra F U.functionField] [Algebra F Ω] [Algebra U.functionField Ω]
    [IsScalarTower F U.functionField Ω] [IsSepClosure F Ω] [IsSepClosure U.functionField Ω]
    (r : ℕ) [Fact r.Prime] [CharP k r]
    (p : Spec (.of F) ⟶ U) [IsDominant p] [IsPreimmersion p]
    (h : Spec.map (CommRingCat.ofHom (algebraMap F U.functionField)) ≫ p =
      U.fromSpecStalk (genericPoint U))
    (hF : Function.Surjective (algebraMap F U.functionField)) :
    (tameProjection c j (ξ F Ω ≫ p)).ker = boundaryWildKernel k F Ω c j p := by
  let q := U.fromSpecStalk (genericPoint U)
  let η := U.genericExtensionMorphism Ω
  let η₀ := ξ F Ω ≫ p
  have hp : η ≫ 𝟙 U = η₀ := by
    change (ξ U.functionField Ω ≫ q) ≫ 𝟙 U = _
    have H : ξ U.functionField Ω ≫ q = ξ F Ω ≫ p := by
      have hq : Spec.map (CommRingCat.ofHom (algebraMap F U.functionField)) ≫ p = q := h
      rw [← hq, ← Category.assoc, ← Spec.map_comp]
      exact congrArg (fun f : F →+* Ω => Spec.map (CommRingCat.ofHom f) ≫ p)
        (IsScalarTower.algebraMap_eq F U.functionField Ω).symm
    exact (Category.comp_id _).trans H
  let i := pointedFundamentalGroupHom (𝟙 U) η η₀ hp
  have hm := tameProjection_ker_map_pointedId c j η η₀ hp
  have hb := tameProjection_ker_of_sepClosure c j r Ω
  have hg := boundaryWildKernel_map_generic_fieldComparison
    k F U.functionField Ω c j p q r h hF hp
  exact hm.symm.trans ((congrArg (Subgroup.map i.toMonoidHom) hb).trans hg)

end EtaleFundamentalGroups.Tame
