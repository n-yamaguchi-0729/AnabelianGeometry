module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.ConstantOpenPrimaryWeight
public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryArithmeticWeight
public import Nyll.AlgebraicCurves.Geometry.Schemes.Points.FiniteIntermediateFieldSection
public import Nyll.AnabelianGeometry.FiniteField.ConstantCoverModel
public import Nyll.GaloisCohomology.Kummer.Concrete.FixedSubgroupTopology
public import Nyll.SchemeTheory.FunctionFields.GenericPointNaturality

/-! # Intrinsic primary weight over a finitely generated field without a chosen section -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve NeronModelInfra
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

private theorem genericExtensionMorphism_comp_inverseIso
    {X Y : Scheme} [IsIntegral X] [IsIntegral Y] (I : X ≅ Y)
    (Ω : Type) [Field Ω] [Algebra Y.functionField Ω] :
    let e := I.inv.functionFieldRingEquivOfIsOpenImmersion
    let _ : Algebra X.functionField Ω := ((algebraMap Y.functionField Ω).comp e.toRingHom).toAlgebra
    X.genericExtensionMorphism Ω = Y.genericExtensionMorphism Ω ≫ I.inv := by
  intro e a
  have hd := I.inv.denseRange_of_isOpenImmersion
  have hg : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.fromSpecStalk (genericPoint X) =
      Y.fromSpecStalk (genericPoint Y) ≫ I.inv :=
    EtaleFundamentalGroups.Spec_functionFieldMap_fromSpecStalk I.inv hd
  change Spec.map (CommRingCat.ofHom ((algebraMap Y.functionField Ω).comp e.toRingHom)) ≫
      X.fromSpecStalk (genericPoint X) =
    (Spec.map (CommRingCat.ofHom (algebraMap Y.functionField Ω)) ≫
      Y.fromSpecStalk (genericPoint Y)) ≫ I.inv
  rw [show CommRingCat.ofHom ((algebraMap Y.functionField Ω).comp e.toRingHom) =
      CommRingCat.ofHom e.toRingHom ≫ CommRingCat.ofHom (algebraMap Y.functionField Ω) from rfl,
    Spec.map_comp, Category.assoc, hg, ← Category.assoc]

/-- Over a finitely generated field of characteristic zero, a finite constant
extension supplies a section. The open-subgroup invariance of the intrinsic
span and the actual compactification square descend the primary kernel formula. -/
theorem literalArithmetic_primary_kernel_eq_openCyclotomicSpan_without_section
    (k κ : Type) [Field k] [CharZero k] [Field.FG k] [Field κ] [CharZero κ]
    [Algebra k κ] [IsAlgClosed κ] [IsSepClosure k κ]
    {C U : Scheme} [IsIntegral C] [IsIntegral U] [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of k)) (j : U ⟶ C) [IsOpenImmersion j]
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    [IsIntegral (Limits.pullback (specMap k κ) (j ≫ c))]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    [Algebra (Limits.pullback (specMap k κ) (j ≫ c)).functionField Ω]
    [IsSepClosure (Limits.pullback (specMap k κ) (j ≫ c)).functionField Ω]
    (p : ℕ) [Fact p.Prime] :
    let y := (Limits.pullback (specMap k κ) (j ≫ c)).genericExtensionMorphism Ω
    (AbelianProPQuotient.map p
      (fundamentalGroupHom (coefficientModelMap (specMap k κ) c j) y)).toMonoidHom.ker =
      openCyclotomicSpan (fun s : Gal(κ/k) => primeToRootsCoefficientMap κ κ s.toRingHom)
        (fun s => geometricPrimaryGaloisAut k κ (j ≫ c) y p s) := by
  intro y
  let : IsSepClosed κ := IsSepClosure.sep_closed k
  let : IsGalois k κ := inferInstance
  obtain ⟨E, hfinite, P, hP, _⟩ := Scheme.exists_finiteIntermediateField_section k κ c
  let : Module.Finite k E := hfinite
  let : Field.FG E := FieldTheory.fg_of_finiteDimensional k E (inferInstance : Field.FG k)
  let : IsSepClosure E κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  let a := specMap k E
  let b := specMap k κ
  let ψ := specMap E κ
  let f := j ≫ c
  let CE : Scheme := Limits.pullback a c
  let UE : Scheme := Limits.pullback a f
  let cE : CE ⟶ Spec (.of E) := Limits.pullback.fst a c
  let jE : UE ⟶ CE := coefficientModelMap a c j
  let fE := jE ≫ cE
  let Y : Scheme := Limits.pullback b f
  let YE : Scheme := Limits.pullback ψ fE
  let J := coefficientModelMap b c j
  let JE := coefficientModelMap ψ cE jE
  let I : YE ≅ Y := constantCoefficientOpenTowerIso k κ E c j
  let K : Limits.pullback ψ cE ≅ Limits.pullback b c := constantFieldTowerIso k κ E C c
  let : IsFiniteEtale a := constantField_specMap_isFiniteEtale k E
  let : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
  let : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated c
  let : CompactSpace UE := inferInstance
  let : QuasiSeparatedSpace UE := quasiSeparatedSpace_of_quasiSeparated (Limits.pullback.snd a f)
  let : IsIso I.inv := I.isIso_inv
  let : IsIntegral YE := IsIntegral.of_isIso I.inv
  let : IsIntegral (Limits.pullback c b : Scheme) := inferInstance
  let : IsIntegral (Limits.pullback b c : Scheme) := IsIntegral.of_isIso (pullbackSymmetry c b).hom
  let : GeometricallyIntegral cE :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @GeometricallyIntegral) (CategoryTheory.IsPullback.of_hasPullback a c).flip
      inferInstance
  let : IsOpenImmersion jE :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := (show MorphismProperty Scheme from @IsOpenImmersion))
      (coefficientBaseChange_isPullback a c j).flip inferInstance
  let ε : SchemeHomOver (𝟙 (Spec (.of E))) cE :=
    ⟨Limits.pullback.lift (𝟙 _) P ((Category.id_comp a).trans hP.symm),
      Limits.pullback.lift_fst _ _ _⟩
  let e := I.inv.functionFieldRingEquivOfIsOpenImmersion
  let : Algebra YE.functionField Ω := ((algebraMap Y.functionField Ω).comp e.toRingHom).toAlgebra
  have hseal : (algebraMap YE.functionField Ω).comp e.symm.toRingHom =
      (RingEquiv.refl Ω).toRingHom.comp (algebraMap Y.functionField Ω) := by
    apply RingHom.ext
    intro v
    change algebraMap Y.functionField Ω (e (e.symm v)) = algebraMap Y.functionField Ω v
    rw [e.apply_symm_apply]
  let : Algebra.IsSeparable YE.functionField Ω :=
    Algebra.IsSeparable.of_equiv_equiv e.symm (RingEquiv.refl Ω) hseal
  let : IsSepClosure YE.functionField Ω := ⟨inferInstance, inferInstance⟩
  let yE := YE.genericExtensionMorphism Ω
  have hyE : yE ≫ I.hom = y := by
    change YE.genericExtensionMorphism Ω ≫ I.hom = y
    rw [genericExtensionMorphism_comp_inverseIso I Ω, Category.assoc, I.inv_hom_id,
      Category.comp_id]
  have hlocal (x : Spec (.of Ω) ⟶ Y) (hx : yE ≫ I.hom = x) :
      (AbelianProPQuotient.map p (fundamentalGroupHom J x)).toMonoidHom.ker =
        openCyclotomicSpan (fun s : Gal(κ/k) => primeToRootsCoefficientMap κ κ s.toRingHom)
          (fun s => geometricPrimaryGaloisAut k κ f x p s) := by
    subst x
    let x := yE ≫ I.hom
    let zE := yE ≫ Limits.pullback.snd ψ fE
    let d := fieldExtensionComparisonConjugator k E κ (zE ≫ fE)
    let A := TwoPrimeSet.primaryCongr p
      (pointedFundamentalGroupEquivOfIso I yE x rfl)
    let D := geometricPrimaryGaloisAut k κ f x p d
    let B := A.trans D
    let W := (AbelianProPQuotient.map p (fundamentalGroupHom J x)).toMonoidHom.ker
    let WE := (AbelianProPQuotient.map p (fundamentalGroupHom JE yE)).toMonoidHom.ker
    have hmapA : WE.map A.toMonoidHom = W :=
      primaryCompactificationKernel_map_eq_of_isoSquare JE J I K
        (constantCoefficientOpenTowerIso_square k κ E c j) yE p
    have hD : W.map D.toMonoidHom = W := by
      ext v
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact (geometricPrimaryGaloisAut_mem_compactificationKernel k κ j c x p d g).mpr hg
      · intro hv
        refine ⟨D.symm v, ?_, D.apply_symm_apply v⟩
        apply (geometricPrimaryGaloisAut_mem_compactificationKernel k κ j c x p d (D.symm v)).mp
        change D (D.symm v) ∈ W
        rwa [D.apply_symm_apply]
    have hmapB : WE.map B.toMonoidHom = W := by
      calc
        WE.map B.toMonoidHom = (WE.map A.toMonoidHom).map D.toMonoidHom :=
          (Subgroup.map_map (K := WE) D.toMonoidHom A.toMonoidHom).symm
        _ = W.map D.toMonoidHom := congrArg (Subgroup.map D.toMonoidHom) hmapA
        _ = W := hD
    have hspan_e : WE =
        openCyclotomicSpan (fun s : Gal(κ/E) => primeToRootsCoefficientMap κ κ s.toRingHom)
          (fun s => geometricPrimaryGaloisAut E κ fE yE p s) :=
      literalArithmetic_primary_kernel_eq_openCyclotomicSpan E κ cE jE ε p
    let H : OpenSubgroup Gal(κ/k) := ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen⟩
    let R : Gal(κ/E) ≃ₜ* H := (KummerTheory.fixingSubgroupContinuousEquiv E).symm
    have hh (s : Gal(κ/E)) : (R s).val = s.restrictScalars k := by
      ext u
      exact KummerTheory.fixingSubgroupEquiv_symm_apply E s u
    have hB (s : Gal(κ/E)) v : B (geometricPrimaryGaloisAut E κ fE yE p s v) =
        geometricPrimaryGaloisAut k κ f x p (R s).val (B v) := by
      rw [hh]
      exact constantGeometricPrimaryEquiv_action_strict_of_eq k κ E f fE
        (constantCoefficientModelMap_over_base k κ E c j) yE p s v
    refine hmapB.symm.trans ((congrArg (Subgroup.map B.toMonoidHom) hspan_e).trans ?_)
    exact (openCyclotomicSpan_map_equiv
      (fun s : Gal(κ/E) => primeToRootsCoefficientMap κ κ s.toRingHom)
      _ _ B.toMulEquiv hB).trans (openCyclotomicSpan_reparametrize_openSubgroup H R
        (fun s : Gal(κ/k) => primeToRootsCoefficientMap κ κ s.toRingHom)
        (fun s => geometricPrimaryGaloisAut k κ f x p s))
  exact hlocal y hyE

/-- A Galois-equivariant primary isomorphism preserves the actual primary
compactification kernel over a finitely generated field of characteristic zero,
without choosing compactification sections. -/
theorem equivariantPrimary_compactificationKernel_without_sections
    (k κ : Type) [Field k] [CharZero k] [Field.FG k] [Field κ] [CharZero κ]
    [Algebra k κ] [IsAlgClosed κ] [IsSepClosure k κ]
    {C₁ C₂ U₁ U₂ : Scheme} [IsIntegral C₁] [IsIntegral C₂] [IsIntegral U₁] [IsIntegral U₂]
    [CompactSpace U₁] [QuasiSeparatedSpace U₁] [CompactSpace U₂] [QuasiSeparatedSpace U₂]
    (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
    [IsProper c₁] [IsProper c₂] [GeometricallyIntegral c₁] [GeometricallyIntegral c₂]
    [SmoothOfRelativeDimension 1 c₁] [SmoothOfRelativeDimension 1 c₂]
    (i₁ : U₁ ⟶ C₁) (i₂ : U₂ ⟶ C₂) [IsOpenImmersion i₁] [IsOpenImmersion i₂]
    [IsIntegral (Limits.pullback (specMap k κ) (i₁ ≫ c₁))]
    [IsIntegral (Limits.pullback (specMap k κ) (i₂ ≫ c₂))]
    {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    [Algebra (Limits.pullback (specMap k κ) (i₁ ≫ c₁)).functionField Ω₁]
    [Algebra (Limits.pullback (specMap k κ) (i₂ ≫ c₂)).functionField Ω₂]
    [IsSepClosure (Limits.pullback (specMap k κ) (i₁ ≫ c₁)).functionField Ω₁]
    [IsSepClosure (Limits.pullback (specMap k κ) (i₂ ≫ c₂)).functionField Ω₂]
    (p : ℕ) [Fact p.Prime] :
    let y₁ := (Limits.pullback (specMap k κ) (i₁ ≫ c₁)).genericExtensionMorphism Ω₁
    let y₂ := (Limits.pullback (specMap k κ) (i₂ ≫ c₂)).genericExtensionMorphism Ω₂
    ∀ (E : AbelianProPQuotient p (π₁ᵉᵗ(y₁)) ≃ₜ* AbelianProPQuotient p (π₁ᵉᵗ(y₂)))
      (_hE : ∀ s z,
        E (residualQuotientContinuousMulEquiv (FiniteGroupClass.pGroup_hereditary p)
          (geometricAbelianGaloisContinuousAut k κ U₁ (i₁ ≫ c₁) y₁ s) z) =
        residualQuotientContinuousMulEquiv (FiniteGroupClass.pGroup_hereditary p)
          (geometricAbelianGaloisContinuousAut k κ U₂ (i₂ ≫ c₂) y₂ s) (E z)),
      ((AbelianProPQuotient.map p
        (fundamentalGroupHom (coefficientModelMap (specMap k κ) c₁ i₁) y₁)).toMonoidHom.ker).map
          E.toMonoidHom =
        (AbelianProPQuotient.map p
          (fundamentalGroupHom (coefficientModelMap (specMap k κ) c₂ i₂) y₂)).toMonoidHom.ker := by
  intro y₁ y₂ E hE
  rw [literalArithmetic_primary_kernel_eq_openCyclotomicSpan_without_section k κ c₁ i₁ p,
    literalArithmetic_primary_kernel_eq_openCyclotomicSpan_without_section k κ c₂ i₂ p]
  exact openCyclotomicSpan_map_equiv
    (fun s : κ ≃ₐ[k] κ => primeToRootsCoefficientMap κ κ s.toRingHom) _ _ E.toMulEquiv hE

end AnabelianGeometry.WeightFiltration
