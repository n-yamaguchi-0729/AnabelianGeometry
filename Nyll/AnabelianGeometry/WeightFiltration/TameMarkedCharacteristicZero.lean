module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryArithmeticNumerics
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameMarkedGeometricPrimary
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TwoPrimeSetConstantRestriction
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusBaseChange
public import Nyll.AnabelianGeometry.WeightFiltration.ArithmeticNumericalBaseChange
import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeDoubledLineRepresentable

/-! # Characteristic-zero type invariants through a common finite constant extension -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve CategoryTheory CategoryTheory.Limits NeronModelInfra
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.FiniteField
open ProCGroups ProCGroups.Abelian ProCGroups.ProC
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

private theorem geometricBoundary_constantCard
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] (E : IntermediateField k κ)
    {C U : Scheme} (c : C ⟶ Spec (.of k)) (i : U ⟶ C) :
    Nat.card (GeometricBoundaryPoint E κ (baseChange k c E) (geometricOpenMap (specMap k E) c i)) =
      Nat.card (GeometricBoundaryPoint k κ c i) := by
  let a := specMap k E
  let b := specMap E κ
  let q := specMap k κ
  let C' := pullback c a
  let c' := pullback.snd c a
  let j := geometricOpenMap a c i
  have hb : b ≫ a = q := by
    change specMap E κ ≫ specMap k E = specMap k κ
    rw [specMap, specMap, ← Spec.map_comp]
    congr 1
  let F : SchemeHomOver b c' ≃ SchemeHomOver q c :=
    { toFun := fun x => ⟨x.val ≫ pullback.fst c a, by
        rw [Category.assoc, pullback.condition, ← Category.assoc, x.property, hb]⟩
      invFun := fun x => ⟨pullback.lift x.val b (x.property.trans hb.symm), pullback.lift_snd _ _ _⟩
      left_inv := fun x => Subtype.ext (by
        apply pullback.hom_ext
        · exact pullback.lift_fst _ _ _
        · exact (pullback.lift_snd _ _ _).trans x.property.symm)
      right_inv := fun x => Subtype.ext (pullback.lift_fst _ _ _) }
  apply Nat.card_congr (F.subtypeEquiv ?_)
  intro x
  change x.val (IsLocalRing.closedPoint κ) ∉ Set.range j ↔
    pullback.fst c a (x.val (IsLocalRing.closedPoint κ)) ∉ Set.range i
  have square : IsPullback j (pullback.snd a (i ≫ c)) (pullback.fst c a) i := by
    refine IsPullback.of_right (h₁₁ := geometricOpenMap a c i) ?_ (geometricOpenMap_fst a c i)
      (IsPullback.of_hasPullback c a).flip
    rw [geometricOpenMap_snd a c i]
    exact IsPullback.of_hasPullback a (i ≫ c)
  rw [Stacks.Hilbert.DoubledLine.range_fst_of_isPullback square]
  exact Iff.rfl

private theorem coefficientOpen_integral
    (k κ : Type) [Field k] [Field κ] [Algebra k κ]
    {C U : Scheme} [IsIntegral U] (c : C ⟶ Spec (.of k)) [GeometricallyIntegral c]
    (j : U ⟶ C) [IsOpenImmersion j] : IsIntegral (pullback (specMap k κ) (j ≫ c) : Scheme) := by
  let : Surjective (j ≫ c) := ⟨fun t => ⟨Nonempty.some inferInstance, Subsingleton.elim _ t⟩⟩
  let : GeometricallyIntegral (j ≫ c) := GeometricallyIntegral.comp_of_isOpenImmersion j c
  exact GeometricallyIntegral.geometrically_isIntegral (f := j ≫ c) (specMap k κ)
    (pullback.snd (specMap k κ) (j ≫ c)) (pullback.fst (specMap k κ) (j ≫ c))
    (CategoryTheory.IsPullback.of_hasPullback (specMap k κ) (j ≫ c)).flip

private theorem etaleMarked_geometricGenus_and_truncatedBoundary_of_sections
    (k κ : Type) [Field k] [CharZero k] [Field.FG k] [Field κ] [CharZero κ]
    [Algebra k κ] [IsAlgClosure k κ] [IsSepClosure k κ]
    {C₁ C₂ U₁ U₂ : Scheme} [IsIntegral C₁] [IsIntegral C₂] [IsIntegral U₁] [IsIntegral U₂]
    [CompactSpace U₁] [CompactSpace U₂] [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂]
    (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
    [IsProper c₁] [IsProper c₂] [GeometricallyIntegral c₁] [GeometricallyIntegral c₂]
    [SmoothOfRelativeDimension 1 c₁] [SmoothOfRelativeDimension 1 c₂]
    (i₁ : U₁ ⟶ C₁) (i₂ : U₂ ⟶ C₂) [IsOpenImmersion i₁] [IsOpenImmersion i₂]
    [GeometricallyConnected (i₁ ≫ c₁)] [GeometricallyConnected (i₂ ≫ c₂)]
    (ε₁ : SchemeHomOver (𝟙 (Spec (.of k))) c₁) (ε₂ : SchemeHomOver (𝟙 (Spec (.of k))) c₂)
    {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    (x₁ : Spec (.of Ω₁) ⟶ U₁) (x₂ : Spec (.of Ω₂) ⟶ U₂)
    (sigma sigma' : Set ℕ) (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma') :
    let π₁ := arithmeticFundamentalGroupHom k κ (i₁ ≫ c₁) x₁
    let π₂ := arithmeticFundamentalGroupHom k κ (i₂ ≫ c₂) x₂
    ∀ (e : TwoPrimeSet.ArithmeticQuotient sigma sigma' π₁.toMonoidHom.ker ≃ₜ*
        TwoPrimeSet.ArithmeticQuotient sigma sigma' π₂.toMonoidHom.ker)
      (_he : ∀ z, TwoPrimeSet.arithmeticProjection sigma sigma' π₂ (e z) =
        TwoPrimeSet.arithmeticProjection sigma sigma' π₁ z),
      geometricGenus k c₁ = geometricGenus k c₂ ∧
        Nat.card (GeometricBoundaryPoint k κ c₁ i₁) - 1 =
          Nat.card (GeometricBoundaryPoint k κ c₂ i₂) - 1 := by
  intro π₁ π₂ e he
  let b := specMap k κ
  let Y₁ : Scheme := pullback b (i₁ ≫ c₁)
  let Y₂ : Scheme := pullback b (i₂ ≫ c₂)
  let : IsIntegral Y₁ := coefficientOpen_integral k κ c₁ i₁
  let : IsIntegral Y₂ := coefficientOpen_integral k κ c₂ i₂
  let L₁ := SeparableClosure Y₁.functionField
  let L₂ := SeparableClosure Y₂.functionField
  let y₁ := Y₁.genericExtensionMorphism L₁
  let y₂ := Y₂.genericExtensionMorphism L₂
  let z₁ := y₁ ≫ pullback.snd b (i₁ ≫ c₁)
  let z₂ := y₂ ≫ pullback.snd b (i₂ ≫ c₂)
  obtain ⟨t₁, ht₁⟩ := exists_arithmetic_preserving_fiberIso k κ (i₁ ≫ c₁) x₁ z₁
  obtain ⟨t₂, ht₂⟩ := exists_arithmetic_preserving_fiberIso k κ (i₂ ≫ c₂) x₂ z₂
  let πt₁ := tameArithmeticProjection k κ c₁ i₁ z₁
  let πt₂ := tameArithmeticProjection k κ c₂ i₂ z₂
  let T₁ := (CategoryTheory.PreGaloisCategory.continuousConjAut t₁).trans
    (tameProjectionEquivOfCharZero c₁ i₁ z₁)
  let T₂ := (CategoryTheory.PreGaloisCategory.continuousConjAut t₂).trans
    (tameProjectionEquivOfCharZero c₂ i₂ z₂)
  have hT₁ (a : π₁ᵉᵗ(x₁)) : πt₁ (T₁ a) = π₁ a :=
    (tameArithmeticProjection_apply_projection k κ c₁ i₁ z₁ _).trans (ht₁ a)
  have hT₂ (a : π₁ᵉᵗ(x₂)) : πt₂ (T₂ a) = π₂ a :=
    (tameArithmeticProjection_apply_projection k κ c₂ i₂ z₂ _).trans (ht₂ a)
  let B₁ := TwoPrimeSet.arithmeticCongr sigma sigma' π₁ πt₁ T₁ hT₁
  let B₂ := TwoPrimeSet.arithmeticCongr sigma sigma' π₂ πt₂ T₂ hT₂
  let A := B₁.symm.trans (e.trans B₂)
  have hA (a : TwoPrimeSet.ArithmeticQuotient sigma sigma' πt₁.toMonoidHom.ker) :
      TwoPrimeSet.arithmeticProjection sigma sigma' πt₂ (A a) =
        TwoPrimeSet.arithmeticProjection sigma sigma' πt₁ a := by
    change TwoPrimeSet.arithmeticProjection sigma sigma' πt₂ (B₂ (e (B₁.symm a))) = _
    rw [TwoPrimeSet.arithmeticCongr_over_base, he,
      ← TwoPrimeSet.arithmeticCongr_over_base sigma sigma' π₁ πt₁ T₁ hT₁, B₁.apply_symm_apply]
  have hpk : IsUnit (p : k) := isUnit_iff_ne_zero.mpr
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  obtain ⟨F, hF⟩ := exists_geometricPrimaryEquiv_of_tameMarked
    k κ c₁ c₂ i₁ i₂ y₁ y₂ sigma sigma' p hp hpk A hA
  exact equivariantPrimary_geometricGenus_and_truncatedBoundary_of_sections
    (Ω₁ := L₁) (Ω₂ := L₂) k κ c₁ c₂ i₁ i₂ ε₁ ε₂ p F hF

/-- Over a finitely generated field of characteristic zero, the specified
original tame marked isomorphism determines the genus and truncated boundary
count. A common finite constant extension supplies the needed sections. -/
theorem tameMarked_geometricGenus_and_truncatedBoundary_of_charZero
    (k κ : Type) [Field k] [CharZero k] [Field.FG k] [Field κ] [CharZero κ]
    [Algebra k κ] [IsAlgClosure k κ] [IsSepClosure k κ]
    {C₁ C₂ U₁ U₂ : Scheme} [IsIntegral C₁] [IsIntegral C₂] [IsIntegral U₁] [IsIntegral U₂]
    [CompactSpace U₁] [CompactSpace U₂] [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂]
    (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
    [IsProper c₁] [IsProper c₂] [GeometricallyIntegral c₁] [GeometricallyIntegral c₂]
    [SmoothOfRelativeDimension 1 c₁] [SmoothOfRelativeDimension 1 c₂]
    (i₁ : U₁ ⟶ C₁) (i₂ : U₂ ⟶ C₂) [IsOpenImmersion i₁] [IsOpenImmersion i₂]
    {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    (x₁ : Spec (.of Ω₁) ⟶ U₁) (x₂ : Spec (.of Ω₂) ⟶ U₂)
    (sigma sigma' : Set ℕ) (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma') :
    let πt₁ := tameArithmeticProjection k κ c₁ i₁ x₁
    let πt₂ := tameArithmeticProjection k κ c₂ i₂ x₂
    ∀ (e : TwoPrimeSet.ArithmeticQuotient sigma sigma' πt₁.toMonoidHom.ker ≃ₜ*
        TwoPrimeSet.ArithmeticQuotient sigma sigma' πt₂.toMonoidHom.ker)
      (_he : ∀ z, TwoPrimeSet.arithmeticProjection sigma sigma' πt₂ (e z) =
        TwoPrimeSet.arithmeticProjection sigma sigma' πt₁ z),
      geometricGenus k c₁ = geometricGenus k c₂ ∧
        Nat.card (GeometricBoundaryPoint k κ c₁ i₁) - 1 =
          Nat.card (GeometricBoundaryPoint k κ c₂ i₂) - 1 := by
  intro πt₁ πt₂ e he
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  let : IsSepClosed κ := IsSepClosure.sep_closed k
  let : IsGalois k κ := inferInstance
  let π₁ := arithmeticFundamentalGroupHom k κ (i₁ ≫ c₁) x₁
  let π₂ := arithmeticFundamentalGroupHom k κ (i₂ ≫ c₂) x₂
  let T₁ := tameProjectionEquivOfCharZero c₁ i₁ x₁
  let T₂ := tameProjectionEquivOfCharZero c₂ i₂ x₂
  let h₁ := tameArithmeticProjection_apply_projection k κ c₁ i₁ x₁
  let h₂ := tameArithmeticProjection_apply_projection k κ c₂ i₂ x₂
  let B₁ := TwoPrimeSet.arithmeticCongr sigma sigma' π₁ πt₁ T₁ h₁
  let B₂ := TwoPrimeSet.arithmeticCongr sigma sigma' π₂ πt₂ T₂ h₂
  let A := B₁.trans (e.trans B₂.symm)
  have hA (a : TwoPrimeSet.ArithmeticQuotient sigma sigma' π₁.toMonoidHom.ker) :
      TwoPrimeSet.arithmeticProjection sigma sigma' π₂ (A a) =
        TwoPrimeSet.arithmeticProjection sigma sigma' π₁ a := by
    change TwoPrimeSet.arithmeticProjection sigma sigma' π₂ (B₂.symm (e (B₁ a))) = _
    rw [← TwoPrimeSet.arithmeticCongr_over_base sigma sigma' π₂ πt₂ T₂ h₂,
      B₂.apply_symm_apply, he]
    exact TwoPrimeSet.arithmeticCongr_over_base sigma sigma' π₁ πt₁ T₁ h₁ a
  let : Surjective (i₁ ≫ c₁) := ⟨fun z => ⟨Nonempty.some inferInstance, Subsingleton.elim _ z⟩⟩
  let : Surjective (i₂ ≫ c₂) := ⟨fun z => ⟨Nonempty.some inferInstance, Subsingleton.elim _ z⟩⟩
  let : GeometricallyIntegral (i₁ ≫ c₁) := GeometricallyIntegral.comp_of_isOpenImmersion i₁ c₁
  let : GeometricallyIntegral (i₂ ≫ c₂) := GeometricallyIntegral.comp_of_isOpenImmersion i₂ c₂
  let : GeometricallyConnected (i₁ ≫ c₁) :=
    GeometricallyIrreducible.geometricallyConnected (i₁ ≫ c₁)
  let : GeometricallyConnected (i₂ ≫ c₂) :=
    GeometricallyIrreducible.geometricallyConnected (i₂ ≫ c₂)
  obtain ⟨E, hfinite, hGalois, ⟨ε₁⟩, ⟨ε₂⟩⟩ :=
    exists_common_finiteGalois_sections k κ c₁ c₂
  let : Module.Finite k E := hfinite
  let : IsGalois k E := hGalois
  let : Field.FG E := FieldTheory.fg_of_finiteDimensional k E (inferInstance : Field.FG k)
  let : IsSepClosure E κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  let : IsAlgClosure E κ :=
    ⟨IsAlgClosure.isAlgClosed k, Algebra.IsAlgebraic.tower_top (K := k) E⟩
  let : IsFiniteEtale (specMap k E) := constantField_specMap_isFiniteEtale k E
  let b := specMap k E
  let CE₁ : Scheme := pullback c₁ b
  let CE₂ : Scheme := pullback c₂ b
  let UE₁ : Scheme := pullback b (i₁ ≫ c₁)
  let UE₂ : Scheme := pullback b (i₂ ≫ c₂)
  let cE₁ := baseChange k c₁ E
  let cE₂ := baseChange k c₂ E
  let iE₁ := geometricOpenMap b c₁ i₁
  let iE₂ := geometricOpenMap b c₂ i₂
  have hiE₁ : iE₁ ≫ cE₁ = pullback.fst b (i₁ ≫ c₁) := geometricOpenMap_snd b c₁ i₁
  have hiE₂ : iE₂ ≫ cE₂ = pullback.fst b (i₂ ≫ c₂) := geometricOpenMap_snd b c₂ i₂
  let : IsIntegral CE₁ := inferInstance
  let : IsIntegral CE₂ := inferInstance
  let : IsIntegral UE₁ := coefficientOpen_integral k E c₁ i₁
  let : IsIntegral UE₂ := coefficientOpen_integral k E c₂ i₂
  let : CompactSpace UE₁ := inferInstance
  let : CompactSpace UE₂ := inferInstance
  let : QuasiSeparatedSpace UE₁ := quasiSeparatedSpace_of_quasiSeparated (pullback.snd b (i₁ ≫ c₁))
  let : QuasiSeparatedSpace UE₂ := quasiSeparatedSpace_of_quasiSeparated (pullback.snd b (i₂ ≫ c₂))
  let : IsOpenImmersion (coefficientModelMap b c₁ i₁) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := (show MorphismProperty Scheme from @IsOpenImmersion))
      (coefficientBaseChange_isPullback b c₁ i₁).flip inferInstance
  let : IsOpenImmersion (coefficientModelMap b c₂ i₂) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := (show MorphismProperty Scheme from @IsOpenImmersion))
      (coefficientBaseChange_isPullback b c₂ i₂).flip inferInstance
  let : IsOpenImmersion iE₁ :=
    IsOpenImmersion.comp (coefficientModelMap b c₁ i₁) (pullbackSymmetry b c₁).hom
  let : IsOpenImmersion iE₂ :=
    IsOpenImmersion.comp (coefficientModelMap b c₂ i₂) (pullbackSymmetry b c₂).hom
  let : GeometricallyConnected (iE₁ ≫ cE₁) := hiE₁.symm ▸
    GeometricallyIrreducible.geometricallyConnected (pullback.fst b (i₁ ≫ c₁))
  let : GeometricallyConnected (iE₂ ≫ cE₂) := hiE₂.symm ▸
    GeometricallyIrreducible.geometricallyConnected (pullback.fst b (i₂ ≫ c₂))
  let xE₁ := arithmeticConstantFieldLift k E κ (i₁ ≫ c₁) x₁
  let xE₂ := arithmeticConstantFieldLift k E κ (i₂ ≫ c₂) x₂
  let G : OpenSubgroup Gal(κ/k) := ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen⟩
  let a : G ≃ₜ* Gal(κ/E) := KummerTheory.fixingSubgroupContinuousEquiv E
  obtain ⟨D, hD⟩ := exists_constantCover_markedTwoPrimeSetEquiv
    k κ E (i₁ ≫ c₁) (i₂ ≫ c₂) x₁ x₂ G rfl a (fun _ _ => rfl) sigma sigma' A hA
  let : T1Space Gal(κ/E) :=
    @T2Space.t1Space Gal(κ/E) (krullTopology E κ)
      (krullTopology_t2 (K := E) (L := κ))
  have htransport :
      let πE₁ := arithmeticFundamentalGroupHom E κ (iE₁ ≫ cE₁) xE₁
      let πE₂ := arithmeticFundamentalGroupHom E κ (iE₂ ≫ cE₂) xE₂
      let : CompactSpace πE₁.toMonoidHom.ker := ContinuousMonoidHom.compactSpace_ker πE₁
      let : CompactSpace πE₂.toMonoidHom.ker := ContinuousMonoidHom.compactSpace_ker πE₂
      ∃ eE : TwoPrimeSet.ArithmeticQuotient sigma sigma' πE₁.toMonoidHom.ker ≃ₜ*
          TwoPrimeSet.ArithmeticQuotient sigma sigma' πE₂.toMonoidHom.ker,
        ∀ z, TwoPrimeSet.arithmeticProjection sigma sigma' πE₂ (eE z) =
          TwoPrimeSet.arithmeticProjection sigma sigma' πE₁ z := by
    rw [hiE₁, hiE₂]
    exact ⟨D, hD⟩
  obtain ⟨eE, heE⟩ := htransport
  have hn := etaleMarked_geometricGenus_and_truncatedBoundary_of_sections
    E κ cE₁ cE₂ iE₁ iE₂ ε₁ ε₂ xE₁ xE₂ sigma sigma' p hp eE heE
  simpa only [cE₁, cE₂, iE₁, iE₂, b,
    geometricGenus_baseChange_of_finite_of_section k c₁ E ε₁,
    geometricGenus_baseChange_of_finite_of_section k c₂ E ε₂,
    geometricBoundary_constantCard k κ E c₁ i₁, geometricBoundary_constantCard k κ E c₂ i₂] using hn

end AnabelianGeometry.WeightFiltration
