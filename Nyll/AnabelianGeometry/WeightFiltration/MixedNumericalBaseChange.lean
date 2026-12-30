module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MixedNumericalSections
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.CorrectedConstantCoverMixed
public import Nyll.EtaleFundamentalGroups.Tame.TameMixedCharZero
public import Nyll.AnabelianGeometry.WeightFiltration.ArithmeticNumericalBaseChange
public import Nyll.GaloisCohomology.FieldTheory.FinitelyGeneratedExtensions
public import Nyll.GaloisCohomology.Kummer.Concrete.FixedSubgroupTopology

/-!
# Mixed numerical reconstruction without compactification sections

The finite-section existence and literal boundary/genus base-change proofs
are reused unchanged from `ArithmeticNumericalBaseChange.lean`. The new mixed
constant-cover comparison replaces the full arithmetic-group isomorphism.
The input is therefore the actual marked full-Sigma mixed map at the original
basepoints over a characteristic-zero finitely generated field; sections and
any boundary-preservation or group-lifting assumptions are absent.

The conclusion recovers genus and the truncated boundary count. Distinguishing
zero from one puncture still needs the cyclic-cover rank argument separately.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicCurve
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open NeronModelInfra EtaleFundamentalGroups
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.ArithmeticIsomorphisms EtaleFundamentalGroups.Tame

namespace AnabelianGeometry.WeightFiltration

/-- The original marked mixed map determines genus and truncated boundary
cardinality without rational sections, at arbitrary original base points. -/
theorem markedMixed_geometricGenus_and_boundaryCard
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsSepClosure k κ]
    {C₁ C₂ U₁ U₂ : Scheme}
    (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
    [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
    (i₁ : U₁ ⟶ C₁) (i₂ : U₂ ⟶ C₂) [IsOpenImmersion i₁] [IsOpenImmersion i₂]
    {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    (xi₁ : Spec (.of Ω₁) ⟶ U₁) (xi₂ : Spec (.of Ω₂) ⟶ U₂)
    (sigma : Set ℕ) :
    let p₁ := arithmeticFundamentalGroupHom k κ (i₁ ≫ c₁) xi₁
    let p₂ := arithmeticFundamentalGroupHom k κ (i₂ ≫ c₂) xi₂
    ∀ (e : ArithmeticQuotient sigma p₁.toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma p₂.toMonoidHom.ker)
      (_he : ∀ γ, arithmeticProjection sigma p₂ (e γ) = arithmeticProjection sigma p₁ γ),
    let j₁ := coefficientModelMap (specMap k κ) c₁ i₁ ≫
      (pullbackSymmetry (specMap k κ) c₁).hom
    let j₂ := coefficientModelMap (specMap k κ) c₂ i₂ ≫
      (pullbackSymmetry (specMap k κ) c₂).hom
    let B₁ := {x : closedPoints (pullback c₁ (specMap k κ) : Scheme) | x.val ∉ Set.range j₁}
    let B₂ := {x : closedPoints (pullback c₂ (specMap k κ) : Scheme) | x.val ∉ Set.range j₂}
    geometricGenus k c₁ = geometricGenus k c₂ ∧
      (Nat.card B₁ - 1 = Nat.card B₂ - 1) ∧
      ((0 < Nat.card B₁ ∧ 0 < Nat.card B₂) ∨
        2 ≤ Nat.card B₁ ∨ 2 ≤ Nat.card B₂ → Nat.card B₁ = Nat.card B₂) := by
  intro p₁ p₂ e he j₁ j₂ B₁ B₂
  classical
  have : IsLocallyNoetherian C₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
  have : IsLocallyNoetherian C₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
  have : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion i₁
  have : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion i₂
  have : CompactSpace C₁ := QuasiCompact.compactSpace_of_compactSpace c₁
  have : CompactSpace C₂ := QuasiCompact.compactSpace_of_compactSpace c₂
  have : CompactSpace U₁ := QuasiCompact.compactSpace_of_compactSpace i₁
  have : CompactSpace U₂ := QuasiCompact.compactSpace_of_compactSpace i₂
  have : QuasiSeparatedSpace U₁ := inferInstance
  have : QuasiSeparatedSpace U₂ := inferInstance
  let : Nonempty U₁ := ⟨xi₁ (Classical.choice (inferInstance : Nonempty (Spec (.of Ω₁))))⟩
  let : Nonempty U₂ := ⟨xi₂ (Classical.choice (inferInstance : Nonempty (Spec (.of Ω₂))))⟩
  let : Nonempty C₁ := ⟨i₁ (Nonempty.some inferInstance)⟩
  let : Nonempty C₂ := ⟨i₂ (Nonempty.some inferInstance)⟩
  let : Surjective (i₁ ≫ c₁) := ⟨fun y => ⟨Nonempty.some inferInstance, Subsingleton.elim _ y⟩⟩
  let : Surjective (i₂ ≫ c₂) := ⟨fun y => ⟨Nonempty.some inferInstance, Subsingleton.elim _ y⟩⟩
  let : GeometricallyIntegral (i₁ ≫ c₁) :=
    GeometricallyIntegral.comp_of_isOpenImmersion i₁ c₁
  let : GeometricallyIntegral (i₂ ≫ c₂) :=
    GeometricallyIntegral.comp_of_isOpenImmersion i₂ c₂
  have : GeometricallyConnected (i₁ ≫ c₁) :=
    GeometricallyIrreducible.geometricallyConnected (i₁ ≫ c₁)
  have : GeometricallyConnected (i₂ ≫ c₂) :=
    GeometricallyIrreducible.geometricallyConnected (i₂ ≫ c₂)
  let : ConnectedSpace U₁ := GeometricallyConnected.connectedSpace_of_subsingleton (i₁ ≫ c₁)
  let : ConnectedSpace U₂ := GeometricallyConnected.connectedSpace_of_subsingleton (i₂ ≫ c₂)
  let : IsGalois k κ := inferInstance
  obtain ⟨E, hfinite, hGalois, ⟨ε₁⟩, ⟨ε₂⟩⟩ :=
    exists_common_finiteGalois_sections k κ c₁ c₂
  let : Module.Finite k E := hfinite
  let : IsGalois k E := hGalois
  let : Field.FG E := FieldTheory.fg_of_finiteDimensional k E (inferInstance : Field.FG k)
  let : IsSepClosure E κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  let : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
    constantField_specMap_isFiniteEtale k E
  let φ := specMap k E
  let UE₁ := pullback φ (i₁ ≫ c₁)
  let UE₂ := pullback φ (i₂ ≫ c₂)
  let cE₁ := baseChange k c₁ E
  let cE₂ := baseChange k c₂ E
  let iE₁ := geometricOpenMap φ c₁ i₁
  let iE₂ := geometricOpenMap φ c₂ i₂
  have hiE₁ : iE₁ ≫ cE₁ = pullback.fst φ (i₁ ≫ c₁) :=
    geometricOpenMap_snd φ c₁ i₁
  have hiE₂ : iE₂ ≫ cE₂ = pullback.fst φ (i₂ ≫ c₂) :=
    geometricOpenMap_snd φ c₂ i₂
  let : CompactSpace UE₁ := inferInstance
  let : CompactSpace UE₂ := inferInstance
  let : QuasiSeparatedSpace UE₁ :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd φ (i₁ ≫ c₁))
  let : QuasiSeparatedSpace UE₂ :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd φ (i₂ ≫ c₂))
  let : IsOpenImmersion (coefficientModelMap φ c₁ i₁) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := (show MorphismProperty Scheme from IsOpenImmersion))
      (coefficientBaseChange_isPullback φ c₁ i₁).flip (inferInstance : IsOpenImmersion i₁)
  let : IsOpenImmersion (coefficientModelMap φ c₂ i₂) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := (show MorphismProperty Scheme from IsOpenImmersion))
      (coefficientBaseChange_isPullback φ c₂ i₂).flip (inferInstance : IsOpenImmersion i₂)
  let : IsOpenImmersion iE₁ := by dsimp only [iE₁, geometricOpenMap]; infer_instance
  let : IsOpenImmersion iE₂ := by dsimp only [iE₂, geometricOpenMap]; infer_instance
  let xE₁ := arithmeticConstantFieldLift k E κ (i₁ ≫ c₁) xi₁
  let xE₂ := arithmeticConstantFieldLift k E κ (i₂ ≫ c₂) xi₂
  let G : OpenSubgroup Gal(κ/k) := ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen⟩
  let a : G ≃ₜ* Gal(κ/E) := KummerTheory.fixingSubgroupContinuousEquiv E
  obtain ⟨eE, heE⟩ := exists_constantCover_markedMixedEquiv
    k κ E (i₁ ≫ c₁) (i₂ ≫ c₂) xi₁ xi₂ G rfl a (fun _ _ => rfl) sigma e he
  let : T1Space Gal(κ/E) :=
    @T2Space.t1Space Gal(κ/E) (krullTopology E κ)
      (krullTopology_t2 (K := E) (L := κ))
  have htransport :
      let q₁ := arithmeticFundamentalGroupHom E κ (iE₁ ≫ cE₁) xE₁
      let q₂ := arithmeticFundamentalGroupHom E κ (iE₂ ≫ cE₂) xE₂
      let : CompactSpace q₁.toMonoidHom.ker := ProCGroups.ContinuousMonoidHom.compactSpace_ker q₁
      let : CompactSpace q₂.toMonoidHom.ker := ProCGroups.ContinuousMonoidHom.compactSpace_ker q₂
      ∃ b : ArithmeticQuotient sigma q₁.toMonoidHom.ker ≃ₜ*
          ArithmeticQuotient sigma q₂.toMonoidHom.ker,
        ∀ γ, arithmeticProjection sigma q₂ (b γ) = arithmeticProjection sigma q₁ γ := by
    rw [hiE₁, hiE₂]
    exact ⟨eE, heE⟩
  obtain ⟨b, hb⟩ := htransport
  have hnum := markedMixed_geometricGenus_and_boundaryCard_of_sections
    E κ cE₁ cE₂ iE₁ iE₂ ε₁ ε₂ xE₁ xE₂ sigma b hb
  have hb₁ : Nat.card {x : closedPoints (pullback cE₁ (specMap E κ) : Scheme) |
      x.val ∉ Set.range (coefficientModelMap (specMap E κ) cE₁ iE₁ ≫
        (pullbackSymmetry (specMap E κ) cE₁).hom)} = Nat.card B₁ :=
    boundaryCard_constantBaseChange k κ E c₁ i₁
  have hb₂ : Nat.card {x : closedPoints (pullback cE₂ (specMap E κ) : Scheme) |
      x.val ∉ Set.range (coefficientModelMap (specMap E κ) cE₂ iE₂ ≫
        (pullbackSymmetry (specMap E κ) cE₂).hom)} = Nat.card B₂ :=
    boundaryCard_constantBaseChange k κ E c₂ i₂
  dsimp only [cE₁, cE₂, iE₁, iE₂, φ, geometricOpenMap] at hnum hb₁ hb₂
  simpa only [geometricGenus_baseChange_of_finite_of_section k c₁ E ε₁,
    geometricGenus_baseChange_of_finite_of_section k c₂ E ε₂, hb₁, hb₂] using hnum

/-- The original tame marked mixed map determines genus and truncated
boundary cardinality over a finitely generated characteristic-zero field,
without rational sections or an assumed lift to full arithmetic groups. -/
theorem tameMarkedMixed_geometricGenus_and_boundaryCard
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsSepClosure k κ]
    {C₁ C₂ U₁ U₂ : Scheme}
    [IsIntegral C₁] [IsIntegral C₂] [IsIntegral U₁] [IsIntegral U₂]
    (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
    [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
    (i₁ : U₁ ⟶ C₁) (i₂ : U₂ ⟶ C₂) [IsOpenImmersion i₁] [IsOpenImmersion i₂]
    {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    (xi₁ : Spec (.of Ω₁) ⟶ U₁) (xi₂ : Spec (.of Ω₂) ⟶ U₂)
    (sigma : Set ℕ) :
    let p₁ := tameArithmeticProjectionOfCharZero k κ c₁ i₁ xi₁
    let p₂ := tameArithmeticProjectionOfCharZero k κ c₂ i₂ xi₂
    ∀ (e : ArithmeticQuotient sigma p₁.toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma p₂.toMonoidHom.ker)
      (_he : ∀ γ, arithmeticProjection sigma p₂ (e γ) = arithmeticProjection sigma p₁ γ),
    let j₁ := coefficientModelMap (specMap k κ) c₁ i₁ ≫
      (pullbackSymmetry (specMap k κ) c₁).hom
    let j₂ := coefficientModelMap (specMap k κ) c₂ i₂ ≫
      (pullbackSymmetry (specMap k κ) c₂).hom
    let B₁ := {x : closedPoints (pullback c₁ (specMap k κ) : Scheme) | x.val ∉ Set.range j₁}
    let B₂ := {x : closedPoints (pullback c₂ (specMap k κ) : Scheme) | x.val ∉ Set.range j₂}
    geometricGenus k c₁ = geometricGenus k c₂ ∧
      (Nat.card B₁ - 1 = Nat.card B₂ - 1) ∧
      ((0 < Nat.card B₁ ∧ 0 < Nat.card B₂) ∨
        2 ≤ Nat.card B₁ ∨ 2 ≤ Nat.card B₂ → Nat.card B₁ = Nat.card B₂) := by
  intro p₁ p₂ e he
  let E := etaleMixedEquivOfTameCharZero k κ c₁ c₂ i₁ i₂ xi₁ xi₂ sigma e
  have hE := etaleMixedEquivOfTameCharZero_over_base
    k κ c₁ c₂ i₁ i₂ xi₁ xi₂ sigma e he
  exact markedMixed_geometricGenus_and_boundaryCard
    k κ c₁ c₂ i₁ i₂ xi₁ xi₂ sigma E hE

end AnabelianGeometry.WeightFiltration
