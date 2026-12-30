/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.CanonicalConstantCoverQuotients
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPointAction

/-!
# Original decomposition images on an actual finite constant cover

The first-cover decomposition group at the transported actual normalization
point is the inverse image of the original decomposition group. The proof
lifts the same generic automorphism using its actual arithmetic label and
compares fixedness through the common-source normalization isomorphism.
Thus equality of original decomposition groups survives finite constant
restriction, without replacing either group by an abstract model.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField.ArithmeticSection

variable (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {X U : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : X ⟶ Spec (.of k)) [GeometricallyConnected c]
  (j : U ⟶ X) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  (G : OpenSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (a : G ≃ₜ* Gal(κ/E))
  (ha : ∀ (σ : G) (x : κ), a σ x = (σ : Gal(κ/k)) x)

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
local notation "W" => CategoryTheory.Functor.obj (pullback (j ≫ c)) (originalConstantFieldCover k E)
local notation "fE" => Limits.pullback.fst
  (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j ≫ c)
local notation "jE" => constantBaseChangeOpen k E c j

private local instance constantPullbackIntegral :
    IsIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j ≫ c)) := by
  have : ConnectedSpace (W).left :=
    GeometricallyConnected.geometrically_connectedSpace
      (Spec.map (CommRingCat.ofHom (algebraMap k E)))
      (Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j ≫ c))
      (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j ≫ c))
      (IsPullback.of_hasPullback
        (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j ≫ c)).flip
  have : CategoryTheory.PreGaloisCategory.IsConnected W :=
    isConnected_of_connectedSpace_left W
  exact isIntegral_left_of_isConnected_finiteEtale W

private local instance constantPullbackNormal :
    IsNormalIntegral
      (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j ≫ c)) := by
  have : ConnectedSpace (W).left := inferInstanceAs (ConnectedSpace
    ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j ≫ c) : Scheme.{u}))
  have : CategoryTheory.PreGaloisCategory.IsConnected W :=
    isConnected_of_connectedSpace_left W
  exact isNormalIntegral_left_of_isConnected_finiteEtale W

omit [Finite k] [IsSepClosure E κ] [IsSepClosure k κ]
  [IsIntegral X] [IsNormalIntegral X] [IsSepClosure U.functionField Ω]
  [GeometricallyConnected c] in
/-- The common-source normalization isomorphism intertwines the actual
covering-field action with its original scalar restriction. -/
theorem constantCoverAbsoluteNormalizationIso_action :
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let _ := openGenericNormalizationPointAction j Ω
    let _ := openGenericNormalizationPointAction jE Ω
    ∀ (τ : Gal(Ω/(W).left.functionField))
      (z : (U.genericExtensionMorphism Ω ≫ j).normalization),
      (constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom
          (τ.restrictScalars U.functionField • z) =
        τ • (constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom z := by
  intro instFL instLΩ towerFLΩ action actionE τ z
  let f := U.genericExtensionMorphism Ω ≫ j
  let p := (W).left.genericExtensionMorphism Ω ≫ jE
  let b := ((pullback c).obj (originalConstantFieldCover k E)).hom
  have : QuasiCompact f := quasiCompact_of_noetherianSpace_source f
  have : QuasiSeparated f := QuasiSeparated.of_quasiSeparatedSpace f
  have : QuasiCompact p := quasiCompact_of_noetherianSpace_source p
  have : QuasiSeparated p := QuasiSeparated.of_quasiSeparatedSpace p
  have hfactor : p ≫ b = f := by
    change ((W).left.genericExtensionMorphism Ω ≫ jE) ≫ b = _
    rw [Category.assoc, constantBaseChangeOpen_original, ← Category.assoc,
      constantCover_genericPoint_comp]
  let eN := finiteTargetNormalizationIso f p b hfactor
  change eN.hom (openGenericNormalizationEndomorphism j Ω
      (τ.restrictScalars U.functionField)⁻¹ z) =
    openGenericNormalizationEndomorphism jE Ω τ⁻¹ (eN.hom z)
  exact congrArg (fun m => m z) (finiteTargetNormalizationIso_hom_sourceMap f p b hfactor
    (Spec.map (CommRingCat.ofHom (τ⁻¹).toRingHom))
    ((Category.assoc _ _ _).symm.trans
      (congrArg (fun m => m ≫ jE)
        (genericExtensionMorphism_specMap_algEquiv (W).left Ω τ⁻¹))))

omit [Finite k] [IsSepClosure E κ] [IsSepClosure k κ]
  [IsIntegral X] [IsNormalIntegral X] [IsSepClosure U.functionField Ω]
  [GeometricallyConnected c] in
/-- The original stabilizer is preserved by that same equivariant
normalization isomorphism. -/
theorem constantCoverAbsoluteNormalizationIso_stabilizer_iff :
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let _ := openGenericNormalizationPointAction j Ω
    let _ := openGenericNormalizationPointAction jE Ω
    ∀ (τ : Gal(Ω/(W).left.functionField))
      (z : (U.genericExtensionMorphism Ω ≫ j).normalization),
      τ ∈ MulAction.stabilizer Gal(Ω/(W).left.functionField)
          ((constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom z) ↔
        τ.restrictScalars U.functionField ∈ MulAction.stabilizer Gal(Ω/U.functionField) z := by
  intro instFL instLΩ towerFLΩ action actionE τ z
  have he := constantCoverAbsoluteNormalizationIso_action k κ Ω c j E τ z
  constructor
  · intro h
    apply (constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom.isOpenEmbedding.injective
    exact he.trans h
  · intro h
    exact he.symm.trans (congrArg (constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom h)

omit [IsIntegral X] [IsNormalIntegral X] [GeometricallyConnected c] in
/-- The actual first-cover stabilizer on the finite constant cover is the
inverse image of the original stabilizer under the original first-quotient
inclusion. Both use the same absolute normalization point and generic field
automorphisms; no decomposition comparison is a premise. -/
theorem constantCoverFirstNormalizationPoint_stabilizer :
    let _ : CategoryTheory.PreGaloisCategory.IsConnected W :=
      constantCover_isConnected k E (j ≫ c)
    let _ : IsIntegral (W).left := isIntegral_left_of_isConnected_finiteEtale W
    let _ : IsNormalIntegral (W).left := isNormalIntegral_left_of_isConnected_finiteEtale W
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    let φ := constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
    let ι := ((arithmeticPreimage (arithmeticFirstProjection π) G).toSubgroup.subtype).comp
      φ.toMonoidHom
    let actionE := firstCoverNormalizationPointAction (U := (W).left) jE Ω πE
    ∀ z : (U.genericExtensionMorphism Ω ≫ j).normalization,
      @MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker)
          (FirstCoverNormalizationPoint (U := (W).left) jE Ω πE) inferInstance actionE
          (firstCoverNormalizationPointMk (U := (W).left) jE Ω πE
            ((constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom z)) =
        (MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
          (firstCoverNormalizationPointMk j Ω π z)).comap ι := by
  intro instConnected instIntegral instNormal instFL instLΩ towerFLΩ instSep πE φ ι actionE z
  let eN := constantCoverAbsoluteNormalizationIso k κ Ω c j E
  let _ := openGenericNormalizationPointAction j Ω
  let _ := openGenericNormalizationPointAction jE Ω
  have hfixed (τ : Gal(Ω/(W).left.functionField)) :
      τ ∈ MulAction.stabilizer Gal(Ω/(W).left.functionField) (eN.hom z) ↔
        τ.restrictScalars U.functionField ∈ MulAction.stabilizer Gal(Ω/U.functionField) z :=
    constantCoverAbsoluteNormalizationIso_stabilizer_iff k κ Ω c j E τ z
  have hquot (τ : Gal(Ω/(W).left.functionField)) :
      ι (firstNormalizationGaloisMap (U := (W).left) Ω πE τ) =
        firstNormalizationGaloisMap Ω π (τ.restrictScalars U.functionField) :=
    constantCoverGenericFirstQuotientEquiv_genericGalois
      k κ Ω (j ≫ c) E G hfix a ha τ
  apply (firstCoverNormalizationPoint_stabilizer (U := (W).left) jE Ω πE (eN.hom z)).trans
  apply Eq.trans _ (congrArg (fun H => H.comap ι)
    (firstCoverNormalizationPoint_stabilizer j Ω π z).symm)
  change (MulAction.stabilizer Gal(Ω/(W).left.functionField) (eN.hom z)).map
      (firstNormalizationGaloisMap (U := (W).left) Ω πE) =
    ((MulAction.stabilizer Gal(Ω/U.functionField) z).map
      (firstNormalizationGaloisMap Ω π)).comap ι
  ext x
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ.restrictScalars U.functionField, (hfixed τ).mp hτ, (hquot τ).symm⟩
  · rintro ⟨σ, hσ, hσx⟩
    have hlabel : arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
        (absoluteGenericGaloisToFundamentalGroup U Ω σ) ∈ E.fixingSubgroup := by
      change arithmeticFirstProjection π (firstNormalizationGaloisMap Ω π σ) ∈ E.fixingSubgroup
      rw [hσx]
      exact Eq.mp (congrArg (fun H : Subgroup Gal(κ/k) =>
        arithmeticFirstProjection π (ι x) ∈ H) hfix.symm) (φ x).property
    obtain ⟨τ, hτ⟩ := constantCover_genericGalois_lift_of_arithmetic_mem
      k κ Ω c j E σ hlabel
    subst σ
    refine ⟨τ, (hfixed τ).mpr hσ, ?_⟩
    apply φ.injective
    apply Subtype.ext
    exact (hquot τ).trans hσx

include hfix a ha in
omit [IsIntegral X] [IsNormalIntegral X] [GeometricallyConnected c] in
/-- Every label in the chosen original arithmetic image is supplied by an
actual automorphism fixing the transported normalization point. In particular,
choosing the original decomposition's constant field makes this action full
over that finite field. -/
theorem exists_constantCoverDecomposition_arithmetic_lift
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization)
    (hG : G.toSubgroup ≤
      (MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
        (firstCoverNormalizationPointMk j Ω π z)).map
          (arithmeticFirstProjection π).toMonoidHom) :
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    let _ := openGenericNormalizationPointAction jE Ω
    ∀ σ : Gal(κ/E), ∃ τ : Gal(Ω/(W).left.functionField),
      τ ∈ MulAction.stabilizer Gal(Ω/(W).left.functionField)
          ((constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom z) ∧
        πE (absoluteGenericGaloisToFundamentalGroup (W).left Ω τ) = σ := by
  intro instFL instLΩ towerFLΩ instSep πE actionE σ
  let _ := openGenericNormalizationPointAction j Ω
  let φ := constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
  let g : G := a.symm σ
  obtain ⟨x, hx, hlabel⟩ := hG g.property
  rw [firstCoverNormalizationPoint_stabilizer] at hx
  obtain ⟨δ, hδ, hδx⟩ := hx
  have hδlabel : arithmeticFirstProjection π (firstNormalizationGaloisMap Ω π δ) = g.val :=
    (congrArg (arithmeticFirstProjection π) hδx).trans hlabel
  have hmem : arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
      (absoluteGenericGaloisToFundamentalGroup U Ω δ) ∈ E.fixingSubgroup := by
    change arithmeticFirstProjection π (firstNormalizationGaloisMap Ω π δ) ∈ E.fixingSubgroup
    rw [hδlabel]
    exact Eq.mp (congrArg (fun H : Subgroup Gal(κ/k) => g.val ∈ H) hfix.symm) g.property
  obtain ⟨τ, hτ⟩ := constantCover_genericGalois_lift_of_arithmetic_mem k κ Ω c j E δ hmem
  subst δ
  refine ⟨τ, (constantCoverAbsoluteNormalizationIso_stabilizer_iff k κ Ω c j E τ z).mpr hδ, ?_⟩
  have hrestrict : restrictedArithmetic (arithmeticFirstProjection π) G
      (φ (firstNormalizationGaloisMap (U := (W).left) Ω πE τ)) = g := by
    apply Subtype.ext
    exact (congrArg (arithmeticFirstProjection π)
      (constantCoverGenericFirstQuotientEquiv_genericGalois
        k κ Ω (j ≫ c) E G hfix a ha τ)).trans hδlabel
  change arithmeticFirstProjection πE
    (firstNormalizationGaloisMap (U := (W).left) Ω πE τ) = σ
  calc
    arithmeticFirstProjection πE (firstNormalizationGaloisMap (U := (W).left) Ω πE τ) =
        a (restrictedArithmetic (arithmeticFirstProjection π) G
          (φ (firstNormalizationGaloisMap (U := (W).left) Ω πE τ))) :=
      (constantCoverGenericFirstQuotientEquiv_arithmetic k κ Ω (j ≫ c) E G hfix a ha _).symm
    _ = a g := congrArg a hrestrict
    _ = σ := a.apply_symm_apply σ

end AnabelianGeometry.FiniteField.ArithmeticSection
