/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverNormalizationDecomposition
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantFieldGeometricCriterion
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Integral
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverNormalizationPoints
public import Nyll.AnabelianGeometry.FiniteField.DecompositionLiftSeparation
public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Nyll.ProCGroups.Abelian.FirstQuotientGeometricKernel
public import Nyll.GaloisCohomology.FieldTheory.FiniteFrobeniusTower
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-!
# Full inertia quotients on the actual finite constant cover

The original first-quotient inclusion identifies its entire geometric kernel
with the original geometric kernel. Its inverse image of the original point
stabilizer is the stabilizer of the same transported normalization point.
These two literal comparisons identify the full inertia quotients, retaining
the original arithmetic conjugation on every representative.

For a decomposition element with a positive Frobenius label, its power by
the actual constant degree lies in the original constant inclusion and has
that same positive Frobenius exponent over the enlarged field. Thus native
fixed vanishing over finite constants descends to the original quotient.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia ProCGroups.Abelian
open scoped IsMulCommutative

namespace AnabelianGeometry.FiniteField.ArithmeticSection

/-- A homomorphism retaining subgroup representatives commutes with normal conjugation. -/
private theorem subgroupMap_conjNormal
    {P PE : Type*} [Group P] [Group PE]
    {A : Subgroup P} {AE : Subgroup PE} [A.Normal] [AE.Normal]
    (ι : PE →* P) (f : AE →* A)
    (hf : ∀ x : AE, (f x).val = ι x.val) (δ : PE) (x : AE) :
    f (MulAut.conjNormal δ x) = MulAut.conjNormal (ι δ) (f x) := by
  apply Subtype.ext
  change (f (MulAut.conjNormal δ x)).val = ι δ * (f x).val * (ι δ)⁻¹
  calc
    (f (MulAut.conjNormal δ x)).val = ι (δ * x.val * δ⁻¹) := hf _
    _ = ι δ * ι x.val * (ι δ)⁻¹ := by rw [map_mul, map_mul, map_inv]
    _ = ι δ * (f x).val * (ι δ)⁻¹ :=
      congrArg (fun y : P => ι δ * y * (ι δ)⁻¹) (hf x).symm

variable (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {C U : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : C ⟶ Spec (.of k)) [GeometricallyConnected c]
  (j : U ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  (G : OpenSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (a : G ≃ₜ* Gal(κ/E))
  (ha : ∀ (σ : G) (x : κ), a σ x = (σ : Gal(κ/k)) x)

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
local notation "W" => CategoryTheory.Functor.obj (pullback (j ≫ c))
  (originalConstantFieldCover k E)
local notation "fE" => Limits.pullback.fst
  (CategoryTheory.Comma.hom (CategoryTheory.MorphismProperty.Comma.toComma
    (originalConstantFieldCover k E))) (j ≫ c)
local notation "jE" => constantBaseChangeOpen k E c j

local instance constantCoverInertiaGaloisT1 : T1Space Gal(κ/E) :=
  @T2Space.t1Space _ (krullTopology E κ) (krullTopology_t2 (K := E) (L := κ))

/-- The actual constant first-quotient inclusion restricts to an equivalence
of the entire original geometric kernels. -/
def constantCoverFirstGeometricEquiv :
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    let _ : CompactSpace πE.toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πE
    (arithmeticFirstProjection πE).toMonoidHom.ker ≃ₜ*
      (arithmeticFirstProjection π).toMonoidHom.ker := by
  intro instLΩ πE kernelCompact
  let φ := constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
  let A := (arithmeticFirstProjection π).toMonoidHom.ker
  let AE := (arithmeticFirstProjection πE).toMonoidHom.ker
  have : CompactSpace AE :=
    ProCGroups.ContinuousMonoidHom.compactSpace_ker (arithmeticFirstProjection πE)
  have hkernel (x : ArithmeticFirstQuotient πE.toMonoidHom.ker) :
      x ∈ AE ↔ (φ x).val ∈ A := by
    have hmark := constantCoverGenericFirstQuotientEquiv_arithmetic
      k κ Ω (j ≫ c) E G hfix a ha x
    change a (restrictedArithmetic (arithmeticFirstProjection π) G (φ x)) =
      arithmeticFirstProjection πE x at hmark
    constructor
    · intro hx
      have h := a.injective ((hmark.trans hx).trans a.map_one.symm)
      exact congrArg (fun g : G => (g : Gal(κ/k))) h
    · intro hx
      have h : restrictedArithmetic (arithmeticFirstProjection π) G (φ x) = 1 :=
        Subtype.ext hx
      exact hmark.symm.trans ((congrArg a h).trans a.map_one)
  let f : AE →ₜ* A :=
    { toFun x := ⟨(φ x.val).val, (hkernel x.val).mp x.property⟩
      map_one' := Subtype.ext (congrArg
        (fun g : arithmeticPreimage (arithmeticFirstProjection π) G => g.val) φ.map_one)
      map_mul' x y := Subtype.ext (congrArg
        (fun g : arithmeticPreimage (arithmeticFirstProjection π) G => g.val)
        (φ.map_mul x.val y.val))
      continuous_toFun := (continuous_subtypeVal.comp
        (φ.continuous_toFun.comp continuous_subtypeVal)).subtype_mk _ }
  apply ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2
    f.toMonoidHom f.continuous_toFun
  constructor
  · intro x y h
    apply Subtype.ext
    apply φ.injective
    exact Subtype.ext (congrArg (fun g : A => g.val) h)
  · intro x
    have hxG : arithmeticFirstProjection π x.val ∈ G := by
      have hx : arithmeticFirstProjection π x.val = 1 := x.property
      rw [hx]
      exact G.one_mem
    let y := φ.symm ⟨x.val, hxG⟩
    have hy : (φ y).val = x.val := congrArg
      (fun g : arithmeticPreimage (arithmeticFirstProjection π) G => g.val)
      (φ.apply_symm_apply _)
    exact ⟨⟨y, (hkernel y).mpr (hy.symm ▸ x.property)⟩, Subtype.ext hy⟩

omit [IsIntegral C] [IsNormalIntegral C] [IsSepClosure U.functionField Ω]
  [GeometricallyConnected c] [IsOpenImmersion j] in
/-- Its underlying map is the original constant inclusion, on each original
geometric representative. -/
theorem constantCoverFirstGeometricEquiv_coe :
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    let _ : CompactSpace πE.toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πE
    ∀ x : (arithmeticFirstProjection πE).toMonoidHom.ker,
      (constantCoverFirstGeometricEquiv k κ Ω c j E G hfix a ha x).val =
        (constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha x.val).val := by
  intro instLΩ πE kernelCompact x
  rfl

omit [IsIntegral C] [IsNormalIntegral C] [GeometricallyConnected c] in
/-- The same original geometric equivalence sends the entire actual
inertia intersection onto the original inertia intersection. -/
theorem constantCoverFirstGeometricEquiv_map_inertia
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization) :
    let _ : CategoryTheory.PreGaloisCategory.IsConnected W :=
      constantCover_isConnected k E (j ≫ c)
    let _ : IsIntegral (W).left := isIntegral_left_of_isConnected_finiteEtale W
    let _ : IsNormalIntegral (W).left := isNormalIntegral_left_of_isConnected_finiteEtale W
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    let _ : CompactSpace πE.toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πE
    let actionE := firstCoverNormalizationPointAction (U := (W).left) jE Ω πE
    let DE := @MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker)
      (FirstCoverNormalizationPoint (U := (W).left) jE Ω πE) inferInstance actionE
      (firstCoverNormalizationPointMk (U := (W).left) jE Ω πE
        ((constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom z))
    let D := MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
      (firstCoverNormalizationPointMk j Ω π z)
    (DE.subgroupOf (arithmeticFirstProjection πE).toMonoidHom.ker).map
        (constantCoverFirstGeometricEquiv k κ Ω c j E G hfix a ha).toMonoidHom =
      D.subgroupOf (arithmeticFirstProjection π).toMonoidHom.ker := by
  intro instConnected instIntegral instNormal instFL instLΩ towerFLΩ instSep πE
    kernelCompact actionE DE D
  let φ := constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
  let ι := (arithmeticPreimage (arithmeticFirstProjection π) G).toSubgroup.subtype.comp
    φ.toMonoidHom
  let e := constantCoverFirstGeometricEquiv k κ Ω c j E G hfix a ha
  have he (x : (arithmeticFirstProjection πE).toMonoidHom.ker) :
      (e x).val = ι x.val := constantCoverFirstGeometricEquiv_coe k κ Ω c j E G hfix a ha x
  have hD : DE = D.comap ι :=
    constantCoverFirstNormalizationPoint_stabilizer k κ Ω c j E G hfix a ha z
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change (e y).val ∈ D
    rw [he]
    have hyD : y.val ∈ DE := hy
    rw [hD] at hyD
    exact hyD
  · intro hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    change (e.symm x).val ∈ DE
    rw [hD]
    change ι (e.symm x).val ∈ D
    rw [← he, e.apply_symm_apply]
    exact hx

/-- The actual full inertia quotients are topologically equivalent under
the same finite constant inclusion. -/
def constantCoverFirstInertiaQuotientEquiv
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization) :
    let _ : CategoryTheory.PreGaloisCategory.IsConnected W :=
      constantCover_isConnected k E (j ≫ c)
    let _ : IsIntegral (W).left := isIntegral_left_of_isConnected_finiteEtale W
    let _ : IsNormalIntegral (W).left := isNormalIntegral_left_of_isConnected_finiteEtale W
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    let _ : CompactSpace πE.toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πE
    let actionE := firstCoverNormalizationPointAction (U := (W).left) jE Ω πE
    let DE := @MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker)
      (FirstCoverNormalizationPoint (U := (W).left) jE Ω πE) inferInstance actionE
      (firstCoverNormalizationPointMk (U := (W).left) jE Ω πE
        ((constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom z))
    let D := MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
      (firstCoverNormalizationPointMk j Ω π z)
    let AE := (arithmeticFirstProjection πE).toMonoidHom.ker
    let _ : IsMulCommutative AE := arithmeticFirstProjection_ker_isMulCommutative πE
    (AE ⧸ DE.subgroupOf AE) ≃ₜ*
      ((arithmeticFirstProjection π).toMonoidHom.ker ⧸
        D.subgroupOf (arithmeticFirstProjection π).toMonoidHom.ker) := by
  intro instConnected instIntegral instNormal instFL instLΩ towerFLΩ instSep πE
    kernelCompact actionE DE D
    AE commutativeAE
  exact ProCGroups.QuotientGroup.congrₜ _ _
    (constantCoverFirstGeometricEquiv k κ Ω c j E G hfix a ha)
    (constantCoverFirstGeometricEquiv_map_inertia k κ Ω c j E G hfix a ha z)

omit [IsIntegral C] [IsNormalIntegral C] [GeometricallyConnected c] in
/-- The quotient equivalence retains the actual geometric representative. -/
theorem constantCoverFirstInertiaQuotientEquiv_mk
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization) :
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    let _ : CompactSpace πE.toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πE
    ∀ x : (arithmeticFirstProjection πE).toMonoidHom.ker,
      constantCoverFirstInertiaQuotientEquiv k κ Ω c j E G hfix a ha z
          (QuotientGroup.mk x) =
        QuotientGroup.mk (constantCoverFirstGeometricEquiv k κ Ω c j E G hfix a ha x) := by
  intro instFL instLΩ towerFLΩ instSep πE kernelCompact x
  rfl

omit [IsIntegral C] [IsNormalIntegral C] [GeometricallyConnected c] in
/-- The same comparison intertwines the original arithmetic conjugation,
including the wild part of the inertia quotient. -/
theorem constantCoverFirstInertiaQuotientEquiv_conjugation_mk
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization) :
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    let _ : CompactSpace πE.toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πE
    let φ := constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
    ∀ (δ : ArithmeticFirstQuotient πE.toMonoidHom.ker)
      (x : (arithmeticFirstProjection πE).toMonoidHom.ker),
      constantCoverFirstInertiaQuotientEquiv k κ Ω c j E G hfix a ha z
          (QuotientGroup.mk (MulAut.conjNormal δ x)) =
        QuotientGroup.mk (MulAut.conjNormal (φ δ).val
          (constantCoverFirstGeometricEquiv k κ Ω c j E G hfix a ha x)) := by
  intro instFL instLΩ towerFLΩ instSep πE kernelCompact φ δ x
  let AE := (arithmeticFirstProjection πE).toMonoidHom.ker
  let A := (arithmeticFirstProjection π).toMonoidHom.ker
  let D := MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
    (firstCoverNormalizationPointMk j Ω π z)
  let eK : AE ≃ₜ* A := constantCoverFirstGeometricEquiv k κ Ω c j E G hfix a ha
  let ι : ArithmeticFirstQuotient πE.toMonoidHom.ker →*
      ArithmeticFirstQuotient (π).toMonoidHom.ker :=
    (arithmeticPreimage (arithmeticFirstProjection π) G).toSubgroup.subtype.comp
      φ.toMonoidHom
  have hconj : eK (MulAut.conjNormal δ x) =
      MulAut.conjNormal (φ δ).val (eK x) :=
    subgroupMap_conjNormal ι eK.toMonoidHom
      (fun y => constantCoverFirstGeometricEquiv_coe k κ Ω c j E G hfix a ha y) δ x
  exact (constantCoverFirstInertiaQuotientEquiv_mk k κ Ω c j E G hfix a ha z
    (MulAut.conjNormal δ x)).trans
      (congrArg (fun y : A => (QuotientGroup.mk y : A ⧸ D.subgroupOf A)) hconj)

private theorem decompositionInertiaQuotientConj_fixed_pow
    {P : Type*} [Group P] (A D : Subgroup P) [A.Normal] [IsMulCommutative A]
    (d : D) (x : A)
    (h : decompositionInertiaQuotientConj A D d (QuotientGroup.mk x) =
      QuotientGroup.mk x) (m : ℕ) :
    decompositionInertiaQuotientConj A D (d ^ m) (QuotientGroup.mk x) =
      QuotientGroup.mk x := by
  apply (decompositionInertiaQuotientConj_fixed_iff A D (d ^ m) x).mpr
  have hx := (decompositionInertiaQuotientConj_fixed_iff A D d x).mp h
  have hpow : (x : P)⁻¹ * (d : P) ^ m * (x : P) =
      ((x : P)⁻¹ * (d : P) * (x : P)) ^ m := by
    have h := map_pow (MulAut.conj (x : P)⁻¹) (d : P) m
    change (x : P)⁻¹ * (d : P) ^ m * ((x : P)⁻¹)⁻¹ =
      ((x : P)⁻¹ * (d : P) * ((x : P)⁻¹)⁻¹) ^ m at h
    simpa only [inv_inv] using h
  change (x : P)⁻¹ * (d : P) ^ m * (x : P) ∈ D
  rw [hpow]
  exact D.pow_mem hx m

omit [IsIntegral C] [IsNormalIntegral C] [GeometricallyConnected c] in
include hfix a ha in
/-- Native fixed vanishing on the same finite constant cover descends to
every positive Frobenius power on the original full inertia quotient.
The constant degree, the lifted decomposition element, and its exact
Frobenius label are constructed from the original maps. -/
theorem firstCover_inertiaQuotient_fixed_eq_one_of_constantCover
    [Fintype k] [Fintype E] [FiniteDimensional k E] [IsAlgClosed κ]
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization) :
    let _ : CategoryTheory.PreGaloisCategory.IsConnected W :=
      constantCover_isConnected k E (j ≫ c)
    let _ : IsIntegral (W).left := isIntegral_left_of_isConnected_finiteEtale W
    let _ : IsNormalIntegral (W).left := isNormalIntegral_left_of_isConnected_finiteEtale W
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    let _ : CompactSpace πE.toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πE
    let actionE := firstCoverNormalizationPointAction (U := (W).left) jE Ω πE
    let DE := @MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker)
      (FirstCoverNormalizationPoint (U := (W).left) jE Ω πE) inferInstance actionE
      (firstCoverNormalizationPointMk (U := (W).left) jE Ω πE
        ((constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom z))
    let D := MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
      (firstCoverNormalizationPointMk j Ω π z)
    let AE := (arithmeticFirstProjection πE).toMonoidHom.ker
    let _ : IsMulCommutative AE := arithmeticFirstProjection_ker_isMulCommutative πE
    let A := (arithmeticFirstProjection π).toMonoidHom.ker
    (∀ n : ℕ, n ≠ 0 → ∀ δ : DE,
      arithmeticFirstProjection πE δ.val =
        FiniteField.frobeniusAlgEquivOfAlgebraic E κ ^ n →
      ∀ q : AE ⧸ DE.subgroupOf AE,
        decompositionInertiaQuotientConj AE DE δ q = q → q = 1) →
    ∀ n : ℕ, n ≠ 0 → ∀ δ : D,
      arithmeticFirstProjection π δ.val =
        FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n →
      ∀ q : A ⧸ D.subgroupOf A,
        decompositionInertiaQuotientConj A D δ q = q → q = 1 := by
  intro instConnected instIntegral instNormal instFL instLΩ towerFLΩ instSep πE
    kernelCompact actionE DE D
    AE commutativeAE A hlocal n hn δ hδ q hq
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (D.subgroupOf A) q
  let d := Module.finrank k E
  let φk := FiniteField.frobeniusAlgEquivOfAlgebraic k κ
  let φE := FiniteField.frobeniusAlgEquivOfAlgebraic E κ
  let restriction : Gal(κ/E) →* Gal(κ/k) :=
    { toFun τ := τ.restrictScalars k
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hφ : restriction φE = φk ^ d :=
    FiniteField.frobeniusAlgEquiv_restrictScalars k E κ
  have hφpow : restriction (φE ^ n) = (φk ^ n) ^ d := by
    rw [map_pow, hφ, ← pow_mul, ← pow_mul, Nat.mul_comm d n]
  let g := a.symm (φE ^ n)
  have hg : g.val = restriction (φE ^ n) := by
    apply AlgEquiv.ext
    intro b
    exact (ha g b).symm.trans
      (congrArg (fun τ : Gal(κ/E) => τ b) (a.apply_symm_apply (φE ^ n)))
  have hδlabelpow : arithmeticFirstProjection π (δ.val ^ d) = g.val := by
    rw [map_pow, hδ, hg, hφpow]
  have hδG : arithmeticFirstProjection π (δ.val ^ d) ∈ G := by
    rw [hδlabelpow]
    exact g.property
  let φ := constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
  let H := arithmeticPreimage (arithmeticFirstProjection π) G
  let ι := H.toSubgroup.subtype.comp φ.toMonoidHom
  let δraw := φ.symm ⟨δ.val ^ d, hδG⟩
  have hδraw : (φ δraw).val = δ.val ^ d :=
    congrArg (fun g : H => g.val) (φ.apply_symm_apply _)
  have hδmark : restrictedArithmetic (arithmeticFirstProjection π) G (φ δraw) = g := by
    apply Subtype.ext
    change arithmeticFirstProjection π (φ δraw).val = g.val
    rw [hδraw]
    exact hδlabelpow
  have hlabelE : arithmeticFirstProjection πE δraw = φE ^ n := by
    have hm := constantCoverGenericFirstQuotientEquiv_arithmetic
      k κ Ω (j ≫ c) E G hfix a ha δraw
    change a (restrictedArithmetic (arithmeticFirstProjection π) G (φ δraw)) =
      arithmeticFirstProjection πE δraw at hm
    exact hm.symm.trans ((congrArg a hδmark).trans (a.apply_symm_apply _))
  have hD : DE = D.comap ι :=
    constantCoverFirstNormalizationPoint_stabilizer k κ Ω c j E G hfix a ha z
  have hδD : δraw ∈ DE := by
    rw [hD]
    change (φ δraw).val ∈ D
    rw [hδraw]
    exact D.pow_mem δ.property d
  let δE : DE := ⟨δraw, hδD⟩
  let eK : AE ≃ₜ* A := constantCoverFirstGeometricEquiv k κ Ω c j E G hfix a ha
  let eQ : (AE ⧸ DE.subgroupOf AE) ≃ₜ* (A ⧸ D.subgroupOf A) :=
    constantCoverFirstInertiaQuotientEquiv k κ Ω c j E G hfix a ha z
  let xE : AE := eK.symm x
  have hpow := decompositionInertiaQuotientConj_fixed_pow A D δ x hq d
  have normalAE : AE.Normal :=
    MonoidHom.normal_ker (arithmeticFirstProjection πE).toMonoidHom
  have : (DE.subgroupOf AE).Normal := Subgroup.normal_of_isMulCommutative _
  have normalA : A.Normal :=
    MonoidHom.normal_ker (arithmeticFirstProjection π).toMonoidHom
  let qE : AE → AE ⧸ DE.subgroupOf AE := QuotientGroup.mk
  let qA : A → A ⧸ D.subgroupOf A := QuotientGroup.mk
  let conjE : ArithmeticFirstQuotient πE.toMonoidHom.ker → AE → AE :=
    fun g y => @MulAut.conjNormal _ _ AE normalAE g y
  let conjA : ArithmeticFirstQuotient (π).toMonoidHom.ker → A → A :=
    fun g y => @MulAut.conjNormal _ _ A normalA g y
  have hx : eK xE = x := eK.apply_symm_apply x
  have hmk : eQ (qE xE) = qA (eK xE) :=
    constantCoverFirstInertiaQuotientEquiv_mk k κ Ω c j E G hfix a ha z xE
  have hbase : eQ (qE xE) = qA x := hmk.trans (congrArg qA hx)
  have hconj : eQ (qE (conjE δraw xE)) =
      qA (conjA (φ δraw).val (eK xE)) :=
    constantCoverFirstInertiaQuotientEquiv_conjugation_mk
      k κ Ω c j E G hfix a ha z δraw xE
  have hlabelConj : qA (conjA (φ δraw).val (eK xE)) =
      qA (conjA (δ.val ^ d) (eK xE)) :=
    congrArg (fun g : ArithmeticFirstQuotient (π).toMonoidHom.ker =>
      qA (conjA g (eK xE))) hδraw
  have hxConj : qA (conjA (δ.val ^ d) (eK xE)) =
      qA (conjA (δ.val ^ d) x) :=
    congrArg (fun y : A => qA (conjA (δ.val ^ d) y)) hx
  have hpowRep : qA (conjA (δ.val ^ d) x) = qA x :=
    (decompositionInertiaQuotientConj_mk A D (δ ^ d) x).symm.trans hpow
  have hfixedE : decompositionInertiaQuotientConj AE DE δE (qE xE) = qE xE := by
    apply eQ.toEquiv.injective
    have hcalc : eQ (decompositionInertiaQuotientConj AE DE δE (qE xE)) =
        eQ (qE (conjE δraw xE)) :=
      congrArg (fun y : AE ⧸ DE.subgroupOf AE => eQ y)
        (decompositionInertiaQuotientConj_mk AE DE δE xE)
    exact hcalc.trans
      (hconj.trans (hlabelConj.trans (hxConj.trans (hpowRep.trans hbase.symm))))
  have hzero := hlocal n hn δE hlabelE (qE xE) hfixedE
  have hmap : eQ (qE xE) = 1 :=
    (congrArg (fun y : AE ⧸ DE.subgroupOf AE => eQ y) hzero).trans (map_one eQ)
  exact hbase.symm.trans hmap
end AnabelianGeometry.FiniteField.ArithmeticSection
