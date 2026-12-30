/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.Algebra.FixedFieldTransfer
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.FixedFieldSymbol
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.ClassFormation.Representation
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.ClassGroup.FiniteExtensionIntermediateTower
public import Nyll.ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Main
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.NativeFixedFieldTransfer
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.Extension.BaseChangeTower
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.ClassFieldTheory.Algebra.GaloisRestrictionFinrankOne

/-!
# Actual fixed-field Artin symbols and finite transfer

The original inclusion of idele classes is carried by fixed-coefficient
descent to the original inclusion of fixed elements. The proved abstract
transfer naturality therefore gives the finite Artin square on actual
fixed fields. Its Galois arrow is the existing group transfer, expressed
through the original quotient-to-relative-Galois equivalences.

This identifies the finite arithmetic transition needed for constant
stages. Neither a function-group transition square nor compatibility of
the actual Artin maps with transfer is assumed.
-/

@[expose] public section

universe u v w

noncomputable section

open ClassFormation LocalClassFieldTheory KummerTheory CyclicCohomology
open FunctionField.IdeleClassGroup.FiniteExtensionLimit

namespace FunctionField

section FixedCoefficients

variable (k : Type u) (K : Type v) (Ω : Type w)
    [Field k] [Finite k] [Field K] [Field Ω]
    [Algebra k K] [Algebra (RatFunc k) K] [FunctionField k K]
    [Algebra K Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
    [IsScalarTower k K Ω] [IsScalarTower (RatFunc k) K Ω]
    [IsScalarTower k (RatFunc k) Ω] [IsGalois K Ω]

/-- Actual idele-class inclusion is the original inclusion of fixed coefficients. -/
theorem abstractFixedClassEquiv_baseChange (H J : FiniteAbstractField Gal(Ω/K))
    (hJH : J.field.toSubgroup ≤ H.field.toSubgroup) :
    let _ : FiniteDimensional K (abstractFixedField K Ω H.field) :=
      abstractFixedField_finiteDimensional K Ω H.field H.finite
    let _ : FiniteDimensional K (abstractFixedField K Ω J.field) :=
      abstractFixedField_finiteDimensional K Ω J.field J.finite
    let _ : Algebra (abstractFixedField K Ω H.field) (abstractFixedField K Ω J.field) :=
      (IntermediateField.inclusion (abstractFixedField_le K Ω hJH)).toRingHom.toAlgebra
    let _ : IsScalarTower K (abstractFixedField K Ω H.field)
        (abstractFixedField K Ω J.field) :=
      IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext rfl)
    let _ : IsScalarTower k (abstractFixedField K Ω H.field)
        (abstractFixedField K Ω J.field) :=
      IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext rfl)
    let _ : FiniteDimensional (abstractFixedField K Ω H.field)
        (abstractFixedField K Ω J.field) := FiniteDimensional.right K _ _
    let _ : Algebra.IsSeparable (abstractFixedField K Ω H.field)
        (abstractFixedField K Ω J.field) :=
      Algebra.isSeparable_tower_top_of_isSeparable K _ _
    ∀ c : Additive (IdeleClassGroup k (abstractFixedField K Ω H.field)),
      abstractFixedClassEquiv k K Ω J.field J.finite
          (Additive.ofMul (IdeleClassGroup.baseChange (k := k)
            (K := abstractFixedField K Ω H.field)
            (L := abstractFixedField K Ω J.field) c.toMul)) =
        fixedFieldInclusion (ideleClassRepresentation k K Ω) H.field J.field hJH
          (abstractFixedClassEquiv k K Ω H.field H.finite c) := by
  intro hFfinite hEfinite aFE hKFE hkFE hFEfinite hFEsep c
  apply Subtype.ext
  change (abstractFixedClassEquiv k K Ω J.field J.finite
      (Additive.ofMul (IdeleClassGroup.baseChange (k := k)
        (K := abstractFixedField K Ω H.field)
        (L := abstractFixedField K Ω J.field) c.toMul))).val =
    (abstractFixedClassEquiv k K Ω H.field H.finite c).val
  rw [abstractFixedClassEquiv_coe, abstractFixedClassEquiv_coe]
  exact congrArg Additive.ofMul
    (ofIntermediate_baseChange (abstractFixedField K Ω H.field)
      (abstractFixedField K Ω J.field) (abstractFixedField_le K Ω hJH) c.toMul)

end FixedCoefficients

section ArtinTransfer

variable (k : Type u) (K : Type v) (Ω : Type w)
    [Field k] [Finite k] [Field K] [Field Ω]
    [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K] [Algebra K Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
    [IsScalarTower k K Ω] [IsScalarTower (RatFunc k) K Ω]
    [IsScalarTower k (RatFunc k) Ω] [IsGalois K Ω] [IsSepClosed Ω]

/-- The original Artin symbol of actual idele-class inclusion is the
original finite transfer of the lower Artin symbol. -/
theorem fixedFieldArtin_baseChange_transfer
    (T : FiniteAbstractFieldExtension Gal(Ω/K)) (U : ClosedSubgroup Gal(Ω/K))
    (hU : U.toSubgroup ≤ T.field.field.toSubgroup)
    [hUnormal : (extensionSubgroup T.base.field U (hU.trans T.below)).Normal]
    [hUfinite : Finite (T.base.field.toSubgroup ⧸
      extensionSubgroup T.base.field U (hU.trans T.below))] :
    let hUnormal' : (extensionSubgroup T.field.field U hU).Normal :=
      transferNormNaturality_intermediateExtension_normal
        T.base.field T.field.field U hU T.below
    let hUfinite' : Finite (T.field.field.toSubgroup ⧸
        extensionSubgroup T.field.field U hU) :=
      Finite.of_injective
        (transferNormNaturalityIntermediateInclusion T.base.field T.field.field U hU T.below)
        (transferNormNaturalityIntermediateInclusion_injective
          T.base.field T.field.field U hU T.below)
    let _ : FiniteDimensional K (abstractFixedField K Ω T.base.field) :=
      abstractFixedField_finiteDimensional K Ω T.base.field T.base.finite
    let _ : FiniteDimensional K (abstractFixedField K Ω T.field.field) :=
      abstractFixedField_finiteDimensional K Ω T.field.field T.field.finite
    let _ : Algebra (abstractFixedField K Ω T.base.field)
        (abstractFixedField K Ω T.field.field) :=
      (IntermediateField.inclusion (abstractFixedField_le K Ω T.below)).toRingHom.toAlgebra
    let _ : IsScalarTower K (abstractFixedField K Ω T.base.field)
        (abstractFixedField K Ω T.field.field) :=
      IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext rfl)
    let _ : IsScalarTower k (abstractFixedField K Ω T.base.field)
        (abstractFixedField K Ω T.field.field) :=
      IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext rfl)
    let _ : FiniteDimensional (abstractFixedField K Ω T.base.field)
        (abstractFixedField K Ω T.field.field) := FiniteDimensional.right K _ _
    let _ : Algebra.IsSeparable (abstractFixedField K Ω T.base.field)
        (abstractFixedField K Ω T.field.field) :=
      Algebra.isSeparable_tower_top_of_isSeparable K _ _
    ∀ c : IdeleClassGroup k (abstractFixedField K Ω T.base.field),
      fixedFieldArtin k K Ω T.field ⟨U, hU, hUnormal', hUfinite'⟩
          (IdeleClassGroup.baseChange (k := k)
            (K := abstractFixedField K Ω T.base.field)
            (L := abstractFixedField K Ω T.field.field) c) =
        fixedFieldAbelianizedTransfer K Ω T U hU
          (fixedFieldArtin k K Ω T.base
            ⟨U, hU.trans T.below, hUnormal, hUfinite⟩ c) := by
  intro hUnormal' hUfinite' hFfinite hEfinite aFE hKFE hkFE hFEfinite hFEsep c
  let A := ideleClassRepresentation k K Ω
  let D := fullConstantDegreeData k K Ω
  let v := ideleClassValuationData k K Ω
  have hcf := ideleClassRepresentation_satisfiesClassFieldAxiom k K Ω
  let E : FiniteGaloisSubextension T.base.field :=
    ⟨U, hU.trans T.below, hUnormal, hUfinite⟩
  let E' : FiniteGaloisSubextension T.field.field := ⟨U, hU, hUnormal', hUfinite'⟩
  let eH := abstractExtensionQuotientEquivGaloisGroup K Ω T.base.field U
    (hU.trans T.below) hUnormal
  let eJ := abstractExtensionQuotientEquivGaloisGroup K Ω T.field.field U hU hUnormal'
  let a := abstractFixedClassEquiv k K Ω T.base.field T.base.finite (Additive.ofMul c)
  let z := ((D.normResidueSymbol A v hcf T.base E)
    (finiteNormClass A T.base.field U (hU.trans T.below) a)).toMul
  have h := DFunLike.congr_fun
    (D.normResidueNaturality_transfer_inclusion A v hcf T U hU)
    (finiteNormClass A T.base.field U (hU.trans T.below) a)
  change Additive.ofMul
      (transferNormNaturalityTransfer T.base.field T.field.field U hU T.below z) =
    (D.normResidueSymbol A v hcf T.field E')
      (transferNormNaturalityNormQuotientInclusion A T.base.field T.field.field U
        hU T.below (finiteNormClass A T.base.field U (hU.trans T.below) a)) at h
  have hq := transferNormNaturality_normQuotientInclusion_finiteNormClass
    A T.base.field T.field.field U hU T.below a
  have hinc := abstractFixedClassEquiv_baseChange k K Ω T.base T.field T.below
    (Additive.ofMul c)
  have hclass := hq.trans
    (congrArg (finiteNormClass A T.field.field U hU) hinc.symm)
  have hsymbol := h.trans
    (congrArg (D.normResidueSymbol A v hcf T.field E') hclass)
  change eJ.abelianizationCongr
      ((D.normResidueSymbol A v hcf T.field E')
        (finiteNormClass A T.field.field U hU
          (abstractFixedClassEquiv k K Ω T.field.field T.field.finite
            (Additive.ofMul (IdeleClassGroup.baseChange (k := k)
              (K := abstractFixedField K Ω T.base.field)
              (L := abstractFixedField K Ω T.field.field) c))))).toMul =
    fixedFieldAbelianizedTransfer K Ω T U hU (eH.abelianizationCongr z)
  exact (congrArg eJ.abelianizationCongr (congrArg Additive.toMul hsymbol)).symm.trans
    (fixedFieldAbelianizedTransfer_apply K Ω T U hU z).symm

variable [AlgebraicCurve.HasPrincipalDivisors k K]

/-- For a class from the original field, take the transfer after changing
base to the lower fixed field. -/
theorem fixedFieldArtin_baseChange_originalTransfer
    (S : FiniteAbstractFieldExtension Gal(Ω/K))
    (T : FiniteGaloisSubextension S.field.field)
    [hTnormal : (extensionSubgroup S.base.field T.field (T.below.trans S.below)).Normal]
    [hTfinite : Finite (S.base.field.toSubgroup ⧸
      extensionSubgroup S.base.field T.field (T.below.trans S.below))] :
    let F₀ := abstractFixedField K Ω S.base.field
    let F := abstractFixedField K Ω S.field.field
    let U : FiniteGaloisSubextension S.base.field :=
      ⟨T.field, T.below.trans S.below, hTnormal, hTfinite⟩
    have _ : FiniteDimensional K F₀ :=
      abstractFixedField_finiteDimensional K Ω S.base.field S.base.finite
    have _ : FiniteDimensional K F :=
      abstractFixedField_finiteDimensional K Ω S.field.field S.field.finite
    let _ : Algebra F₀ F :=
      (IntermediateField.inclusion
        (abstractFixedField_le K Ω S.below)).toRingHom.toAlgebra
    have _ : IsScalarTower K F₀ F :=
      IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext rfl)
    have _ : IsScalarTower k F₀ F :=
      IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext rfl)
    have _ : FiniteDimensional F₀ F := FiniteDimensional.right K F₀ F
    have _ : Algebra.IsSeparable F₀ F :=
      Algebra.isSeparable_tower_top_of_isSeparable K F₀ F
    ∀ c : IdeleClassGroup k K,
      fixedFieldArtin k K Ω S.field T
          (IdeleClassGroup.baseChange (k := k) (K := K) (L := F) c) =
        fixedFieldAbelianizedTransfer K Ω S T.field T.below
          (fixedFieldArtin k K Ω S.base U
            (IdeleClassGroup.baseChange (k := k) (K := K) (L := F₀) c)) := by
  intro F₀ F U hKF₀ hKF aF₀F hKF₀F hkF₀F hF₀F hF₀Fsep c
  let c₀ := IdeleClassGroup.baseChange (k := k) (K := K) (L := F₀) c
  have hTower : IdeleClassGroup.baseChange (k := k) (K := F₀) (L := F) c₀ =
      IdeleClassGroup.baseChange (k := k) (K := K) (L := F) c :=
    IdeleClassGroup.baseChange_trans (k := k) (K := K) (L := F₀) (M := F) c
  exact (congrArg (fixedFieldArtin k K Ω S.field T) hTower.symm).trans
    (fixedFieldArtin_baseChange_transfer k K Ω S T.field T.below c₀)

end ArtinTransfer

section NativeTransfer

variable (K : Type v) [Field K]
    (H : FiniteAbstractField Gal(SeparableClosure K/K))
    (T : FiniteGaloisSubextension H.field) [T.field.toSubgroup.Normal]

/-- On the intrinsic base, scalar restriction followed by native transfer
is the original transfer between the two fixed fields. -/
theorem nativeFixedFieldAbelianizedTransfer_intrinsic :
    let S := finiteAbstractFieldOverIntrinsicBase K H
    let F₀ := abstractFixedField K (SeparableClosure K) (intrinsicFiniteAbstractBase K).field
    let E := abstractFixedField K (SeparableClosure K) T.field
    have hTB : T.field.toSubgroup ≤ S.base.field.toSubgroup := T.below.trans S.below
    have _ : (extensionSubgroup S.base.field T.field hTB).Normal := inferInstance
    have _ : Finite
        (S.base.field.toSubgroup ⧸ extensionSubgroup S.base.field T.field hTB) :=
      (finiteAbstractFieldOverIntrinsicBase K T.toFiniteAbstractFieldExtension.field).finiteQuotient
    let _ : Algebra F₀ E := (abstractRelativeFixedField K (SeparableClosure K) hTB).algebra
    have _ : IsScalarTower K F₀ E :=
      IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext rfl)
    ∀ b : Group.Abelianization Gal(E/F₀),
      nativeFixedFieldAbelianizedTransfer K H T
          (Group.Abelianization.map (AlgEquiv.restrictScalarsHom K : Gal(E/F₀) →* Gal(E/K)) b) =
        fixedFieldAbelianizedTransfer K (SeparableClosure K) S T.field T.below b := by
  intro S F₀ E hTB hTnormal hTfinite aF₀E hKF₀E b
  have hF₀ : Module.finrank K F₀ = 1 :=
    (finiteGaloisBaseFixedFieldEquiv K).toLinearEquiv.finrank_eq.symm.trans
      (Module.finrank_self K)
  let e₀ : Gal(E/F₀) ≃* Gal(E/K) :=
    ClassFieldTheory.galoisRestrictScalarsEquivOfFinrankOne hF₀
  exact congrArg (fixedFieldAbelianizedTransfer K (SeparableClosure K) S T.field T.below)
    (e₀.abelianizationCongr.symm_apply_apply b)

end NativeTransfer

end FunctionField
