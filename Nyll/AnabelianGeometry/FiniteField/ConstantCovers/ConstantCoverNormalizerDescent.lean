/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverNormalizationDecomposition
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Descending the actual geometric normalizer from finite constants

The original finite constant cover contains the entire original geometric
kernel. Its actual first-quotient inclusion pulls the original stabilizer
back to the stabilizer of the transported original normalization point.
Thus a geometric normalizer equality over finite constants descends to
the original point, without an arithmetic-surjectivity hypothesis for
that original closed point.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField.ArithmeticSection

attribute [local instance] genericCompositeQuasiCompact genericCompositeQuasiSeparated

private theorem normalizer_subgroupOf_eq_of_comap
    {P Q : Type*} [Group P] [Group Q]
    (A D : Subgroup P) (f : Q →* P) (hA : A ≤ f.range)
    (hlocal : (Subgroup.normalizer (D.comap f)).subgroupOf (A.comap f) =
      (D.comap f).subgroupOf (A.comap f)) :
    (Subgroup.normalizer D).subgroupOf A = D.subgroupOf A := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := hA x.property
    have hyA : y ∈ A.comap f :=
      (congrArg (fun z : P => z ∈ A) hy).mpr x.property
    have hynorm : y ∈ Subgroup.normalizer (D.comap f) := by
      apply Subgroup.mem_normalizer_iff.mpr
      intro q
      have h : f q ∈ D ↔ (x : P) * f q * (x : P)⁻¹ ∈ D :=
        Subgroup.mem_normalizer_iff.mp hx (f q)
      have hvalue : f q ∈ D ↔ f y * f q * (f y)⁻¹ ∈ D :=
        (congrArg (fun z : P => f q ∈ D ↔ z * f q * z⁻¹ ∈ D) hy).mpr h
      simpa only [Subgroup.mem_comap, map_mul, map_inv] using hvalue
    have hyD : y ∈ D.comap f :=
      (congrArg (fun H : Subgroup (A.comap f) => (⟨y, hyA⟩ : A.comap f) ∈ H)
        hlocal).mp hynorm
    exact (congrArg (fun z : P => z ∈ D) hy).mp hyD
  · intro hx
    exact D.le_normalizer hx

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
local notation "W" => CategoryTheory.Functor.obj (pullback (j ≫ c)) (originalConstantFieldCover k E)
local notation "fE" => Limits.pullback.fst
  (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j ≫ c)
local notation "jE" => constantBaseChangeOpen k E c j

include G hfix a ha in
omit [IsIntegral C] [IsNormalIntegral C] [GeometricallyConnected c] in
/-- Normalizer separation on the actual finite constant cover descends to
the original closed point. The same full decomposition subgroup and the
same geometric kernel are compared through the native constant inclusion. -/
theorem firstCover_geometric_normalizer_eq_of_constantCover
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization) :
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    let _ : MulAction (ArithmeticFirstQuotient πE.toMonoidHom.ker)
        (FirstCoverNormalizationPoint jE Ω πE) :=
      firstCoverNormalizationPointAction (U := (W).left) jE Ω πE
    let DE := MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker)
      (firstCoverNormalizationPointMk jE Ω πE
        ((constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom z))
    let D := MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
      (firstCoverNormalizationPointMk j Ω π z)
    (Subgroup.normalizer DE).subgroupOf (arithmeticFirstProjection πE).toMonoidHom.ker =
        DE.subgroupOf (arithmeticFirstProjection πE).toMonoidHom.ker →
      (Subgroup.normalizer D).subgroupOf (arithmeticFirstProjection π).toMonoidHom.ker =
        D.subgroupOf (arithmeticFirstProjection π).toMonoidHom.ker := by
  intro instFL instLΩ towerFLΩ instSep πE pointAction DE D hnormal
  let φ := constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
  let H := arithmeticPreimage (arithmeticFirstProjection π) G
  let ι := H.toSubgroup.subtype.comp φ.toMonoidHom
  let A := (arithmeticFirstProjection π).toMonoidHom.ker
  let AE := (arithmeticFirstProjection πE).toMonoidHom.ker
  have hA : A ≤ ι.range := by
    intro x hx
    have hxH : x ∈ H := by
      change arithmeticFirstProjection π x ∈ G
      rw [show arithmeticFirstProjection π x = 1 from hx]
      exact G.one_mem
    refine ⟨φ.symm ⟨x, hxH⟩, ?_⟩
    exact congrArg Subtype.val (φ.apply_symm_apply ⟨x, hxH⟩)
  have hAE : AE = A.comap ι := by
    ext x
    have hmark := constantCoverGenericFirstQuotientEquiv_arithmetic
      k κ Ω (j ≫ c) E G hfix a ha x
    change a (restrictedArithmetic (arithmeticFirstProjection π) G (φ x)) =
      arithmeticFirstProjection πE x at hmark
    constructor
    · intro hx
      have hlabel : restrictedArithmetic (arithmeticFirstProjection π) G (φ x) = 1 :=
        a.injective ((hmark.trans hx).trans a.map_one.symm)
      exact congrArg Subtype.val hlabel
    · intro hx
      have hlabel : restrictedArithmetic (arithmeticFirstProjection π) G (φ x) = 1 :=
        Subtype.ext hx
      exact hmark.symm.trans ((congrArg a hlabel).trans a.map_one)
  have hD : DE = D.comap ι :=
    constantCoverFirstNormalizationPoint_stabilizer k κ Ω c j E G hfix a ha z
  apply normalizer_subgroupOf_eq_of_comap A D ι hA
  rw [← hD, ← hAE]
  exact hnormal

end AnabelianGeometry.FiniteField.ArithmeticSection
