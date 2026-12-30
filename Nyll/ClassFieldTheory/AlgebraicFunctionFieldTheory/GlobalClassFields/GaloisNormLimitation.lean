/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.FiniteRestriction
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.FiniteSymbol
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteExtensionCurve
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.Extension.NormTower
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.ClassGroup.FiniteExtensionIntermediate
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.Extension.NormAlgEquiv
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup

/-!
# Norm limitation for an actual finite Galois extension

Restriction from the full Galois group to the fixed field of its commutator
induces an isomorphism on abelianizations. Finite reciprocity and its actual
norm kernel therefore identify the two idele-class norm images.
-/

@[expose] public section

universe u v w x

noncomputable section

namespace FunctionField

open scoped IsMulCommutative

variable (k : Type u) (K : Type v) (L : Type w) [Field k] [Finite k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    [FiniteDimensional K L] [IsGalois K L]
    [AlgebraicCurve.HasPrincipalDivisors k K] [AlgebraicCurve.HasPrincipalDivisors k L]

/-- Passing from a finite Galois extension to its actual maximal abelian
subfield preserves the full idele-class norm image. -/
theorem finiteGalois_norm_range_eq_commutatorFixedField :
    let A : IntermediateField K L := IntermediateField.fixedField (commutator Gal(L/K))
    have _ : IsGalois K A :=
      IsGalois.of_fixedField_normal_subgroup (commutator Gal(L/K))
    have _ : AlgebraicCurve.HasPrincipalDivisors k A :=
      (ClassFieldTheory.FunctionField.finiteExtension_isCurveOver k K A).toHasPrincipalDivisors
    (IdeleClassGroup.norm (k := k) (K := K) (L := L)).range =
      (IdeleClassGroup.norm (k := k) (K := K) (L := A)).range := by
  intro A hAgal hAprincipal
  let e : Group.Abelianization Gal(L/K) ≃* Gal(A/K) :=
    IsGalois.normalAutEquivQuotient (commutator Gal(L/K))
  have hcomm : IsMulCommutative Gal(A/K) :=
    e.surjective.isMulCommutative
  let r : Gal(L/K) →* Gal(A/K) := AlgEquiv.restrictNormalHom A
  have hmap (z : Group.Abelianization Gal(L/K)) :
      Group.Abelianization.map r z = Group.Abelianization.of (e z) := by
    refine QuotientGroup.induction_on z ?_
    intro σ
    change Group.Abelianization.map r (Group.Abelianization.of σ) =
      Group.Abelianization.of (e (Group.Abelianization.of σ))
    rw [Group.Abelianization.map_of]
    apply congrArg Group.Abelianization.of
    exact (IsGalois.normalAutEquivQuotient_apply (commutator Gal(L/K)) σ).symm
  have hinjective : Function.Injective (Group.Abelianization.map r) := by
    intro x y hxy
    apply e.injective
    apply (Group.Abelianization.equivOfComm (H := Gal(A/K))).injective
    exact (hmap x).symm.trans (hxy.trans (hmap y))
  apply Subgroup.ext
  intro c
  rw [← finiteArtin_eq_one_iff_mem_norm k K L c,
    ← finiteArtin_eq_one_iff_mem_norm k K A c]
  have hrestriction := finiteArtin_restrictNormal k K A L c
  constructor
  · intro hc
    rw [← hrestriction, hc, map_one]
  · intro hc
    apply hinjective
    exact hrestriction.trans (hc.trans (map_one (Group.Abelianization.map r)).symm)

private theorem exists_abelian_norm_eq_of_embedding
    (Ω : Type x) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (ι : L →ₐ[K] Ω) :
    ∃ B : FiniteGaloisIntermediateField K Ω,
      IsAbelianGalois K B ∧
        (have _ : AlgebraicCurve.HasPrincipalDivisors k B :=
          (ClassFieldTheory.FunctionField.finiteExtension_isCurveOver k K B).toHasPrincipalDivisors
        (IdeleClassGroup.norm (k := k) (K := K) (L := B)).range =
          (IdeleClassGroup.norm (k := k) (K := K) (L := L)).range) := by
  let A : IntermediateField K L := IntermediateField.fixedField (commutator Gal(L/K))
  have hAgal : IsGalois K A :=
    IsGalois.of_fixedField_normal_subgroup (commutator Gal(L/K))
  let e : Group.Abelianization Gal(L/K) ≃* Gal(A/K) :=
    IsGalois.normalAutEquivQuotient (commutator Gal(L/K))
  have hcomm : IsMulCommutative Gal(A/K) :=
    e.surjective.isMulCommutative
  have hAabelian : IsAbelianGalois K A :=
    { toIsGalois := hAgal, toIsMulCommutative := hcomm }
  have hAprincipal : AlgebraicCurve.HasPrincipalDivisors k A :=
    (ClassFieldTheory.FunctionField.finiteExtension_isCurveOver k K A).toHasPrincipalDivisors
  let B : IntermediateField K Ω := A.map ι
  let φ : A ≃ₐ[K] B := A.equivMap ι
  have hBfinite : FiniteDimensional K B := φ.toLinearEquiv.finiteDimensional
  have hBabelian : IsAbelianGalois K B := IsAbelianGalois.of_algHom φ.symm.toAlgHom
  let Bf : FiniteGaloisIntermediateField K Ω := { toIntermediateField := B }
  refine ⟨Bf, hBabelian, ?_⟩
  intro hBprincipal
  exact (IdeleClassGroup.norm_range_eq_of_algEquiv (k := k) φ).symm.trans
    (finiteGalois_norm_range_eq_commutatorFixedField k K L).symm

/-- Every finite subextension of the fixed Galois overfield admits an actual
finite abelian subextension in the same overfield whose norm image is smaller.
The field is the embedded commutator fixed field of the finite normal closure. -/
theorem exists_finiteAbelian_norm_le
    (Ω : Type x) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    [IsGalois K Ω] (E : IntermediateField K Ω) [FiniteDimensional K E] :
    have _ : AlgebraicCurve.HasPrincipalDivisors k E :=
      (ClassFieldTheory.FunctionField.finiteExtension_isCurveOver k K E).toHasPrincipalDivisors
    ∃ A : FiniteGaloisIntermediateField K Ω,
      IsAbelianGalois K A ∧
        (have _ : AlgebraicCurve.HasPrincipalDivisors k A :=
          (ClassFieldTheory.FunctionField.finiteExtension_isCurveOver k K A).toHasPrincipalDivisors
        (IdeleClassGroup.norm (k := k) (K := K) (L := A)).range ≤
          (IdeleClassGroup.norm (k := k) (K := K) (L := E)).range) := by
  intro hEprincipal
  let M := IdeleClassGroup.FiniteExtensionLimit.normalClosureStage E
  have hEM : E ≤ M.toIntermediateField := IntermediateField.le_normalClosure E
  let : Algebra E M := (IntermediateField.inclusion hEM).toRingHom.toAlgebra
  have : IsScalarTower K E M := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  have : IsScalarTower k E M := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  have : FiniteDimensional E M := FiniteDimensional.right K E M
  have : IsGalois E M := IsGalois.tower_top_of_isGalois K E M
  have hMprincipal : AlgebraicCurve.HasPrincipalDivisors k M :=
    (ClassFieldTheory.FunctionField.finiteExtension_isCurveOver k K M).toHasPrincipalDivisors
  obtain ⟨A, hA, heq⟩ :=
    exists_abelian_norm_eq_of_embedding k K M Ω M.toIntermediateField.val
  refine ⟨A, hA, ?_⟩
  intro hAprincipal
  refine le_trans (le_of_eq heq) ?_
  rintro c ⟨d, rfl⟩
  exact ⟨IdeleClassGroup.norm (k := k) (K := E) (L := M) d,
    IdeleClassGroup.norm_trans (k := k) (K := K) (L := E) (M := M) d⟩

end FunctionField
