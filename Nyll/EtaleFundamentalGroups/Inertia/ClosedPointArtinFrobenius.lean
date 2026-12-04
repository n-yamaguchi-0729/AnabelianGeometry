/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointResidueDecomposition
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldPointArithmeticFrobeniusDegree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.ArithmeticConstantScaling
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.DecompositionFrobeniusComparison
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.Curve
public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantExtension
public import Nyll.GaloisCohomology.FieldTheory.FiniteAlgebraicConstants
public import Nyll.GaloisCohomology.ProfiniteIntegers.ProfiniteInteger

/-!
# The original closed-point Frobenius is the original ray Artin value

The actual point map supplies an element of the same normalization
decomposition group. Its arithmetic label computes its degree over the
original finite base. The existing constant-field scaling and the actual
place residue degree then compute its degree over the full constant field.
The local decomposition comparison identifies its original ray projection.
No decomposition membership or degree comparison is an additional input.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve TopologicalSpace LocalClassFieldTheory ClassFormation

namespace EtaleFundamentalGroups.Inertia

universe u

attribute [local instance] FunctionField.placeAmbientAlgebra FunctionField.placeAmbientTower

variable {k : Type u} [Field k] [Finite k]
  {X : Scheme.{u}} [IsIntegral X]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]

/-- At the actual closed point, its arithmetic Frobenius and the original
order-one local Artin class have a common original decomposition representative.
The calculation includes the full-constant-field normalization of degree. -/
theorem exists_closedPoint_frobenius_decomposition_ray (x : closedPoints X) :
    let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    ∀ [Algebra (RatFunc k) X.functionField]
      [IsScalarTower k (RatFunc k) X.functionField]
      [FunctionField k X.functionField] [HasPrincipalDivisors k X.functionField]
      (m : Modulus k X.functionField) (hv : m (closedPointPlace c x) = 0),
    let v := closedPointPlace c x
    let Ω := SeparableClosure X.functionField
    let : Finite v.ResidueField := FunctionField.finite_residueField k X.functionField v
    let : Fintype v.ResidueField := Fintype.ofFinite v.ResidueField
    ∀ (κ : Type u) [Field κ] [Algebra v.ResidueField κ]
      [IsSepClosure v.ResidueField κ] [IsSepClosed κ]
      (Q : Ideal (integralClosure v.toValuationSubring Ω)) [Q.IsMaximal],
    ∃ t : fiber (ξ v.ResidueField κ ≫ closedPointPlaceResiduePoint c x) ≅
        fiber (X.genericExtensionMorphism Ω),
      ∃ d : (normalizationDecompositionGroup v.toValuationSubring X.functionField Ω Q).carrier,
        repointedFieldPointGaloisHom v.ResidueField κ
            (closedPointPlaceResiduePoint c x) (X.genericExtensionMorphism Ω) t
            (FiniteField.frobeniusAlgEquivOfAlgebraic v.ResidueField κ) =
          fieldSourceAbsoluteGaloisHom X.functionField Ω
            (X.fromSpecStalk (genericPoint X)) d.val ∧
        QuotientGroup.mk' (FunctionField.RayClass.artinRaySubgroup m)
            (localAbsoluteAbelianizationQuotientMap X.functionField d.val) =
          FunctionField.RayClass.arithmeticRayFrobenius m v hv := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors m hv
    v Ω finiteResidue fintypeResidue κ fieldκ residueAlgebra residueClosure closedκ Q maximalQ
  let F := X.functionField
  let E := v.ResidueField
  let p := X.fromSpecStalk (genericPoint X)
  let _ : Fintype k := Fintype.ofFinite k
  have : IsCurveOver k F := FunctionField.isCurveOver k F
  have : FiniteDimensional k E := IsCurveOver.finite_residueField v
  let : Algebra k κ := ((algebraMap E κ).comp (algebraMap k E)).toAlgebra
  have : IsScalarTower k E κ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsAlgebraic k κ := Algebra.IsAlgebraic.trans k E κ
  have : IsSepClosure k κ := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed (R := E) (K := κ)
  let : Algebra k Ω := ((algebraMap F Ω).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hbase : (ξ F Ω ≫ p) ≫ c = ξ k Ω := by
    rw [Category.assoc, fromSpecStalk_genericPoint_comp_base, ← Spec.map_comp]
    exact congrArg (fun f : k →+* Ω => Spec.map (CommRingCat.ofHom f))
      (IsScalarTower.algebraMap_eq k F Ω).symm
  obtain ⟨t, ht⟩ := exists_closedPoint_fiberIso_normalizationDecomposition c x κ Q
  obtain ⟨d, hd⟩ := ht (FiniteField.frobeniusAlgEquivOfAlgebraic E κ)
  have hmark : FunctionField.absoluteConstantDegree k F Ω d.val =
      Multiplicative.ofAdd (v.deg : ZHat) := by
    have hfrob := repointedFieldPointGaloisHom_frobenius_degree k E κ c
      (closedPointPlaceResiduePoint c x) (closedPointPlaceResiduePoint_comp_base c x)
      (X.genericExtensionMorphism Ω) t
    have hgeneric := arithmeticDegree_fieldSource_eq_absoluteConstantDegree
      k F Ω c p κ hbase d.val
    change residueAbsoluteDegreeIn k κ
      (arithmeticFundamentalGroupHom k κ c (X.genericExtensionMorphism Ω)
        (fieldSourceAbsoluteGaloisHom F Ω p d.val)) =
      FunctionField.absoluteConstantDegree k F Ω d.val at hgeneric
    rw [hd] at hfrob
    exact hgeneric.symm.trans hfrob
  let C := algebraicClosure k F
  have : Algebra.EssFiniteType k F := FunctionField.essFiniteType k F
  have : Finite C := FieldTheory.finite_algebraicClosure_of_finite_base k F
  have hn : 0 < Module.finrank k C := Module.finrank_pos
  have hforget : (v.extendConstants C).forgetConstants (K := k) = v := Place.ext rfl
  have hplace : v.deg = Module.finrank k C * (v.extendConstants C).deg := by
    have h := Place.deg_forgetConstants (K := k) (K' := C) (v.extendConstants C)
    rw [hforget] at h
    exact h
  have hscale : Module.finrank k C •
        ((FunctionField.fullConstantDegreeData k F Ω).degree d.val).toAdd =
      (v.deg : ZHat) := by
    exact congrArg Multiplicative.toAdd
      ((FunctionField.absoluteConstantDegree_eq_fullConstantDegree_scaled k F Ω d.val).symm.trans
        hmark)
  have hdegree : FunctionField.absoluteAbelianDegree k F
        (localAbsoluteAbelianizationQuotientMap F d.val) =
      Multiplicative.ofAdd ((v.extendConstants C).deg : ZHat) := by
    change (FunctionField.fullConstantDegreeData k F Ω).degree d.val = _
    apply Multiplicative.ext
    apply zHatMulNat_injective hn
    change Module.finrank k C •
        ((FunctionField.fullConstantDegreeData k F Ω).degree d.val).toAdd =
      Module.finrank k C • ((v.extendConstants C).deg : ZHat)
    rw [hscale, hplace, Nat.cast_mul, nsmul_eq_mul]
  have : Q.LiesOver (IsLocalRing.maximalIdeal v.toValuationSubring) :=
    ⟨(IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under v.toValuationSubring Q)).symm⟩
  have hmem : localAbsoluteAbelianizationQuotientMap F d.val ∈
      FunctionField.placeAbsoluteDecomposition v Q := ⟨d, rfl⟩
  refine ⟨t, d, hd, ?_⟩
  exact FunctionField.RayClass.rayProjection_eq_arithmeticFrobenius_of_decomposition_of_degree
    m v hv Q (localAbsoluteAbelianizationQuotientMap F d.val) hmem hdegree

end EtaleFundamentalGroups.Inertia
