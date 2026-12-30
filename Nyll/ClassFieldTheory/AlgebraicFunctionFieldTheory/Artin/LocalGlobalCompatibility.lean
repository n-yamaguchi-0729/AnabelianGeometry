/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.FiniteAbelianCompositum
public import Nyll.ClassFieldTheory.Algebra.NormalEmbeddingRange
public import Mathlib.FieldTheory.Galois.Abelian
public import Nyll.AlgebraicCurves.Places.Restriction.RestrictEq
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.FiniteRestriction
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.LocalConstantGeneratedCompatibility
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.LocalGlobalFactor
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.LocalGlobalFactorRestriction
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.LocalRestriction
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.LocalSymbol
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantDecompositionAuxiliaryField
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantExtensionGalois
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantGaloisRestriction
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.Curve
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteExtensionCurve
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FiniteGaloisRealization

import Nyll.AlgebraicCurves.Places.Restriction.RestrictionComposition

/-!
# Local and global reciprocity for finite abelian function-field extensions

Cyclic fixed fields and constructed constant extensions reduce the comparison
to the proved constant-generated case and the actual norm compatibility.
-/

@[expose] public section

universe u v w x

noncomputable section

open AlgebraicCurve
open scoped AlgebraicCurve.Place
open AlgebraicCurves.Places.Proofs.Place_sum_ramificationIndex_mul_inertiaDeg_exchange.BifibreW2

namespace FunctionField

private theorem fixedField_adjoin_restrictScalars
    {K : Type u} {J : Type v} {Ω : Type w} {C : Type x}
    [Field K] [Field J] [Field Ω] [Field C]
    [Algebra K J] [Algebra K Ω] [Algebra J Ω] [IsScalarTower K J Ω]
    (E : IntermediateField J Ω) [Algebra C E]
    (τ : Gal(E/K))
    (hgen : IntermediateField.adjoin (IntermediateField.fixedField (Subgroup.zpowers τ))
      (Set.range (algebraMap C E)) = ⊤) :
    let EI : IntermediateField K Ω := E.restrictScalars K
    let _ : Algebra C EI := (inferInstance : Algebra C E)
    IntermediateField.adjoin
      (IntermediateField.fixedField (F := K) (E := EI)
        (Subgroup.zpowers (G := Gal(EI/K)) τ))
      (Set.range (algebraMap C EI)) = ⊤ := by
  exact hgen

private theorem localGlobalArtinFactor_restrictScalars_view
    {k : Type u} {K : Type v} {J : Type w} {Ω : Type x}
    [Field k] [Finite k] [Field K] [Field J] [Field Ω]
    [Algebra k K] [Algebra k J] [Algebra k Ω]
    [Algebra K J] [Algebra K Ω] [Algebra J Ω]
    [IsScalarTower k K J] [IsScalarTower k K Ω] [IsScalarTower k J Ω]
    [IsScalarTower K J Ω]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    (E : IntermediateField J Ω) [IsScalarTower k K E]
    [FiniteDimensional K E] [IsAbelianGalois K E]
    [HasPrincipalDivisors k K] [HasPrincipalDivisors k E]
    (W : Place k E) :
    let EI : IntermediateField K Ω := E.restrictScalars K
    let _ : Algebra k EI := IntermediateField.algebra' EI
    have _ : IsScalarTower k K EI := IntermediateField.isScalarTower EI
    have _ : FiniteDimensional K EI := (inferInstance : FiniteDimensional K E)
    have _ : IsAbelianGalois K EI := (inferInstance : IsAbelianGalois K E)
    have _ : HasPrincipalDivisors k EI := (inferInstance : HasPrincipalDivisors k E)
    let WI : Place k EI := W
    localGlobalArtinFactor (K := K) WI =
      localGlobalArtinFactor (K := K) W := by
  rfl

section EmbeddedExtension

variable (k : Type u) (K : Type v) [Field k] [Finite k] [Field K]
    [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K] [Algebra k (SeparableClosure K)]
    [IsScalarTower k K (SeparableClosure K)]
    (L : FiniteGaloisIntermediateField K (SeparableClosure K))
    [IsAbelianGalois K L] [HasPrincipalDivisors k K] [HasPrincipalDivisors k L]

omit [IsAbelianGalois K L] [HasPrincipalDivisors k L] in
private theorem localGlobalArtinFactor_auxiliary_restrictScalars
    [Algebra (RatFunc k) (SeparableClosure K)]
    [IsScalarTower (RatFunc k) K (SeparableClosure K)]
    [IsScalarTower k (RatFunc k) (SeparableClosure K)]
    [IsScalarTower k L (SeparableClosure K)]
    (C : Type w) [Field C] [Algebra k C] [FiniteDimensional k C]
    (E : FiniteGaloisIntermediateField L (SeparableClosure K))
    [IsScalarTower k K E] [FiniteDimensional K E] [IsAbelianGalois K E]
    [Algebra C E] [IsScalarTower k C E] [HasPrincipalDivisors k E]
    (W : Place k E) (τ : IdeleGroup.decompositionGroup (K := K) W)
    (hgen : IntermediateField.adjoin (IntermediateField.fixedField (Subgroup.zpowers τ.val))
      (Set.range (algebraMap C E)) = ⊤) :
    localGlobalArtinFactor W τ = τ.val := by
  let EI : IntermediateField K (SeparableClosure K) := E.toIntermediateField.restrictScalars K
  have hEI : FiniteDimensional K EI := (inferInstance : FiniteDimensional K E)
  have hEIabelian : IsAbelianGalois K EI := (inferInstance : IsAbelianGalois K E)
  let aCEI : Algebra C EI := (inferInstance : Algebra C E)
  have hkCEI : IsScalarTower k C EI := (inferInstance : IsScalarTower k C E)
  have hEIprincipal : HasPrincipalDivisors k EI := (inferInstance : HasPrincipalDivisors k E)
  let WI : Place k EI := W
  let τI : IdeleGroup.decompositionGroup (K := K) WI := τ
  have hgenI := fixedField_adjoin_restrictScalars E.toIntermediateField τ.val hgen
  have hvalue := localGlobalArtinFactor_cyclicFixedField
    (k := k) (K := K) (C := C) EI WI τI hgenI
  have hview : localGlobalArtinFactor (K := K) WI = localGlobalArtinFactor (K := K) W :=
    localGlobalArtinFactor_restrictScalars_view
      (k := k) (K := K) (J := L) E.toIntermediateField W
  have hview_apply := DFunLike.congr_fun hview τI
  exact hview_apply.symm.trans hvalue

private theorem localGlobalArtinFactor_auxiliary_descent
    [Algebra (RatFunc k) (SeparableClosure K)]
    [IsScalarTower (RatFunc k) K (SeparableClosure K)]
    [IsScalarTower k (RatFunc k) (SeparableClosure K)]
    [IsScalarTower k L (SeparableClosure K)]
    (C : Type w) [Field C] [Algebra k C] [FiniteDimensional k C]
    (E : FiniteGaloisIntermediateField L (SeparableClosure K))
    [IsScalarTower k K E] [FiniteDimensional K E] [IsAbelianGalois K E]
    [Algebra C E] [IsScalarTower k C E] [HasPrincipalDivisors k E]
    (W : Place k E) (τ : IdeleGroup.decompositionGroup (K := K) W)
    (hgen : IntermediateField.adjoin (IntermediateField.fixedField (Subgroup.zpowers τ.val))
      (Set.range (algebraMap C E)) = ⊤)
    (w : Place k L) (σ : IdeleGroup.decompositionGroup (K := K) w)
    (hW : W.restrict L = w) (hτ : AlgEquiv.restrictNormalHom L τ.val = σ.val) :
    localGlobalArtinFactor w σ = σ.val := by
  subst w
  have hvalue := localGlobalArtinFactor_auxiliary_restrictScalars k K L C E W τ hgen
  exact (localGlobalArtinFactor_restrictNormal W τ σ hτ).trans
    ((congrArg (AlgEquiv.restrictNormalHom L) hvalue).trans hτ)

/-- The local-global comparison for an actual embedded finite abelian extension. -/
theorem localArtin_eq_abelianFiniteArtin_placeIdele_of_intermediateField
    (w : Place k L) (x : (w.restrict K).adicCompletionˣ) :
    localArtin (K := K) w x = abelianFiniteArtin k K L
      (IdeleClassGroup.mk (k := k) (K := K) (IdeleGroup.placeIdele (w.restrict K) x)) := by
  have hfactor : localGlobalArtinFactor w =
      (IdeleGroup.decompositionGroup (K := K) w).subtype := by
    apply MonoidHom.ext
    intro σ
    obtain ⟨n, hn, haux⟩ :=
      exists_constantDecomposition_auxiliaryField k K (SeparableClosure K) L w σ
    -- Keep the exact structures, constant field, extension, and embedding supplied
    -- by the constructed witness. Rebuilding them introduces competing action paths.
    extract_lets (config := { descend := false, merge := false })
      aRL hRKL hkRL hLfield hkLΩ hLft hAfinite hkAΩ C hCfinite E hkKE hKEfinite iC at haux
    obtain ⟨W, τ, hW, hτ, hgen⟩ := haux
    have hKEabelian : IsAbelianGalois K E := isAbelianGalois_constantExtension_over_base L C
    let aRΩ : Algebra (RatFunc k) (SeparableClosure K) :=
      ((algebraMap K (SeparableClosure K)).comp (algebraMap (RatFunc k) K)).toAlgebra
    have hRKΩ : IsScalarTower (RatFunc k) K (SeparableClosure K) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hkRΩ : IsScalarTower k (RatFunc k) (SeparableClosure K) :=
      IsScalarTower.to₁₂₄ k (RatFunc k) K (SeparableClosure K)
    have hEprincipal : HasPrincipalDivisors k E :=
      (ClassFieldTheory.FunctionField.finiteExtension_isCurveOver k K E).toHasPrincipalDivisors
    let aCE : Algebra C E := constantAlgebra (K := L) C
    let sCE : SMul C E := aCE.toSMul
    have hkCE : IsScalarTower k C E := constantScalarTower (K := L) C
    exact localGlobalArtinFactor_auxiliary_descent k K L C E W τ hgen w σ hW hτ
  have h := localGlobalArtinFactor_apply_localDecompositionArtin w x
  rw [hfactor] at h
  exact h


end EmbeddedExtension

section ArbitraryExtension

variable (k : Type u) (K : Type v) (L : Type w) [Field k] [Finite k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [HasPrincipalDivisors k K] [HasPrincipalDivisors k L]

/-- The actual local arithmetic Artin map is the restriction of the native
finite global Artin map to the corresponding one-place idele. -/
theorem localArtin_eq_abelianFiniteArtin_placeIdele
    (w : Place k L) (x : (w.restrict K).adicCompletionˣ) :
    localArtin (K := K) w x = abelianFiniteArtin k K L
      (IdeleClassGroup.mk (k := k) (K := K) (IdeleGroup.placeIdele (w.restrict K) x)) := by
  let Ω := SeparableClosure K
  let akΩ : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
  have hkKΩ : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let M : FiniteGaloisIntermediateField K Ω :=
    (AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L).finiteGaloisFieldRange
  let e : L ≃ₐ[K] M := AlgebraicNumberTheory.finiteGaloisFieldRangeEquiv K L
  have hKMabelian : IsAbelianGalois K M := IsAbelianGalois.of_algHom e.symm.toAlgHom
  have hMprincipal : HasPrincipalDivisors k M :=
    (ClassFieldTheory.FunctionField.finiteExtension_isCurveOver k K M).toHasPrincipalDivisors
  let aLM : Algebra L M := e.toRingHom.toAlgebra
  have hKLM : IsScalarTower K L M := IsScalarTower.of_algHom e.toAlgHom
  have hkLM : IsScalarTower k L M := IsScalarTower.to₁₃₄ k K L M
  have hLMfinite : FiniteDimensional L M := FiniteDimensional.right K L M
  have hLMgal : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  obtain ⟨u, hu⟩ := Place.exists_restrict_eq (M := M) w
  subst w
  have hbase : (u.restrict L).restrict K = u.restrict K :=
    Place.restrict_restrict_eq_restrict (F := K) (E := L) u
  have lift (v v' : Place k K) (h : v = v') (z : v.adicCompletionˣ) :
      ∃ z' : v'.adicCompletionˣ, z = (h.symm ▸ z' : v.adicCompletionˣ) ∧
        IdeleGroup.placeIdele v' z' = IdeleGroup.placeIdele v z := by
    subst v'
    exact ⟨z, rfl, rfl⟩
  obtain ⟨x', rfl, hplace⟩ := lift _ _ hbase x
  have hlocal := localArtin_restrictNormal (K := K) (L := L) u x'
  have hM := localArtin_eq_abelianFiniteArtin_placeIdele_of_intermediateField k K M u x'
  rw [hplace] at hM
  exact hlocal.symm.trans ((congrArg (AlgEquiv.restrictNormalHom L) hM).trans
    (abelianFiniteArtin_restrictNormal k K L M _))

end ArbitraryExtension

end FunctionField
