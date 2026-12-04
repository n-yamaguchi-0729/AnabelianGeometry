module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedConstantCoverRay

/-! # Rational points of marked constant covers -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u

section OriginalMarkedNativeRationalPoints

open AlgebraicCurve LocalClassFieldTheory AnabelianGeometry.FiniteField

open ProCGroups.Abelian.MixedAbelianProSigma

attribute [local instance]
  AlgebraicGeometry.FiniteEtale.genericPoint_isDominant Inertia.smoothOpenCurve
  nativeConstantCoverCompactification_smoothOfRelativeDimension

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {X₁ U₁ X₂ U₂ : Scheme.{u}}
  [IsIntegral X₁] [IsNormalIntegral X₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsLocallyNoetherian U₁] [QuasiSeparatedSpace U₁]
  [IsIntegral X₂] [IsNormalIntegral X₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  [IsLocallyNoetherian U₂] [QuasiSeparatedSpace U₂]
  (c₁ : X₁ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₁] [IsProper c₁]
  [GeometricallyConnected c₁]
  (c₂ : X₂ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₂] [IsProper c₂]
  [GeometricallyConnected c₂]
  (j₁ : U₁ ⟶ X₁) [IsOpenImmersion j₁] [GeometricallyConnected (j₁ ≫ c₁)]
  (j₂ : U₂ ⟶ X₂) [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]
  (Ω₁ Ω₂ : Type u) [Field Ω₁] [Field Ω₂]
  [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁] [IsSepClosed Ω₁]
  [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂] [IsSepClosed Ω₂]

local notation "π₁" => tameArithmeticProjection k κ c₁ j₁ (U₁.genericExtensionMorphism Ω₁)

local notation "π₂" => tameArithmeticProjection k κ c₂ j₂ (U₂.genericExtensionMorphism Ω₂)

omit [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂] in
/-- The original marked mixed map determines the actual rational-point
bijection at every finite constant stage. The original curves supply all
field presentations and boundary degrees; the Frobenius equation uses the
same marked map throughout, including at the degree-one constant stage. -/
theorem existsUnique_original_constantCoverRayRationalPointEquiv
    (sigma : Set ℕ) (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hr₁ : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c₁ j₁))
    (hr₂ : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c₂ j₂))
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a) :
    ∀ (E : IntermediateField k κ) [FiniteDimensional k E],
      have _ : Finite E := Module.finite_of_finite k
      have _ : IsAlgClosure E κ :=
        ⟨IsAlgClosure.isAlgClosed k, Algebra.IsAlgebraic.tower_top (K := k) E⟩
      have _ : IsSepClosure E κ :=
        ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
      have _ : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
        constantField_specMap_isFiniteEtale k E
      let WE₁ := (pullback (j₁ ≫ c₁)).obj (originalConstantFieldCover k E)
      let WE₂ := (pullback (j₂ ≫ c₂)).obj (originalConstantFieldCover k E)
      let cE₁ := constantBaseChangeCompactificationStructure k E c₁
      let cE₂ := constantBaseChangeCompactificationStructure k E c₂
      let jE₁ := constantBaseChangeOpen k E c₁ j₁
      let jE₂ := constantBaseChangeOpen k E c₂ j₂
      let _ : Algebra E WE₁.left.functionField :=
        (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
      let _ : Algebra E WE₂.left.functionField :=
        (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
      let pE₁ := WE₁.left.fromSpecStalk (genericPoint WE₁.left)
      let pE₂ := WE₂.left.fromSpecStalk (genericPoint WE₂.left)
      have hpE₁ : pE₁ ≫ (jE₁ ≫ cE₁) =
          Spec.map (CommRingCat.ofHom (algebraMap E WE₁.left.functionField)) :=
        fromSpecStalk_genericPoint_comp_base (jE₁ ≫ cE₁)
      have hpE₂ : pE₂ ≫ (jE₂ ≫ cE₂) =
          Spec.map (CommRingCat.ofHom (algebraMap E WE₂.left.functionField)) :=
        fromSpecStalk_genericPoint_comp_base (jE₂ ≫ cE₂)
      let A₁ := CurveModel.genericFieldSourceRatFuncAlgebra (jE₁ ≫ cE₁) pE₁ hpE₁
      let A₂ := CurveModel.genericFieldSourceRatFuncAlgebra (jE₂ ≫ cE₂) pE₂ hpE₂
      let _ : Algebra (RatFunc E) WE₁.left.functionField := A₁.val
      let _ : Algebra (RatFunc E) WE₂.left.functionField := A₂.val
      have _ : IsScalarTower E (RatFunc E) WE₁.left.functionField := A₁.property.1
      have _ : IsScalarTower E (RatFunc E) WE₂.left.functionField := A₂.property.1
      have _ : FunctionField E WE₁.left.functionField := A₁.property.2.1
      have _ : FunctionField E WE₂.left.functionField := A₂.property.2.1
      have _ : HasPrincipalDivisors E WE₁.left.functionField :=
        CurveModel.genericFieldSource_hasPrincipalDivisors (jE₁ ≫ cE₁) pE₁ hpE₁
      have _ : HasPrincipalDivisors E WE₂.left.functionField :=
        CurveModel.genericFieldSource_hasPrincipalDivisors (jE₂ ≫ cE₂) pE₂ hpE₂
      ∃! e : {P : Spec (.of E) ⟶ WE₁.left // P ≫ (jE₁ ≫ cE₁) = 𝟙 _} ≃
          {Q : Spec (.of E) ⟶ WE₂.left // Q ≫ (jE₂ ≫ cE₂) = 𝟙 _},
        ∀ P, rationalPointRayFrobenius cE₂ jE₂ (e P) =
          constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
            (rationalPointRayFrobenius cE₁ jE₁ P) := by
  intro E finiteConstants finiteE closureE separableE etaleE
    WE₁ WE₂ cE₁ cE₂ jE₁ jE₂ coefficient₁ coefficient₂ pE₁ pE₂ hpE₁ hpE₂ A₁ A₂
    rational₁ rational₂ tower₁ tower₂ functionField₁ functionField₂ principal₁ principal₂
  obtain ⟨ℓ, hℓ, hℓprime, hℓunit⟩ := hprime
  have : Fact ℓ.Prime := ⟨hℓprime⟩
  have hℓp : ℓ ≠ ringChar k := by
    intro h
    apply hℓunit.ne_zero
    exact (congrArg (fun n : ℕ => (n : k)) h).trans (CharP.cast_eq_zero k (ringChar k))
  exact existsUnique_constantCoverRayRationalPointEquiv
    k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ hr₁ hr₂ ℓ (ringChar k) hℓ hℓp

end OriginalMarkedNativeRationalPoints

end EtaleFundamentalGroups.Tame
