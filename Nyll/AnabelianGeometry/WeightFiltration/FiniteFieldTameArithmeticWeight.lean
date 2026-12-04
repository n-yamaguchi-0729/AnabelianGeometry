module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MixedArithmeticWeight
public import Nyll.AnabelianGeometry.WeightFiltration.TameArithmeticGeometricFrobenius
public import Nyll.AnabelianGeometry.WeightFiltration.TameArithmeticGeometricEvaluation

/-!
# Actual primary tame compactification weights over finite fields

The Frobenius action on the native arithmetic kernel detects the primary
compactification kernel by evaluation on the intrinsic Frobenius core.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.FiniteEtale
open AlgebraicCurve EtaleCohomology.Classical EtaleFundamentalGroups
open EtaleFundamentalGroups.Cohomology EtaleFundamentalGroups.Tame ProCGroups ProCGroups.Abelian
open TopologicalSpace

namespace AnabelianGeometry.WeightFiltration

section TameFrobenius

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ]
  {C U : Scheme} [IsIntegral C] [IsIntegral U]
  [CompactSpace U] [QuasiSeparatedSpace U]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ C) [IsOpenImmersion j]
  {Ω : Type} [Field Ω] [IsSepClosed Ω]
  [ConnectedSpace ↑(pullback (Spec.algebraMap k κ) (j ≫ c))]
  (xi : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k κ) (j ≫ c))

local notation "b" => Spec.algebraMap k κ
local notation "x₀" => xi ≫ pullback.snd b (j ≫ c)
local notation "πt" => tameArithmeticProjection k κ c j x₀

variable [Fintype k] [IsNormalIntegral U] [Algebra U.functionField Ω]
  [IsSepClosure U.functionField Ω]
  [Algebra k U.functionField] [Algebra k Ω] [IsScalarTower k U.functionField Ω]
  [Algebra κ Ω] [IsScalarTower k κ Ω]

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- In the original tame arithmetic kernel, the actual primary compactification
kernel is detected by its characters and a tame lift of the original Frobenius. -/
theorem finiteField_tameArithmetic_compactification_eq_one_iff_frobeniusCore
    [IsProper c] [GeometricallyIntegral c]
    [IsIntegral (pullback b (j ≫ c))] [CompactSpace ↑(pullback b (j ≫ c))]
    {F : Type} [Field F] [Algebra κ F] [Algebra.EssFiniteType κ F] [IsCurveOver κ F]
    [IsAlgClosed κ]
    (M : CurveModel κ F) (eC : M.C ≅ pullback c b)
    (heC : eC.hom ≫ pullback.snd c b = M.toBase)
    (i : pullback b (j ≫ c) ⟶ M.C) [IsOpenImmersion i] (hi : DenseRange i)
    (hproj : i ≫ eC.hom ≫ pullback.fst c b = pullback.snd b (j ≫ c) ≫ j)
    (hbase : i ≫ M.toBase = pullback.fst b (j ≫ c))
    (hX : x₀ = U.genericExtensionMorphism Ω)
    (hκ : xi ≫ pullback.fst b (j ≫ c) = Spec.algebraMap κ Ω)
    (p : ℕ+) [Fact (p : ℕ).Prime] (hp : IsUnit ((p : ℕ) : k)) :
    let D := (πt).toMonoidHom.ker
    let _moduleD := padicCharacterModule (p : ℕ) D
    ∃ g : π₁ᵗ(c, j, x₀), πt g = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ∧
      ∀ d : π₁ᵉᵗ(xi),
        AbelianProPQuotient.mk (p : ℕ) _ (fundamentalGroupHom i xi d) = 1 ↔
          ∀ χ ∈ LinearMap.scalarPowerCore
              ((padicCharacterPullback (p : ℕ) (ContinuousMonoidHom.toContinuousMonoidHom
                (Subgroup.conjNormalContinuousMulEquiv D g))).baseChange ℚ_[p])
              (Fintype.card k : ℚ_[p]),
            primaryCharacterEvaluation (p : ℕ) (AbelianProPQuotient.mk (p : ℕ) D
              (geometricTameArithmeticProjection k κ c j xi d)) χ = 0 := by
  intro D _moduleD
  obtain ⟨g, hg, hF⟩ := exists_geometricCharacterFrobenius k κ c j xi hX hκ (p : ℕ) hp
  refine ⟨g, hg, ?_⟩
  let J := geometricCharacterEquiv k κ c j xi (p : ℕ) hp
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k κ
  let θ := coefficientBaseChangeIso k κ (j ≫ c) σ
  let T := rationalEllAdicPullback θ.inv (p : ℕ) 1
  let G := (padicCharacterPullback (p : ℕ) (ContinuousMonoidHom.toContinuousMonoidHom
    (Subgroup.conjNormalContinuousMulEquiv D g))).baseChange ℚ_[p]
  have hcore := LinearMap.scalarPowerCore_map_eq T G J hF (Fintype.card k : ℚ_[p])
  have hpκ : IsUnit ((p : ℕ) : κ) := by
    simpa only [map_natCast] using hp.map (algebraMap k κ)
  have hweight := finiteField_primary_compactification_eq_one_iff_frobeniusCore c j M eC heC
    i hi hproj hbase (Ω := SeparableClosure (pullback b (j ≫ c)).functionField) xi p hpκ
  intro d
  refine (hweight d).trans ?_
  let z := AbelianProPQuotient.mk (p : ℕ) D (geometricTameArithmeticProjection k κ c j xi d)
  have hev (a) : primaryCharacterEvaluation (p : ℕ) z (J a) =
      ((rationalEllAdicH1CharacterEquiv xi (p : ℕ) a).toMul d).toAdd :=
    geometricCharacterEquiv_eval k κ c j xi (p : ℕ) hp d a
  constructor
  · intro h χ hχ
    obtain ⟨a, ha, rfl⟩ : χ ∈ (LinearMap.scalarPowerCore T (Fintype.card k : ℚ_[p])).map
        J.toLinearMap := hcore.symm ▸ hχ
    exact (hev a).trans (congrArg Multiplicative.toAdd (h a ha))
  · intro h a ha
    apply Multiplicative.toAdd.injective
    exact (hev a).symm.trans (h (J a) (hcore ▸ ⟨a, ha, rfl⟩))

end TameFrobenius

end AnabelianGeometry.WeightFiltration
