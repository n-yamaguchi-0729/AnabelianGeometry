module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.TameArithmeticGeometricCharacters
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoefficientActionComparison

/-!
# Geometric Frobenius on the original primary tame characters

The actual constant-base-change Frobenius acts by an original tame lift.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.FiniteEtale
open EtaleCohomology.Classical EtaleFundamentalGroups
open EtaleCohomology (finiteFieldFrobeniusRationalEllAdicCohomology
  finiteFieldFrobeniusRationalEllAdicCohomology_eq_inverseArithmetic)
open EtaleFundamentalGroups.Cohomology EtaleFundamentalGroups.Tame ProCGroups ProCGroups.Abelian
open TopologicalSpace

namespace AnabelianGeometry.WeightFiltration

section TameFrobenius

universe u

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ]
  {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U]
  [CompactSpace U] [QuasiSeparatedSpace U]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ C) [IsOpenImmersion j]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  [ConnectedSpace ↑(pullback (Spec.algebraMap k κ) (j ≫ c))]
  (xi : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k κ) (j ≫ c))

local notation "b" => Spec.algebraMap k κ
local notation "x₀" => xi ≫ pullback.snd b (j ≫ c)
local notation "πt" => tameArithmeticProjection k κ c j x₀

variable [Fintype k] [IsNormalIntegral U] [Algebra U.functionField Ω]
  [IsSepClosure U.functionField Ω]
  [Algebra k U.functionField] [Algebra k Ω] [IsScalarTower k U.functionField Ω]
  [Algebra κ Ω] [IsScalarTower k κ Ω]

/-- In the coefficient-base-change presentation, inverse arithmetic
Frobenius acts on the characters by an original tame Frobenius lift. -/
theorem exists_geometricCharacterFrobenius
    (hX : x₀ = U.genericExtensionMorphism Ω)
    (hκ : xi ≫ pullback.fst b (j ≫ c) = Spec.algebraMap κ Ω)
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : k)) :
    let D := (πt).toMonoidHom.ker
    let _moduleD := padicCharacterModule p D
    let J := geometricCharacterEquiv k κ c j xi p hp
    let θ : pullback b (j ≫ c) ≅ pullback b (j ≫ c) :=
      coefficientBaseChangeIso k κ (j ≫ c) (FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
    let T := rationalEllAdicCohomologyPullback p θ.inv 1
    ∃ g : π₁ᵗ(c, j, x₀), πt g = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ∧
      let G := (padicCharacterPullback p (ContinuousMonoidHom.ofClass
        (Subgroup.conjNormalContinuousMulEquiv D g))).baseChange ℚ_[p]
      ∀ a, J (T a) = G (J a) := by
  intro D _moduleD J θ T
  obtain ⟨g, hg, hF⟩ := exists_tameArithmetic_frobeniusCharacterEquiv k κ c j xi hX hκ p hp
  refine ⟨g, hg, ?_⟩
  let _overU : U.Over (Spec (.of k)) := ⟨j ≫ c⟩
  let s := pullbackSymmetry b (j ≫ c)
  let hrev : ConnectedSpace ↑(pullback (j ≫ c) b) :=
    s.hom.homeomorph.connectedSpace_iff.mp inferInstance
  let R := rationalEllAdicCohomologyPullback p s.inv 1
  let E := tameArithmeticRationalCharacterEquiv k κ c j xi p hp
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k κ
  let Frob : Module.End ℚ_[p] (rationalEllAdicCohomology p (pullback (j ≫ c) b) 1) :=
    finiteFieldFrobeniusRationalEllAdicCohomology k κ U p 1
  let τ : pullback (j ≫ c) b ⟶ pullback (j ≫ c) b := Scheme.constantFieldTwist k κ U σ.symm
  have hs : θ.inv ≫ s.hom = s.hom ≫ τ :=
    coefficientBaseChangeIso_inv_pullbackSymmetry k κ U σ
  have hsInv : τ ≫ s.inv = s.inv ≫ θ.inv := by
    apply (cancel_mono s.hom).1
    calc
      (τ ≫ s.inv) ≫ s.hom = τ ≫ (s.inv ≫ s.hom) := Category.assoc τ s.inv s.hom
      _ = τ := (congrArg (fun f => τ ≫ f) s.inv_hom_id).trans (Category.comp_id τ)
      _ = (s.inv ≫ s.hom) ≫ τ :=
        ((congrArg (fun f => f ≫ τ) s.inv_hom_id).trans (Category.id_comp τ)).symm
      _ = s.inv ≫ (s.hom ≫ τ) := Category.assoc s.inv s.hom τ
      _ = s.inv ≫ (θ.inv ≫ s.hom) := congrArg (fun f => s.inv ≫ f) hs.symm
      _ = (s.inv ≫ θ.inv) ≫ s.hom := (Category.assoc s.inv θ.inv s.hom).symm
  have hR : Frob.comp R = R.comp T := by
    change (finiteFieldFrobeniusRationalEllAdicCohomology k κ U p 1).comp
        (rationalEllAdicCohomologyPullback p s.inv 1) =
      (rationalEllAdicCohomologyPullback p s.inv 1).comp
        (rationalEllAdicCohomologyPullback p θ.inv 1)
    rw [finiteFieldFrobeniusRationalEllAdicCohomology_eq_inverseArithmetic]
    exact rationalEllAdicH1Pullback_square (xi ≫ s.hom) p s.inv τ θ.inv hsInv
  intro G a
  have h : Frob (R a) = R (T a) := LinearMap.congr_fun hR a
  calc
    J (T a) = E (R (T a)) := geometricCharacterEquiv_apply k κ c j xi p hp (T a)
    _ = E (Frob (R a)) := congrArg E h.symm
    _ = G (E (R a)) := hF (R a)
    _ = G (J a) := congrArg G (geometricCharacterEquiv_apply k κ c j xi p hp a).symm

end TameFrobenius

end AnabelianGeometry.WeightFiltration
