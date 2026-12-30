/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalOpenPointCoefficient
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalMarkedGeometricAbel
public import Nyll.ClassFieldTheory.Algebra.FrobeniusRestriction

/-! # A point map commuting with arithmetic Frobenius commutes with all coefficients -/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GeneralizedJacobian

namespace EtaleFundamentalGroups.Tame

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
  {X Y : Scheme.{u}} (c : X ⟶ Spec (.of k)) (d : Y ⟶ Spec (.of k))

local notation "S" => Over.mk (Spec.algebraMap k L)
local notation "U" => Over.mk c
local notation "V" => Over.mk d

private theorem coefficient_pow (w : (S ⟶ U) → (S ⟶ V)) (σ : Gal(L/k))
    (h : ∀ x, w (originalPointCoefficientMap σ⁻¹ ≫ x) =
      originalPointCoefficientMap σ⁻¹ ≫ w x) (n : ℕ) (x : S ⟶ U) :
    w (originalPointCoefficientMap (σ ^ n)⁻¹ ≫ x) =
      originalPointCoefficientMap (σ ^ n)⁻¹ ≫ w x := by
  induction n generalizing x with
  | zero =>
    have hi : originalPointCoefficientMap (1 : Gal(L/k)) = 𝟙 S :=
      Over.OverMorphism.ext (Spec.map_id (.of L))
    rw [pow_zero, inv_one, hi, Category.id_comp, Category.id_comp]
  | succ n ih =>
    have hs : originalPointCoefficientMap (σ ^ (n + 1))⁻¹ =
        originalPointCoefficientMap (σ ^ n)⁻¹ ≫ originalPointCoefficientMap σ⁻¹ := by
      apply Over.OverMorphism.ext
      change Spec.map (CommRingCat.ofHom (σ ^ (n + 1)).toRingHom) =
        Spec.map (CommRingCat.ofHom (σ ^ n).toRingHom) ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)
      rw [pow_succ, ← Spec.map_comp]
      rfl
    rw [hs, Category.assoc, ih, h, Category.assoc]

variable [Fintype k] [Algebra.IsAlgebraic k L]
  [LocallyOfFinitePresentation c] [LocallyOfFinitePresentation d]

local notation "φ" => FiniteField.frobeniusAlgEquivOfAlgebraic k L

/-- Each pair of corresponding geometric points is defined over a
common finite field, where every automorphism is a Frobenius power. -/
theorem pointMap_coefficient_of_frobenius (w : (S ⟶ U) → (S ⟶ V))
    (h : ∀ x, w (originalPointCoefficientMap φ⁻¹ ≫ x) = originalPointCoefficientMap φ⁻¹ ≫ w x)
    (τ : Gal(L/k)) (x : S ⟶ U) :
    w (originalPointCoefficientMap τ ≫ x) = originalPointCoefficientMap τ ≫ w x := by
  obtain ⟨B, hB, p, -, hp, -⟩ := exists_finiteIntermediateField_point_pair c x x
  obtain ⟨E, hE, hBE, q, -, hq, -⟩ :=
    exists_finiteIntermediateField_point_pair_above d B (w x) (w x)
  have : Finite E := Module.finite_of_finite k
  let p' := intermediateFieldPointInclusion hBE ≫ p
  have hp' : intermediateFieldPointMap E ≫ p' = x :=
    (intermediateFieldPointMap_comp_inclusion_assoc hBE p).trans hp
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k E).surjective
    (AlgEquiv.restrictNormalHom E τ⁻¹)
  have hres : ((φ ^ n.val)⁻¹).restrictNormal E = τ.restrictNormal E := by
    change AlgEquiv.restrictNormalHom E (φ ^ n.val)⁻¹ = AlgEquiv.restrictNormalHom E τ
    rw [map_inv, map_pow, FiniteField.restrictNormalHom_frobeniusAlgEquivOfAlgebraic]
    exact (congrArg Inv.inv hn).trans (by rw [map_inv, inv_inv])
  have he : originalPointCoefficientMap τ ≫ intermediateFieldPointMap E =
      originalPointCoefficientMap (φ ^ n.val)⁻¹ ≫ intermediateFieldPointMap E := by
    rw [originalPointCoefficientMap_comp_intermediateFieldPointMap,
      originalPointCoefficientMap_comp_intermediateFieldPointMap, hres]
  have hx : originalPointCoefficientMap τ ≫ x = originalPointCoefficientMap (φ ^ n.val)⁻¹ ≫ x := by
    rw [← hp', ← Category.assoc, he, Category.assoc]
  rw [hx, coefficient_pow c d w φ h, ← hq, ← Category.assoc, ← he, Category.assoc]

end EtaleFundamentalGroups.Tame
