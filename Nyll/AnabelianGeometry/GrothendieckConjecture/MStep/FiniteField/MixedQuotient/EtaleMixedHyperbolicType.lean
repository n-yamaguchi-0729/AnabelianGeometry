/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.EtalePrimeToTameMixed
public import Nyll.AnabelianGeometry.FiniteField.GenusZeroConstantModel
public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryCount
public import Nyll.AnabelianGeometry.FiniteField.OriginalOpenBoundaryGeometry
public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedRationalPointNeighborhoods
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedTameType
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient
public import Nyll.SchemeTheory.Morphisms.NoetherianFiniteType

/-! # Hyperbolic type from a finite-field marked étale mixed quotient -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open EtaleFundamentalGroups.Tame ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

variable (k κ : Type) [Field k] [Finite k] [Field κ] [IsAlgClosed κ]
  [Algebra k κ] [IsSepClosure k κ]
  {C D X Y : Scheme} [IsIntegral C] [IsIntegral D]
  (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
  [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
  [GeometricallyIntegral c] [GeometricallyIntegral d]
  (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
  {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
  (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y)

local notation "π₁" => arithmeticFundamentalGroupHom k κ (j ≫ c) x
local notation "π₂" => arithmeticFundamentalGroupHom k κ (i ≫ d) y
local notation "g₁" => SmoothProperCurve.geometricGenus k c
local notation "g₂" => SmoothProperCurve.geometricGenus k d
local notation "r₁" => Nat.card (GeometricBoundaryPoint k κ c j)
local notation "r₂" => Nat.card (GeometricBoundaryPoint k κ d i)

/-- A marked étale mixed isomorphism preserves hyperbolicity and the full type
in the hyperbolic case. Only one prime distinct from the characteristic is needed.
Both zero and one puncture are allowed, including in characteristic two. -/
theorem finiteField_markedMixed_hyperbolic_iff_and_type
    (sigma : Set ℕ) (hPrime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ ℓ ≠ ringChar k)
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z) :
    ((2 < 2 * g₁ + r₁) ↔ (2 < 2 * g₂ + r₂)) ∧
      (2 < 2 * g₁ + r₁ → (g₁, r₁) = (g₂, r₂)) := by
  let _ : Fintype k := Fintype.ofFinite k
  have : Field.FG k := ⟨⟨Finset.univ, by rw [Finset.coe_univ, Subfield.closure_univ]⟩⟩
  have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  have : Nonempty X := ⟨x (IsLocalRing.closedPoint Ω)⟩
  have : Nonempty Y := ⟨y (IsLocalRing.closedPoint Λ)⟩
  have : IsIntegral X := isIntegral_of_isOpenImmersion j
  have : IsIntegral Y := isIntegral_of_isOpenImmersion i
  have : IsNoetherian C := LocallyOfFiniteType.isNoetherian c
  have : IsNoetherian D := LocallyOfFiniteType.isNoetherian d
  have : IsNoetherian X := LocallyOfFiniteType.isNoetherian j
  have : IsNoetherian Y := LocallyOfFiniteType.isNoetherian i
  obtain ⟨ℓ, hℓ, hprime, hne⟩ := hPrime
  have hunit : IsUnit (ℓ : k) := by
    apply isUnit_iff_ne_zero.mpr
    intro h0
    have hd : ringChar k ∣ ℓ := (CharP.cast_eq_zero_iff k (ringChar k) ℓ).mp h0
    exact hne (((Nat.dvd_prime hprime).mp hd).resolve_left (CharP.ringChar_ne_one (R := k))).symm
  have hp : ringChar k ∉ ({ℓ} : Set ℕ) := fun h => hne (Set.mem_singleton_iff.mp h).symm
  obtain ⟨E, hE⟩ := exists_tameTwoPrimeSetEquiv_of_markedEtaleMixed
    k κ c j x (ringChar k) d i y sigma {ℓ} {ℓ} (Set.singleton_subset_iff.mpr hℓ) hp e he
  exact WeightFiltration.tameMarked_hyperbolic_iff_and_type
    k κ c d j i x y {ℓ} {ℓ} (Set.Subset.refl _) ⟨ℓ, rfl, hprime, hunit⟩ E hE

/-- A marked étale mixed isomorphism from a punctured hyperbolic source makes
both curves affine without a separate numerical hypothesis on the target. -/
theorem finiteField_markedMixed_affine_of_nonempty_boundary
    (hHyper : 0 < 2 * (g₁ : ℤ) - 2 + (r₁ : ℤ))
    (hBoundary : Nonempty (GeometricBoundaryPoint k κ c j))
    (sigma : Set ℕ) (hPrime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ ℓ ≠ ringChar k)
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z) :
    IsAffine X ∧ IsAffine Y := by
  have : Nonempty X := ⟨x (IsLocalRing.closedPoint Ω)⟩
  have : Nonempty Y := ⟨y (IsLocalRing.closedPoint Λ)⟩
  have : IsIntegral X := isIntegral_of_isOpenImmersion j
  have : IsIntegral Y := isIntegral_of_isOpenImmersion i
  have ht := finiteField_markedMixed_hyperbolic_iff_and_type k κ c d j i x y sigma hPrime e he
  have hr : r₁ = r₂ := congrArg Prod.snd (ht.2 (by omega))
  have hy : 0 < r₂ := by
    rw [← hr]
    exact Nat.card_pos_iff.mpr ⟨hBoundary, finite_geometricBoundaryPoint k κ c j⟩
  exact ⟨isAffine_of_nonempty_curve_boundary k κ c j
      ((geometricBoundaryPoint_nonempty_iff_range_compl k κ c j).mp hBoundary),
    isAffine_of_nonempty_curve_boundary k κ d i
      ((geometricBoundaryPoint_nonempty_iff_range_compl k κ d i).mp
        (Nat.card_pos_iff.mp hy).1)⟩

end AnabelianGeometry.FiniteField
