module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TwoPrimeSetTopCover
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps

/-! # Original geometric deck projections at matched literal points -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale ProCGroups ProCGroups.ProC
open ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

universe u

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ]
  {C X : Scheme.{u}} [IsIntegral C] [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : X ⟶ C) [IsOpenImmersion j]
  [ConnectedSpace ↑(Limits.pullback (Spec.algebraMap k κ) (j ≫ c))]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (y : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k κ) (j ≫ c))
  (x : Spec (.of Ω) ⟶ X)

local notation "a" => Limits.pullback.snd (Spec.algebraMap k κ) (j ≫ c)

variable (hx : y ≫ Limits.pullback.snd (Spec.algebraMap k κ) (j ≫ c) = x)

local notation "π" => tameArithmeticProjection k κ c j x

/-- The geometric tame projection with its target the specified original
arithmetic point. -/
def pointedGeometricTameArithmeticProjection : π₁ᵉᵗ(y) →ₜ* (π).toMonoidHom.ker := by
  subst x
  exact geometricTameArithmeticProjection k κ c j y

/-- The specified original group receives every geometric representative. -/
theorem pointedGeometricTameArithmeticProjection_surjective :
    Function.Surjective (pointedGeometricTameArithmeticProjection k κ c j y x hx) := by
  subst x
  exact geometricTameArithmeticProjection_surjective k κ c j y

/-- Its value in the full tame group is the actual pointed comparison. -/
theorem pointedGeometricTameArithmeticProjection_apply (g : π₁ᵉᵗ(y)) :
    (pointedGeometricTameArithmeticProjection k κ c j y x hx g).val =
      tameProjection c j x (pointedFundamentalGroupHom a y x hx g) := by
  subst x
  rfl

variable (sigma sigma' : Set ℕ)
  (U : OpenNormalSubgroup (TwoPrimeSet.ArithmeticAbelianQuotient sigma sigma'
    (tameArithmeticProjection k κ c j x)))

local notation "D" => TwoPrimeSet.AbelianFirstOpenDeck sigma sigma' π U
local notation "N" => TwoPrimeSet.abelianFirstTopEtaleArithmetic sigma sigma' π U
  (tameProjection c j x)

/-- The finite top deck group on the actual geometric fibre of the original
arithmetic cover. This is the same quotient of the intrinsic first layer. -/
def pointedTopCoverDeckProjection : π₁ᵉᵗ(y) →ₜ* D :=
  (OpenNormalSubgroup.quotientProj
    (geometricCoverOpenNormal (TwoPrimeSet.arithmeticAbelianProjection sigma sigma' π) U)).comp
    ((TwoPrimeSet.abelianFirstGeometricMap sigma sigma' π).comp
      (pointedGeometricTameArithmeticProjection k κ c j y x hx))

/-- Every finite top deck element is represented on the original geometric group. -/
theorem pointedTopCoverDeckProjection_surjective :
    Function.Surjective (pointedTopCoverDeckProjection k κ c j y x hx sigma sigma' U) :=
  (OpenNormalSubgroup.quotientProj_surjective _).comp
    ((TwoPrimeSet.abelianFirstGeometricMap_surjective sigma sigma' π).comp
      (pointedGeometricTameArithmeticProjection_surjective k κ c j y x hx))

/-- The specified top cover kernel is the actual inverse image of its
arithmetic cover subgroup along the original geometric projection. -/
theorem pointedTopCoverDeckProjection_ker :
    (pointedTopCoverDeckProjection k κ c j y x hx sigma sigma' U).toMonoidHom.ker =
      (N : Subgroup _).comap (pointedFundamentalGroupHom a y x hx).toMonoidHom := by
  ext g
  let K := (geometricCoverOpenNormal (TwoPrimeSet.arithmeticAbelianProjection sigma sigma' π) U
    ).toSubgroup
  let z := TwoPrimeSet.abelianFirstGeometricMap sigma sigma' π
    (pointedGeometricTameArithmeticProjection k κ c j y x hx g)
  change QuotientGroup.mk' K z = 1 ↔ pointedFundamentalGroupHom a y x hx g ∈ N
  have hk : QuotientGroup.mk' K z = 1 ↔ z ∈ K := QuotientGroup.eq_one_iff z
  refine hk.trans ?_
  change (TwoPrimeSet.abelianFirstGeometricMap sigma sigma' π
    (pointedGeometricTameArithmeticProjection k κ c j y x hx g)).val ∈ U ↔ _
  rw [TwoPrimeSet.abelianFirstGeometricMap_val, pointedGeometricTameArithmeticProjection_apply]
  rfl

end EtaleFundamentalGroups.Tame
