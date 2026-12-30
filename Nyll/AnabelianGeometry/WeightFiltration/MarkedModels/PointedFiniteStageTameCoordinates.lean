module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameTopCoverPrimary
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedFiniteStageCover

/-! # Cover representatives and coefficient labels at the literal lifted point -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

universe u

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ)
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {C X : Scheme.{u}} [IsIntegral C] [IsIntegral X]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] (j : X ⟶ C) [IsOpenImmersion j]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
  (sigma sigma' : Set ℕ)

local notation "π" => tameArithmeticProjection k κ c j x
local notation "t" => tameProjection c j x

variable (U : OpenNormalSubgroup (TwoPrimeSet.ArithmeticAbelianQuotient sigma sigma'
  (tameArithmeticProjection k κ c j x)))

local notation "H" => TwoPrimeSet.abelianFirstTopCoverOriginal sigma sigma' π U
local notation "N" => TwoPrimeSet.abelianFirstTopEtaleArithmetic sigma sigma' π U t

variable (M : PointedFiniteStageCover k κ E (j ≫ c) x
  (TwoPrimeSet.abelianFirstTopEtaleArithmetic sigma sigma' (tameArithmeticProjection k κ c j x) U
    (tameProjection c j x)).toOpenSubgroup)

local notation "a" => M.cover.hom ≫ Limits.pullback.snd (Spec.algebraMap k E) (j ≫ c)
local notation "d" => M.cover.hom ≫ Limits.pullback.fst (Spec.algebraMap k E) (j ≫ c)

/-- The arithmetic cover map in the original marking, with its actual target point. -/
theorem finiteStageCover_over_original (y : Spec (.of Ω) ⟶ M.cover.left)
    (hy : y = M.point) : y ≫ a = x :=
  (congrArg (fun z => z ≫ a) hy).trans M.overOriginal

/-- Retain the chosen cover group at an equal literal point. -/
def finiteStageCoverGroupEquivAt (y : Spec (.of Ω) ⟶ M.cover.left) (hy : y = M.point) :
    π₁ᵉᵗ(y) ≃ₜ* (N : Subgroup π₁ᵉᵗ(x)) := by
  subst y
  exact M.groupEquiv

/-- The transported group comparison uses the original pointed map. -/
theorem finiteStageCoverGroupEquivAt_apply (y : Spec (.of Ω) ⟶ M.cover.left) (hy : y = M.point)
    (g : π₁ᵉᵗ(y)) : (finiteStageCoverGroupEquivAt k κ E c j x sigma sigma' U M y hy g).val =
      pointedFundamentalGroupHom a y x (finiteStageCover_over_original
        k κ E c j x sigma sigma' U M y hy) g := by
  subst y
  exact M.groupEquiv_apply g

/-- The actual representative map to the original tame group. -/
def finiteStageCoverTameRepresentative (y : Spec (.of Ω) ⟶ M.cover.left) (hy : y = M.point) :
    π₁ᵉᵗ(y) →* π₁ᵗ(c, j, x) :=
  (t).toMonoidHom.comp ((N : Subgroup π₁ᵉᵗ(x)).subtype.comp
    (finiteStageCoverGroupEquivAt k κ E c j x sigma sigma' U M y hy).toMonoidHom)

/-- Every original tame element of the top cover has a representative at
the chosen arithmetic model point. -/
theorem finiteStageCoverTameRepresentative_range
    (y : Spec (.of Ω) ⟶ M.cover.left) (hy : y = M.point) :
    (finiteStageCoverTameRepresentative k κ E c j x sigma sigma' U M y hy).range =
      (H : Subgroup π₁ᵗ(c, j, x)) := by
  let K : Subgroup π₁ᵉᵗ(x) := N
  let J : π₁ᵉᵗ(y) ≃ₜ* K :=
    finiteStageCoverGroupEquivAt k κ E c j x sigma sigma' U M y hy
  have hJ : J.toMonoidHom.range = ⊤ :=
    MonoidHom.range_eq_top_of_surjective J.toMonoidHom J.surjective
  have hK : (K.subtype.comp J.toMonoidHom).range = K := by
    rw [MonoidHom.range_comp, hJ, Subgroup.map_top, Subgroup.range_subtype]
  change ((t).toMonoidHom.comp (K.subtype.comp J.toMonoidHom)).range = _
  rw [MonoidHom.range_comp, hK]
  exact TwoPrimeSet.abelianFirstTopEtaleArithmetic_map sigma sigma' π U t
    (tameProjection_surjective c j x)

variable [IsSepClosure E κ]

/-- The actual label comparison between the cover field and the base field. -/
theorem finiteStageCoverTameRepresentative_label (y : Spec (.of Ω) ⟶ M.cover.left)
    (hy : y = M.point) (g : π₁ᵉᵗ(y)) :
    let α := arithmeticConstantFieldComparisonOverE k E κ (j ≫ c) x
    let q := arithmeticFundamentalGroupHom E κ d y
    (q g).restrictScalars k = α.restrictScalars k *
      π (finiteStageCoverTameRepresentative k κ E c j x sigma sigma' U M y hy g) *
      (α.restrictScalars k)⁻¹ := by
  subst y
  intro α q
  change (q g).restrictScalars k = α.restrictScalars k * π (t (M.groupEquiv g).val) *
    (α.restrictScalars k)⁻¹
  rw [tameArithmeticProjection_apply_projection, M.groupEquiv_apply g]
  exact arithmeticCover_constantField_labels k κ E (j ≫ c) x M.cover.hom
    M.point M.overStage M.overOriginal g

end EtaleFundamentalGroups.Tame
