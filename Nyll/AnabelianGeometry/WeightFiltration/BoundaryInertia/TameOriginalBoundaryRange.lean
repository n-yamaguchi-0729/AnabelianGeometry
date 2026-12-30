module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryFamily

/-! # Finite images of the original boundary inertia family -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration
open EtaleFundamentalGroups.Inertia SchemeTheory ProCGroups ProCGroups.ProC
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
  [IsAlgClosure k κ] [IsSepClosure k κ]
  {C X : Scheme} [IsIntegral C] [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
  (c : C ⟶ Spec (.of k)) [IsProper c] [GeometricallyIntegral c]
  [SmoothOfRelativeDimension 1 c] (j : X ⟶ C) [IsOpenImmersion j]

local notation "b" => Spec.algebraMap k κ
local notation "Y" => (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)
local notation "p" => Limits.pullback.snd b (j ≫ c)
local notation "M" => originalGeometricOpenPairModel k κ c j
local notation "i" => coefficientModelMap b c j
local notation "S" => CurveModel.openBoundaryPlaces M i
local notation "B" => GeometricBoundaryPoint k κ c j
local notation "E" => originalGeometricBoundaryEquiv k κ c j

variable (Ω : Type) [Field Ω]
  [Algebra (Limits.pullback (Spec.algebraMap k κ) (j ≫ c)).functionField Ω]
  [IsSepClosure (Limits.pullback (Spec.algebraMap k κ) (j ≫ c)).functionField Ω] [IsSepClosed Ω]
  [∀ v : OriginalGeometricBoundaryPlace k κ c j, Algebra v.val.toValuationSubring Ω]
  [∀ v : OriginalGeometricBoundaryPlace k κ c j, IsScalarTower v.val.toValuationSubring
    (Limits.pullback (Spec.algebraMap k κ) (j ≫ c)).functionField Ω]
  (Q : ∀ v : OriginalGeometricBoundaryPlace k κ c j,
    Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))

local notation "y" => Scheme.genericExtensionMorphism Y Ω
local notation "x" => y ≫ p
local notation "π" => tameArithmeticProjection k κ c j x

variable (sigma sigma' : Set ℕ)

local notation "T" => MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (TwoPrimeSet.arithmeticAbelianProjection sigma sigma' π))
local notation "g" => ContinuousMonoidHom.toMonoidHom
  (ContinuousMonoidHom.comp (TwoPrimeSet.abelianFirstGeometricMap sigma sigma' π)
    (geometricTameArithmeticProjection k κ c j y))

/-- Reindex the finite images of the original cusp inertia by the places of the open pair. -/
theorem range_intrinsicGeometricBoundaryInertia_map
    {D L : Type*} [Group D] [Group L] (q : T →* D) (d : D →* L) :
    Set.range (fun s : B => (((intrinsicGeometricBoundaryInertia k κ c j Ω Q sigma sigma' s :
      Subgroup T).map q).map d)) =
      Set.range (fun s : S => (((genericPlaceInertia Y s.val (Q s)).map g).map q).map d) := by
  let F (s : S) := (((genericPlaceInertia Y s.val (Q s)).map g).map q).map d
  calc
    _ = Set.range (F ∘ E) := congrArg Set.range (funext fun s =>
      congrArg (fun H : Subgroup T => (H.map q).map d)
        (intrinsicGeometricBoundaryInertia_subgroup k κ c j Ω Q sigma sigma' s))
    _ = _ := (E).surjective.range_comp F

end EtaleFundamentalGroups.Tame
