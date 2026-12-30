module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.BoundaryInertiaProSigma
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertiaPrimaryImages
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameMarkedGeometricPrimary
public import Nyll.AlgebraicCurves.Places.Ramification.TamePlaceStabilizer
public import Nyll.EtaleFundamentalGroups.Inertia.GenericPlaceInertiaClosedImage

/-! # The closed and separated inertia family of the original tame abelian quotient -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open CategoryTheory.PreGaloisCategory
open AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.Abelian ProCGroups.ProC
open SchemeTheory AnabelianGeometry.WeightFiltration
open scoped FintypeCatDiscrete

namespace EtaleFundamentalGroups.Tame

/-- The geometric open obtained by extending the constant field. -/
abbrev geometricOpen {k κ : Type} [Field k] [Field κ] [Algebra k κ]
    {X : Scheme} (f : X ⟶ Spec (.of k)) : Scheme :=
  Limits.pullback (Spec.algebraMap k κ) f

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ]
  {C X : Scheme} [IsIntegral C] [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : X ⟶ C) [IsOpenImmersion j]
  [ConnectedSpace (geometricOpen (κ := κ) (j ≫ c))]
  [IsIntegral (geometricOpen (κ := κ) (j ≫ c))]
  [Algebra κ (geometricOpen (κ := κ) (j ≫ c)).functionField]

local notation "Y" => geometricOpen (κ := κ) (j ≫ c)
local notation "F" => Scheme.functionField Y

variable (M : CurveModel κ (geometricOpen (κ := κ) (j ≫ c)).functionField)
  (i : geometricOpen (κ := κ) (j ≫ c) ⟶ M.C)
  {Ω : Type} [Field Ω] [Algebra (geometricOpen (κ := κ) (j ≫ c)).functionField Ω]
  [IsSepClosed Ω] [IsSepClosure (geometricOpen (κ := κ) (j ≫ c)).functionField Ω]
  [∀ v : M.openBoundaryPlaces i, Algebra v.val.toValuationSubring Ω]
  [∀ v : M.openBoundaryPlaces i,
    IsScalarTower v.val.toValuationSubring (geometricOpen (κ := κ) (j ≫ c)).functionField Ω]
  (Q : ∀ v : M.openBoundaryPlaces i, Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))
  (sigma' : Set ℕ)

local notation "y" => Scheme.genericExtensionMorphism Y Ω
local notation "x" => y ≫ Limits.pullback.snd (Spec.algebraMap k κ) (j ≫ c)
local notation "δ" => geometricTameArithmeticProjection k κ c j y
local notation "D" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (tameArithmeticProjection k κ c j x))
local notation "A" => AbelianProSigmaQuotient sigma' D

variable [IsCurveOver κ (geometricOpen (κ := κ) (j ≫ c)).functionField]
  [CompactSpace (geometricOpen (κ := κ) (j ≫ c))] [IsOpenImmersion i]
  [IsAlgClosed κ] [Algebra κ Ω]
  [∀ v : M.openBoundaryPlaces i, IsScalarTower κ v.val.toValuationSubring Ω]
  [∀ v, (Q v).IsMaximal] [Finite (M.openBoundaryPlaces i)]

/-- At least three original boundary points have distinct inertia subgroups
already on any retained invertible primary layer. -/
theorem boundaryInertiaProSigma_injective (hi : DenseRange i)
    (hfield : algebraMap F F = (i.denseFieldMap hi).comp M.ffEquiv.toRingHom)
    (ℓ : ℕ) [Fact ℓ.Prime] (hmem : ℓ ∈ sigma') (hℓ : IsUnit (ℓ : k))
    (hcard : 3 ≤ Nat.card (M.openBoundaryPlaces i)) :
    Function.Injective (fun v : M.openBoundaryPlaces i =>
      (boundaryInertiaProSigma k κ c j M i Q sigma' v : Subgroup A)) := by
  have hp : IsUnit (ℓ : κ) := by simpa only [map_natCast] using hℓ.map (algebraMap k κ)
  have hsep := boundaryInertia_proPrimaryImage_injective (K := κ)
    M i hi hfield Q ℓ hp hcard
  let P : Type _ := Aut (fiber (X := Y) y)
  let : Group P := inferInstanceAs (Group (Aut (fiber (X := Y) y)))
  let : TopologicalSpace P := inferInstanceAs (TopologicalSpace (Aut (fiber (X := Y) y)))
  let instP : IsTopologicalGroup P := inferInstanceAs (IsTopologicalGroup (Aut (fiber (X := Y) y)))
  let E := geometricEtalePrimaryEquivOfTameArithmetic k κ c j y ℓ hℓ
  have hE := geometricEtalePrimaryEquivOfTameArithmetic_apply_mk k κ c j y ℓ hℓ
  exact @injective_abelianProSigma_images_of_primary_comparison P D
    inferInstance inferInstance inferInstance inferInstance instP inferInstance
    inferInstance inferInstance inferInstance _
    (fun v : M.openBoundaryPlaces i => genericPlaceInertia Y v.val (Q v)) δ
    sigma' ℓ inferInstance hmem E hE hsep

end EtaleFundamentalGroups.Tame
