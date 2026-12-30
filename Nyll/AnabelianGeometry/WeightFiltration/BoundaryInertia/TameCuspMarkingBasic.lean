/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameGenericMarking
public import Nyll.AnabelianGeometry.WeightFiltration.SeparableGenericPointAlgebra
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryPlaces
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldPointAction
public import Nyll.SchemeTheory.Normalization.FiniteSeparable
public import Nyll.SchemeTheory.Normalization.SubalgebraPreimage
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# The original marked geometric point and its chosen normalization primes

Markings consist of a geometric generic point and chosen primes in the normalizations.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AnabelianGeometry.WeightFiltration SchemeTheory

namespace EtaleFundamentalGroups.Tame

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosed κ] [IsSepClosure k κ] [IsSepClosed κ]
  {C X : Scheme.{u}} [IsIntegral X] (c : C ⟶ Spec (.of k)) [IsProper c]
  [GeometricallyIntegral c] [SmoothOfRelativeDimension 1 c]
  (j : X ⟶ C) [IsOpenImmersion j]

local notation "b" => Spec.algebraMap k κ
local notation "Y" => (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)
local notation "F" => Scheme.functionField Y
local notation "Ω" => SeparableClosure (Scheme.functionField X)
local notation "S" => OriginalGeometricBoundaryPlace k κ c j

/-- A choice of representatives for the actual geometric cusp inertia groups.
The underlying arithmetic point is the original generic point. -/
structure TameCuspMarking extends TameGenericMarking k κ (j ≫ c) where
  /-- Embed each original valuation ring into the same separable point field. -/
  [placeAlgebra : ∀ s : S, Algebra s.val.toValuationSubring Ω]
  /-- The valuation ring embedding is the one through the original function field. -/
  [placeTower : ∀ s : S, IsScalarTower s.val.toValuationSubring F Ω]
  /-- The valuation ring embedding agrees on the original constant field. -/
  [constantTower : ∀ s : S, IsScalarTower κ s.val.toValuationSubring Ω]
  /-- A prime of the actual normalization above each original valuation ring. -/
  prime : ∀ s : S, Ideal (normalizationCommAlgCat s.val.toValuationSubring Ω)
  /-- The selected ideals are the maximal primes of the original normalization. -/
  [primeMaximal : ∀ s : S, (prime s).IsMaximal]

/-- Choose the actual generic point and a maximal normalization prime above
each cusp, using its original geometric function-field algebra. -/
noncomputable def tameCuspMarking : TameCuspMarking k κ c j := by
  apply Classical.choice
  let M := tameGenericMarking k κ (j ≫ c)
  let : Algebra κ Ω := M.geometricAlgebra
  let : Algebra F Ω := M.fieldAlgebra
  let : IsSepClosure F Ω := M.geometricClosure
  let : ∀ s : S, Algebra s.val.toValuationSubring Ω :=
    fun s => Algebra.compHom Ω (algebraMap s.val.toValuationSubring F)
  let : ∀ s : S, IsScalarTower s.val.toValuationSubring F Ω :=
    fun _ => IsScalarTower.of_algebraMap_eq' rfl
  let d := coefficientModelMap b c j ≫ Limits.pullback.fst b c
  have hd : Scheme.genericExtensionMorphism Y Ω ≫ d = ξ κ Ω :=
    (congrArg (fun t => Scheme.genericExtensionMorphism Y Ω ≫ t)
      (originalGeometricOpen_structure k κ c j)).trans M.overCoefficient
  let : IsScalarTower κ F Ω :=
    genericExtensionMorphism_scalarTower_of_coefficient d hd
  let : ∀ s : S, IsScalarTower κ s.val.toValuationSubring Ω :=
    fun s => IsScalarTower.to₁₂₄ κ s.val.toValuationSubring F Ω
  have hQ (s : S) : ∃ Q : Ideal (normalizationCommAlgCat s.val.toValuationSubring Ω),
      Q.IsMaximal := by
    let : Nontrivial (normalizationCommAlgCat s.val.toValuationSubring Ω) :=
      inferInstanceAs (Nontrivial (integralClosure s.val.toValuationSubring Ω))
    exact Ideal.exists_maximal _
  choose Q hMax using hQ
  exact ⟨{ toTameGenericMarking := M, prime := Q, primeMaximal := hMax }⟩

/-- The original arithmetic point obtained from the marked geometric point. -/
noncomputable def TameCuspMarking.arithmeticPoint (M : TameCuspMarking k κ c j) :
    Spec (.of Ω) ⟶ X :=
  let : Algebra F Ω := M.fieldAlgebra
  Scheme.genericExtensionMorphism Y Ω ≫ Limits.pullback.snd b (j ≫ c)

omit [IsAlgClosed κ] [IsSepClosure k κ] in
/-- The chosen arithmetic point is the generic point of the original curve. -/
theorem TameCuspMarking.arithmeticPoint_eq (M : TameCuspMarking k κ c j) :
    M.arithmeticPoint = Scheme.genericExtensionMorphism X Ω :=
  M.overOriginal

end EtaleFundamentalGroups.Tame
