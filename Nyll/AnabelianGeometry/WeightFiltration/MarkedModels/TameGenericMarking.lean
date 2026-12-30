/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.AlignedGenericGeometricPoint

/-! # An aligned geometric generic point with the original arithmetic marking -/

@[expose] public section

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AnabelianGeometry.WeightFiltration

namespace EtaleFundamentalGroups.Tame

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))
  [IsIntegral (Limits.pullback (Spec.algebraMap k κ) f : Scheme.{u})]

local notation "Y" => (Limits.pullback (Spec.algebraMap k κ) f : Scheme)
local notation "p" => Limits.pullback.snd (Spec.algebraMap k κ) f
local notation "d" => Limits.pullback.fst (Spec.algebraMap k κ) f
local notation "Ω" => SeparableClosure (Scheme.functionField X)
local notation "x" => Scheme.genericExtensionMorphism X Ω

/-- The original generic point with a geometric lift that realizes the
original comparison against the chosen separable closure of the constants. -/
structure TameGenericMarking where
  /-- The coefficient embedding of the original arithmetic point. -/
  [baseAlgebra : Algebra k Ω]
  /-- The coefficient extension realizing the marked comparison. -/
  [geometricAlgebra : Algebra κ Ω]
  /-- The embeddings extend the original ground field. -/
  [coefficientTower : IsScalarTower k κ Ω]
  /-- The actual geometric function field embeds at the same literal point. -/
  [fieldAlgebra : Algebra (Scheme.functionField Y) Ω]
  /-- The point field is a separable closure of the geometric function field. -/
  [geometricClosure : IsSepClosure (Scheme.functionField Y) Ω]
  /-- The geometric point projects to the actual generic arithmetic point. -/
  overOriginal : Scheme.genericExtensionMorphism Y Ω ≫ p = x
  /-- The literal coefficient projection of the geometric point. -/
  overCoefficient : Scheme.genericExtensionMorphism Y Ω ≫ d = ξ κ Ω
  /-- The literal coefficient projection of the arithmetic point. -/
  overBase : x ≫ f = ξ k Ω
  /-- The chosen coefficient embedding realizes the original marking. -/
  aligned : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber overBase)).symm =
    ((nonempty_fiber_iso (x ≫ f) (ξ k κ)).some).symm

/-- Construct an aligned marking on the actual geometric generic point. -/
noncomputable def tameGenericMarking : TameGenericMarking k κ f := by
  apply Classical.choice
  let : IsSepClosed Ω := IsSepClosure.sep_closed X.functionField
  let B : Algebra k Ω := (Spec.preimage (x ≫ f)).hom.toAlgebra
  obtain ⟨a, ha, y, _, b, hy, hsep, _, hx, hκ⟩ := exists_alignedGenericGeometricPoint k κ Ω f
  let C : Algebra κ Ω := a.toRingHom.toAlgebra
  let T : IsScalarTower k κ Ω := IsScalarTower.of_algebraMap_eq (fun z => (a.commutes z).symm)
  let A : Algebra (Scheme.functionField Y) Ω := b.toAlgebra
  exact
    ⟨{
      baseAlgebra := B
      geometricAlgebra := C
      coefficientTower := T
      fieldAlgebra := A
      geometricClosure := hsep
      overOriginal := (congrArg (fun z => z ≫ p) hy).trans hx
      overCoefficient := (congrArg (fun z => z ≫ d) hy).trans hκ
      overBase := (Spec.map_preimage (x ≫ f)).symm
      aligned := ha }⟩

end EtaleFundamentalGroups.Tame
