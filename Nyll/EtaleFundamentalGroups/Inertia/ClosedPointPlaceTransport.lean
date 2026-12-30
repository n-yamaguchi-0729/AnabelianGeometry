/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointRayInertia
public import Nyll.SchemeTheory.FunctionFields.StalkFunctoriality
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion

/-! # Valuation rings of closed points under a curve isomorphism -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve SchemeTheory

namespace EtaleFundamentalGroups.Inertia

universe uPointIso

/-- The actual image of a closed point under a scheme isomorphism has the
valuation ring pulled back by that same isomorphism's function-field map.
The two structural coefficient fields need not be identified. -/
theorem closedPointPlace_iso_toValuationSubring
    {k₁ k₂ : Type uPointIso} [Field k₁] [Field k₂]
    {X Y : Scheme.{uPointIso}} [IsIntegral X] [IsIntegral Y]
    (cX : X ⟶ Spec (.of k₁)) [SmoothOfRelativeDimension 1 cX]
    (cY : Y ⟶ Spec (.of k₂)) [SmoothOfRelativeDimension 1 cY]
    (f : Y ≅ X) (x : closedPoints Y) :
    let _ : Algebra k₁ X.functionField := (baseToFunctionField cX).toAlgebra
    let _ : Algebra k₂ Y.functionField := (baseToFunctionField cY).toAlgebra
    let y : closedPoints X := ⟨f.hom x.val, by
      change IsClosed ({f.hom x.val} : Set X)
      rw [← Set.image_singleton]
      exact f.hom.homeomorph.isClosedMap _ x.property⟩
    (closedPointPlace cX y).toValuationSubring =
      (closedPointPlace cY x).toValuationSubring.comap
        f.hom.functionFieldRingEquivOfIsOpenImmersion.toRingHom := by
  intro coefficientX coefficientY y
  apply ValuationSubring.ext
  intro z
  change z ∈ (closedPointPlace cX y).toValuationSubring.toSubring ↔
    f.hom.denseFieldMap (Scheme.Hom.denseRange_of_isOpenImmersion f.hom) z ∈
      (closedPointPlace cY x).toValuationSubring.toSubring
  rw [← closedPointPlace_range cX y, ← closedPointPlace_range cY x]
  exact (f.hom.functionFieldMap_mem_stalk_range_iff_of_isOpenImmersion
    (Scheme.Hom.denseRange_of_isOpenImmersion f.hom) x.val z).symm

end EtaleFundamentalGroups.Inertia
