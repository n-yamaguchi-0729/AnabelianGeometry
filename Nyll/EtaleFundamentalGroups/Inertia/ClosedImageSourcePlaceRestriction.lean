/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantExtension
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointSourceRayInertia
public import Nyll.EtaleFundamentalGroups.Inertia.SourcePlaceRestriction
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceStalk
import Nyll.AlgebraicCurves.Places.Restriction.RestrictEqMem

/-! # Restriction of a generic-source place at a closed image point -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace

namespace EtaleFundamentalGroups.Inertia

/-- The actual generic-source square determines restriction at any original
closed image point. Finiteness of the scheme morphism is unnecessary once
that actual image is closed. -/
theorem closedPointSourcePlace_restrict_forgetBothConstants_of_closed
    {k E₁ E₂ F L : Type u} [Field k] [Field E₁] [Field E₂] [Field F] [Field L]
    [Algebra k E₁] [Algebra k E₂] [Algebra k F] [Algebra k L]
    [Algebra E₁ F] [Algebra E₂ L] [Algebra F L]
    [IsScalarTower k E₁ F] [IsScalarTower k E₂ L]
    [IsScalarTower k F L] [Algebra.IsIntegral F L]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (cX : X ⟶ Spec (.of E₁)) [SmoothOfRelativeDimension 1 cX]
    (cY : Y ⟶ Spec (.of E₂)) [SmoothOfRelativeDimension 1 cY]
    (pX : Spec (.of F) ⟶ X) [IsDominant pX] [IsPreimmersion pX]
    (hpX : pX ≫ cX = Spec.map (CommRingCat.ofHom (algebraMap E₁ F)))
    (pY : Spec (.of L) ⟶ Y) [IsDominant pY] [IsPreimmersion pY]
    (hpY : pY ≫ cY = Spec.map (CommRingCat.ofHom (algebraMap E₂ L)))
    (f : Y ⟶ X)
    (hsource : pY ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F L)) ≫ pX)
    (y : closedPoints Y) (hy : f y.val ∈ closedPoints X) :
    ((closedPointSourcePlace cY pY hpY y).forgetConstants (K := k)).restrict F =
      (closedPointSourcePlace cX pX hpX ⟨f y.val, hy⟩).forgetConstants
        (K := k) := by
  let x : closedPoints X := ⟨f y.val, hy⟩
  let : Algebra (X.presheaf.stalk x.val) F := genericFieldSourceStalkAlgebra pX x.val
  let : Algebra (Y.presheaf.stalk y.val) L := genericFieldSourceStalkAlgebra pY y.val
  apply Place.restrict_eq_of_forall_mem
  intro a ha
  change a ∈ (closedPointSourcePlace cX pX hpX x).toValuationSubring.toSubring at ha
  have ha' : a ∈ (algebraMap (X.presheaf.stalk x.val) F).range := by
    rw [closedPointSourcePlace_range cX pX hpX x]
    exact ha
  obtain ⟨b, rfl⟩ := ha'
  change algebraMap F L (algebraMap (X.presheaf.stalk x.val) F b) ∈
    (closedPointSourcePlace cY pY hpY y).toValuationSubring.toSubring
  rw [← closedPointSourcePlace_range cY pY hpY y]
  exact ⟨(f.stalkMap y.val).hom b,
    RingHom.congr_fun (genericFieldSourceStalkMap_comp pX pY f hsource y.val) b⟩

end EtaleFundamentalGroups.Inertia
