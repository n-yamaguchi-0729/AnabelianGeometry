/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricFiberMarkedTransport
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps

/-! # Transport of a path along a morphism of explicitly pointed schemes -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

universe u

variable {X Y : Scheme.{u}} {Ω Λ : Type u} [Field Ω] [Field Λ]
  (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ X)
  (x' : Spec (.of Ω) ⟶ Y) (y' : Spec (.of Λ) ⟶ Y)
  (hx : x ≫ f = x') (hy : y ≫ f = y') (t : fiber x ≅ fiber y)

/-- The transport of an original path to the specified image points. -/
def pointedFiberPathMap : fiber x' ≅ fiber y' :=
  (eqToIso (congrArg fiber hx)).symm ≪≫ fiberIsoPushAlong f x y t ≪≫
    eqToIso (congrArg fiber hy)

/-- The actual pointed group maps commute with transport by the pushed path. -/
theorem pointedFundamentalGroupHom_conjAut_pointedFiberPathMap (a : π₁ᵉᵗ(x)) :
    pointedFundamentalGroupHom f y y' hy (t.conjAut a) =
      (pointedFiberPathMap f x y x' y' hx hy t).conjAut
        (pointedFundamentalGroupHom f x x' hx a) := by
  subst x'
  subst y'
  have ht : pointedFiberPathMap f x y (x ≫ f) (y ≫ f) rfl rfl t = fiberIsoPushAlong f x y t := by
    simp only [pointedFiberPathMap, eqToIso_refl, Iso.refl_symm, Iso.trans_refl, Iso.refl_trans]
  rw [ht]
  change fundamentalGroupHom f y (t.conjAut a) =
    (fiberIsoPushAlong f x y t).conjAut (fundamentalGroupHom f x a)
  exact (fundamentalGroupHom_conjAut f x y t a).symm

section Composition

variable {U : Scheme.{u}} (q : U ⟶ X) (m : U ⟶ Y) (hm : q ≫ f = m)
  (z : Spec (.of Ω) ⟶ U) (r : fiber (z ≫ q) ≅ fiber y)

/-- For a path from an actual image point, naturality recovers the
fundamental-group map of the composite morphism. -/
theorem pointedFundamentalGroupHom_comp_conjAut_pointedFiberPathMap
    (a : π₁ᵉᵗ(z)) :
    let e : (z ≫ q) ≫ f = z ≫ m :=
      (Category.assoc _ _ _).trans (congrArg (z ≫ ·) hm)
    pointedFundamentalGroupHom f y y' hy (r.conjAut (fundamentalGroupHom q z a)) =
      (pointedFiberPathMap f (z ≫ q) y (z ≫ m) y' e hy r).conjAut
        (fundamentalGroupHom m z a) := by
  intro e
  rw [pointedFundamentalGroupHom_conjAut_pointedFiberPathMap f
    (z ≫ q) y (z ≫ m) y' e hy r]
  apply congrArg _
  change ((pointedFundamentalGroupHom f (z ≫ q) (z ≫ m) e).comp
    (pointedFundamentalGroupHom q z (z ≫ q) rfl)) a =
      (pointedFundamentalGroupHom m z (z ≫ m) rfl) a
  rw [pointedFundamentalGroupHom_comp]
  simp only [hm]

end Composition

end AlgebraicGeometry.FiniteEtale
