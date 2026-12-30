/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import StacksFrontier.AlgebraicGeometry.Modules.InvertibleTrivialInCodimensionOne
import StacksFrontier.RingTheory.Serre.Defs

/-! # Extending maps to affine schemes by affinization -/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

private theorem depth_bound_of_one_lt (d : WithBot ℕ∞) (hd : 1 < d) :
    ((2 : ℕ∞) : WithBot ℕ∞) ≤ d := by
  rcases d with _ | n
  · exact (not_lt_of_ge bot_le hd).elim
  have hn : (1 : ℕ∞) < n := WithBot.coe_lt_coe.mp hd
  exact WithBot.coe_le_coe.mpr (by
    rw [← one_add_one_eq_two]
    exact Order.add_one_le_of_lt hn)

/-- Apply Hartogs extension to the unit module of the normal scheme. -/
theorem Scheme.Opens.bijective_appTop_of_isIntegrallyClosed_stalk
    {T : Scheme.{u}} [IsLocallyNoetherian T]
    (hT : ∀ x : T, IsDomain (T.presheaf.stalk x) ∧ IsIntegrallyClosed (T.presheaf.stalk x))
    (V : T.Opens) (hV : ∀ x : T, ringKrullDim (T.presheaf.stalk x) ≤ 1 → x ∈ V) :
    Function.Bijective V.ι.appTop := by
  have : AlgebraicGeometry.IsNormal T := ⟨fun x => (hT x).1, fun x => (hT x).2⟩
  have : (SheafOfModules.unit T.ringCatSheaf).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_unit
  have : SheafOfModules.IsInvertible T.presheaf T.ringCatSheaf.property
      (SheafOfModules.unit T.ringCatSheaf) := Stacks.AlgebraicGeometry.Tag09NY.isInvertible_unit T
  rw [Scheme.Opens.ι_appTop]
  refine restriction_bijective_of_depth_ge_two T (SheafOfModules.unit T.ringCatSheaf)
    (V.ι ''ᵁ ⊤) fun x hx =>
      two_le_depth_stalk_of_isInvertible (SheafOfModules.unit T.ringCatSheaf) x ?_
  rw [Scheme.Opens.ι_image_top] at hx
  exact depth_bound_of_one_lt _ (lt_of_not_ge (mt (hV x) hx))

/-- An isomorphism on rings of global sections gives the universal extension
property for every affine target by naturality of the affinization map. -/
private theorem extend_by_affinization {U X Y : Scheme.{u}} [IsAffine Y]
    (j : U ⟶ X) [IsIso j.appTop] (v : U ⟶ Y) : ∃! φ : X ⟶ Y, j ≫ φ = v := by
  let g := X.toSpecΓ ≫ inv (Spec.map j.appTop) ≫ Spec.map v.appTop ≫ Y.isoSpec.inv
  have restrict : j ≫ g = v := by
    dsimp only [g]
    rw [Scheme.toSpecΓ_naturality_assoc, IsIso.hom_inv_id_assoc,
      ← Category.assoc, ← Scheme.toSpecΓ_naturality]
    change (v ≫ Y.isoSpec.hom) ≫ Y.isoSpec.inv = v
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨g, restrict, fun f hf => ext_of_isAffine ?_⟩
  apply (cancel_mono j.appTop).mp
  rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hf, restrict]

theorem existsUnique_extension_to_affine_of_isIntegrallyClosed_stalk
    {T Y : Scheme.{u}} [IsLocallyNoetherian T]
    (hT : ∀ x : T, IsDomain (T.presheaf.stalk x) ∧ IsIntegrallyClosed (T.presheaf.stalk x))
    [IsAffine Y] (V : T.Opens) (hV : ∀ x : T, ringKrullDim (T.presheaf.stalk x) ≤ 1 → x ∈ V)
    (v : (V : Scheme.{u}) ⟶ Y) :
    ∃! φ : T ⟶ Y, V.ι ≫ φ = v := by
  have bij := Scheme.Opens.bijective_appTop_of_isIntegrallyClosed_stalk hT V hV
  have : IsIso V.ι.appTop := (RingEquiv.ofBijective V.ι.appTop.hom bij).toCommRingCatIso.isIso_hom
  exact extend_by_affinization V.ι v

end AlgebraicGeometry
