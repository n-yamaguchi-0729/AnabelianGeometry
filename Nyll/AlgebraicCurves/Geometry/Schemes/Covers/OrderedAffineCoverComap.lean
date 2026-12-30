/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafConstructions

/-! # Extending scalars on an ordered cover

Use the same inverse image as the module presheaf constructions. The
order is unchanged, so every face is indexed by the original tuple.
-/

@[expose] public noncomputable section

universe u
open CategoryTheory

namespace AlgebraicGeometry.Scheme
open TwoAffineOpenCover

variable {X Y : Scheme.{u}} {R : Type u} [CommRing R]

namespace OrderedAffineCover

variable (𝒰 : X.OrderedAffineCover)
variable (π : X ⟶ Spec (.of R)) (A : Type u) [CommRing A] [Algebra R A]

local notation "p" => Limits.pullback.fst π (specMap R A)

/-- The ordered affine cover induced by base change. -/
abbrev baseChange : (Limits.pullback π (specMap R A)).OrderedAffineCover :=
  have := isAffineHom_fst π A
  𝒰.preimage p

theorem baseChange_inter {i : ℕ} (s : 𝒰.Idx i) :
    (𝒰.baseChange π A).inter s = p ⁻¹ᵁ 𝒰.inter s := by
  have := isAffineHom_fst π A
  exact 𝒰.preimage_inter p s

end OrderedAffineCover

namespace TwoAffineOpenCover

variable (𝒱 : X.TwoAffineOpenCover)

theorem toOrderedAffineCover_inverseImage (g : Y ⟶ X) [IsAffineHom g] :
    (𝒱.inverseImage g).toOrderedAffineCover = 𝒱.toOrderedAffineCover.preimage g := by
  unfold toOrderedAffineCover OrderedAffineCover.preimage
  congr 2
  funext i
  obtain ⟨j⟩ := i
  fin_cases j <;> rfl

theorem toOrderedAffineCover_pullback (π : X ⟶ Spec (.of R)) (A : Type u)
    [CommRing A] [Algebra R A] :
    (𝒱.pullback π A).toOrderedAffineCover = 𝒱.toOrderedAffineCover.baseChange π A :=
  @toOrderedAffineCover_inverseImage _ _ 𝒱 _ (isAffineHom_fst π A)

end TwoAffineOpenCover
end AlgebraicGeometry.Scheme
