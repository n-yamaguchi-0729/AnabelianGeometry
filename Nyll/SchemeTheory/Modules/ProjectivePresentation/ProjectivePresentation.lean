/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheafCocycle
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjOfPolynomialOneVariable

/-! # Presentations in standard projective coordinates

Each coordinate gives a frame on the preimage of its chart. The regular
ratios of the twisting sheaf specify how the sections are related there.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Scheme.Modules

variable {X : Scheme.{u}} {R : Type u} [CommRing R]

/-- Framing on every smaller open, with the test open explicit. -/
abbrev FramesBelow {L : X.Modules} (s : Γ(L, ⊤)) (U : X.Opens) : Prop :=
  ∀ V : X.Opens, V ≤ U → Function.Bijective fun a : Γ(X, V) =>
    a • (L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s : Γ(L, V))

/-- A projective morphism equipped with compatible global generators. -/
structure ProjPresentation (M : X.Modules) (f : X ⟶ Spec (.of R)) (N : ℕ) where
  /-- Global sections giving the homogeneous coordinates. -/
  σ : Fin (N + 1) → Γ(M, ⊤)
  /-- The morphism to projective space defined by the presentation. -/
  toProj : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
  /-- The projective morphism lies over the prescribed base map. -/
  toProj_π : toProj ≫ ProjSpace.π R N = f
  /-- The corresponding coordinate frames the module on each chart. -/
  frame : ∀ i, FramesBelow (σ i) (toProj ⁻¹ᵁ ProjSpace.standardOpen R N i)
  /-- Coordinate ratios carry one local frame to the other sections. -/
  app_ratio_smul : ∀ i j,
    toProj.app (ProjSpace.standardOpen R N i) (ProjSpace.coordinateRatioSection R N i j) •
      M.presheaf.map (homOfLE (le_top : toProj ⁻¹ᵁ ProjSpace.standardOpen R N i ≤ ⊤)).op (σ i) =
      M.presheaf.map (homOfLE (le_top : toProj ⁻¹ᵁ ProjSpace.standardOpen R N i ≤ ⊤)).op (σ j)

/-- Impose a morphism property on some presentation, allowing the
number of coordinates to vary. -/
def PresentedBySections (P : MorphismProperty Scheme.{u}) (M : X.Modules)
    (f : X ⟶ Spec (.of R)) : Prop :=
  ∃ n, ∃ d : M.ProjPresentation f n, P d.toProj

/-- A presentation by sections with a finite map to projective space. -/
def FiniteBySections (M : X.Modules) (f : X ⟶ Spec (.of R)) : Prop :=
  PresentedBySections @IsFinite M f

/-- A presentation by sections inducing a closed immersion. -/
def ClosedImmersionBySections (M : X.Modules) (f : X ⟶ Spec (.of R)) : Prop :=
  PresentedBySections @IsClosedImmersion M f

end Scheme.Modules

namespace ProjSpace

variable (R : Type u) [CommRing R]

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 1) R

/-- The affine chart ring is canonically the coefficient ring. -/
def awayZeroEval : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 0) →+* R :=
  ((ProjectiveSpace.oneVariableFromZeroEquiv R).symm.trans
    (grad0Equiv R 0).symm).toRingHom

/-- The zero-dimensional projection is an isomorphism over every ring. -/
def projectionZeroIso : Proj 𝒜 ≅ Spec (.of R) := by
  have := ProjectiveSpace.isIso_toSpecZero_oneVariable R
  exact asIso (Proj.toSpecZero 𝒜 ≫ Spec.map (grad0Equiv R 0).toCommRingCatIso.hom)

/-- The inverse of the projection from projective zero-space. -/
def pointOfProjZero : Spec (.of R) ⟶ Proj 𝒜 := (projectionZeroIso R).inv

theorem pointOfProjZero_π : pointOfProjZero R ≫ π R 0 = 𝟙 _ :=
  (projectionZeroIso R).inv_hom_id

theorem pointOfProjZero_preimage_basicOpen :
    pointOfProjZero R ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X 0) = ⊤ := by
  rw [ProjectiveSpace.oneVariable_basicOpen_X_zero_eq_top, Scheme.Hom.preimage_top]

end ProjSpace

namespace Scheme.Modules

/-- The global section one of the unit module. -/
def unitOne (X : Scheme.{u}) :
    Γ((SheafOfModules.unit X.ringCatSheaf : X.Modules), (⊤ : X.Opens)) :=
  unitSection (X := X) ⊤

/-- The single section of the trivial bundle works over any base map. -/
def ProjPresentation.unitOver {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) :
    ProjPresentation (SheafOfModules.unit X.ringCatSheaf : X.Modules) f 0 where
  σ _ := unitOne X
  toProj := f ≫ ProjSpace.pointOfProjZero R
  toProj_π := by rw [Category.assoc, ProjSpace.pointOfProjZero_π, Category.comp_id]
  frame _ V _ := (isFrameOn_unitSection (X := X) (U := ⊤) V).bijective le_top le_rfl
  app_ratio_smul i j := by
    rw [show j = i by omega, ProjSpace.coordinateRatioSection_self, map_one, one_smul]

/-- The one-coordinate presentation of the unit module over an affine base. -/
def ProjPresentation.unitSpec (R : Type u) [CommRing R] :
    ProjPresentation (SheafOfModules.unit (Spec (.of R)).ringCatSheaf : (Spec (.of R)).Modules)
      (𝟙 (Spec (.of R))) 0 :=
  ProjPresentation.unitOver _

end Scheme.Modules
end AlgebraicGeometry

end
