/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricFiberMarkedTransport
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverGeometricSquare

/-! # Comparing the open and proper specialization paths -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups

namespace AnabelianGeometry.WeightFiltration

private theorem pointTransport_pointedHom
    {P D : Scheme} {Ω : Type} [Field Ω]
    (d : P ⟶ D) (y : Spec (.of Ω) ⟶ P) (z : Spec (.of Ω) ⟶ D)
    (h : y ≫ d = z) (v : π₁ᵉᵗ(y)) :
    continuousConjAut (eqToIso (congrArg fiber h)) (fundamentalGroupHom d y v) =
      pointedFundamentalGroupHom d y z h v := by
  subst z
  rfl

/-- The path induced on the proper total model at the two specified points. -/
def properSpecializationPath {O D : Scheme} (o : O ⟶ D)
    {Ω Λ : Type} [Field Ω] [Field Λ]
    (x : Spec (.of Ω) ⟶ O) (y : Spec (.of Λ) ⟶ O)
    (xP : Spec (.of Ω) ⟶ D) (yP : Spec (.of Λ) ⟶ D)
    (hx : xP = x ≫ o) (hy : yP = y ≫ o) (t : fiber x ≅ fiber y) :
    fiber xP ≅ fiber yP :=
  eqToIso (congrArg fiber hx) ≪≫ fiberIsoPushAlong o x y t ≪≫
    (eqToIso (congrArg fiber hy)).symm

/-- Pushing the chosen path from the open total model to the proper model
identifies the two specialized representatives at the original points. -/
theorem properSpecializationPath_representative
    {X Y P Q O D : Scheme}
    (g : X ⟶ O) (b : Y ⟶ O) (o : O ⟶ D)
    (aη : X ⟶ P) (aₛ : Y ⟶ Q) (dη : P ⟶ D) (dₛ : Q ⟶ D)
    (hη : g ≫ o = aη ≫ dη) (hₛ : b ≫ o = aₛ ≫ dₛ)
    {Ω Λ : Type} [Field Ω] [Field Λ]
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y)
    (t : fiber (x ≫ g) ≅ fiber (y ≫ b)) :
    let hx : (x ≫ aη) ≫ dη = (x ≫ g) ≫ o := (Category.assoc x aη dη).trans
      ((congrArg (fun f => x ≫ f) hη.symm).trans (Category.assoc x g o).symm)
    let hy : (y ≫ aₛ) ≫ dₛ = (y ≫ b) ≫ o := (Category.assoc y aₛ dₛ).trans
      ((congrArg (fun f => y ≫ f) hₛ.symm).trans (Category.assoc y b o).symm)
    let tP := properSpecializationPath o (x ≫ g) (y ≫ b)
      ((x ≫ aη) ≫ dη) ((y ≫ aₛ) ≫ dₛ) hx hy t
    ∀ v : π₁ᵉᵗ(x),
      (continuousConjAut (eqToIso (congrArg fiber hy))).symm
        (fundamentalGroupHom o (y ≫ b) (continuousConjAut t (fundamentalGroupHom g x v))) =
      continuousConjAut tP (fundamentalGroupHom dη (x ≫ aη)
        (fundamentalGroupHom aη x v)) := by
  intro hx hy tP v
  let c₀ := eqToIso (congrArg fiber hx)
  let c₁ := (eqToIso (congrArg fiber hy)).symm
  have hs : c₀.conjAut (fundamentalGroupHom dη (x ≫ aη) (fundamentalGroupHom aη x v)) =
      fundamentalGroupHom o (x ≫ g) (fundamentalGroupHom g x v) := by
    have h := pointedFundamentalGroupHom_cover_commutes o aη g dη hη.symm
      x (x ≫ g) (x ≫ aη) ((x ≫ g) ≫ o) rfl rfl hx rfl
    exact (pointTransport_pointedHom dη (x ≫ aη) ((x ≫ g) ≫ o) hx _).trans
      (DFunLike.congr_fun h v)
  change c₁.conjAut
    (fundamentalGroupHom o (y ≫ b) (t.conjAut (fundamentalGroupHom g x v))) =
    (c₀ ≪≫ fiberIsoPushAlong o (x ≫ g) (y ≫ b) t ≪≫ c₁).conjAut
      (fundamentalGroupHom dη (x ≫ aη) (fundamentalGroupHom aη x v))
  rw [Iso.trans_conjAut, Iso.trans_conjAut, hs]
  exact congrArg c₁.conjAut
    ((fundamentalGroupHom_conjAut o (x ≫ g) (y ≫ b) t (fundamentalGroupHom g x v)).symm)

end AnabelianGeometry.WeightFiltration
