/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ProjectiveLine.SchemeRigidity
public import Nyll.SchemeTheory.ProjectiveSpace.PuncturedProjectiveLineBaseChange

/-!
# The recovered projective map in the original coordinates

Undoing both normalizations gives the same geometric open map in its
original charts and carries the original matched projective points.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace
open AnabelianGeometry.ProjectiveLine

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

variable (κ : Type) [Field κ] [IsAlgClosed κ]

/-- Composition of the linear representatives gives the composition of
actual projective scheme morphisms over an algebraically closed field. -/
theorem pairLinearCoordinateIso_trans_hom
    (F G : (κ × κ) ≃ₗ[κ] (κ × κ)) :
    (pairLinearCoordinateIso (F.trans G)).hom =
      (pairLinearCoordinateIso F).hom ≫ (pairLinearCoordinateIso G).hom := by
  let f := (pairLinearCoordinateIso F).hom
  let g := (pairLinearCoordinateIso G).hom
  have hf : f ≫ π κ 1 = π κ 1 := linearCoordinateIso_hom_comp_π (finCoordinateEquiv F)
  have hg : g ≫ π κ 1 = π κ 1 := linearCoordinateIso_hom_comp_π (finCoordinateEquiv G)
  apply projectiveLine_hom_ext κ _ _
    (linearCoordinateIso_hom_comp_π (finCoordinateEquiv (F.trans G)))
    ((Category.assoc f g (π κ 1)).trans ((congrArg (f ≫ ·) hg).trans hf))
  intro p
  change (pairLinearCoordinateIso (F.trans G)).hom (projectiveRationalPoint p) =
    (pairLinearCoordinateIso G).hom ((pairLinearCoordinateIso F).hom (projectiveRationalPoint p))
  have hF := pairLinearCoordinateIso_projectiveRationalPoint F p
  have hG := pairLinearCoordinateIso_projectiveRationalPoint G (projectiveLinearEquiv F p)
  have hFG := pairLinearCoordinateIso_projectiveRationalPoint (F.trans G) p
  have hFG' := congrArg projectiveRationalPoint
    (Equiv.congr_fun (projectiveLinearEquiv_trans F G) p)
  exact hFG.trans (hFG'.trans (hG.symm.trans (congrArg (pairLinearCoordinateIso G).hom hF.symm)))

/-- The same recovered map, expressed in the original charts, carries every
original label prescribed before normalization. -/
theorem projectiveNormalization_undo_reconstruction
    {X Y : Scheme} (J : X ≅ Y)
    (j₁ j₁' : X ⟶ projectiveLineScheme κ) (j₂ j₂' : Y ⟶ projectiveLineScheme κ)
    (F G H : (κ × κ) ≃ₗ[κ] (κ × κ))
    (h₁ : j₁' = j₁ ≫ (pairLinearCoordinateIso F).hom)
    (h₂ : j₂' = j₂ ≫ (pairLinearCoordinateIso G).hom)
    (hJ : J.hom ≫ j₂' = j₁' ≫ (pairLinearCoordinateIso H).hom)
    {ι : Type} (x y : ι → Projectivization κ (κ × κ))
    (hxy : ∀ v, projectiveLinearEquiv H (projectiveLinearEquiv F (x v)) =
      projectiveLinearEquiv G (y v)) :
    let K := (F.trans H).trans G.symm
    J.hom ≫ j₂ = j₁ ≫ (pairLinearCoordinateIso K).hom ∧
      ∀ v, projectiveLinearEquiv K (x v) = y v := by
  intro K
  have hK : K.trans G = F.trans H := by
    apply LinearEquiv.ext
    intro v
    exact G.apply_symm_apply ((F.trans H) v)
  let f := (pairLinearCoordinateIso F).hom
  let g := (pairLinearCoordinateIso G).hom
  let h := (pairLinearCoordinateIso H).hom
  let t := (pairLinearCoordinateIso K).hom
  have hcomp : t ≫ g = f ≫ h := by
    exact (pairLinearCoordinateIso_trans_hom κ K G).symm.trans
      ((congrArg (fun L => (pairLinearCoordinateIso L).hom) hK).trans
        (pairLinearCoordinateIso_trans_hom κ F H))
  constructor
  · apply (cancel_mono g).mp
    calc
      (J.hom ≫ j₂) ≫ g = J.hom ≫ j₂' :=
        (Category.assoc J.hom j₂ g).trans (congrArg (J.hom ≫ ·) h₂.symm)
      _ = j₁' ≫ h := hJ
      _ = j₁ ≫ f ≫ h :=
        (congrArg (· ≫ h) h₁).trans (Category.assoc j₁ f h)
      _ = (j₁ ≫ t) ≫ g :=
        (congrArg (j₁ ≫ ·) hcomp.symm).trans (Category.assoc j₁ t g).symm
  · intro v
    apply (projectiveLinearEquiv G).injective
    calc
      projectiveLinearEquiv G (projectiveLinearEquiv K (x v)) =
          projectiveLinearEquiv (K.trans G) (x v) :=
        (Equiv.congr_fun (projectiveLinearEquiv_trans K G) (x v)).symm
      _ = projectiveLinearEquiv (F.trans H) (x v) :=
        congrArg (fun L => projectiveLinearEquiv L (x v)) hK
      _ = projectiveLinearEquiv G (y v) :=
        (Equiv.congr_fun (projectiveLinearEquiv_trans F H) (x v)).trans (hxy v)

end AnabelianGeometry.WeightFiltration
