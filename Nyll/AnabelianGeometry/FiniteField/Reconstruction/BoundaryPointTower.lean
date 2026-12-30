/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryCount
public import Nyll.AnabelianGeometry.FiniteField.RayClass.JacobianPointTowerGluing
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.PointModel
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Common fields of definition for the actual geometric boundary points -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GeneralizedJacobian NeronModelInfra
open AnabelianGeometry.FiniteField

namespace EtaleFundamentalGroups.Tame

variable {k κ : Type} [Field k] [Field κ] [Algebra k κ]
  {C X : Scheme} (c : C ⟶ Spec (.of k)) (j : X ⟶ C)

local notation "T[" E "]" => Over.mk (Spec.algebraMap k E)

/-- Scalar extension on the boundary retains the map from the spectrum,
and hence the chosen embedding of the residue field. -/
noncomputable def originalBoundaryPointExtension (E : IntermediateField k κ)
    (P : GeometricBoundaryPoint k E c j) : GeometricBoundaryPoint k κ c j :=
  ⟨overHomToSchemeHomOver (intermediateFieldPointMap E ≫ schemeHomOverToOverHom P.val), by
    change P.val.val ((intermediateFieldPointMap E).left (IsLocalRing.closedPoint κ)) ∉ Set.range j
    rw [Subsingleton.elim (α := ↥(Spec (.of E)))
      ((intermediateFieldPointMap E).left (IsLocalRing.closedPoint κ))
      (IsLocalRing.closedPoint E)]
    exact P.property⟩

/-- Distinct points remain distinct, even if their images in the original
compactification are the same closed point. -/
theorem originalBoundaryPointExtension_injective (E : IntermediateField k κ) :
    Function.Injective (originalBoundaryPointExtension c j E) := by
  intro P Q h
  apply Subtype.ext
  apply (triangleEquiv (Spec.algebraMap k E) c).injective
  apply intermediateFieldPointMap_comp_injective E
  exact congrArg (fun x : GeometricBoundaryPoint k κ c j => schemeHomOverToOverHom x.val) h

variable [Algebra.IsAlgebraic k κ] [GeometricallyIntegral c] [SmoothOfRelativeDimension 1 c]
  [IsProper c] [IsOpenImmersion j] [Nonempty X]

/-- There is a finite level beyond which every geometric boundary point
comes from a unique boundary point, including when the boundary is empty. -/
theorem exists_finiteField_boundaryPoints_bijective :
    ∃ E : IntermediateField k κ, FiniteDimensional k E ∧
      ∀ F : IntermediateField k κ, E ≤ F →
        Function.Bijective (originalBoundaryPointExtension c j F) := by
  have : Finite (GeometricBoundaryPoint k κ c j) := finite_geometricBoundaryPoint k κ c j
  have liftPoint (P : GeometricBoundaryPoint k κ c j) :=
    exists_finiteIntermediateField_point k κ c P.val.val P.val.property
  let L (P : GeometricBoundaryPoint k κ c j) := (liftPoint P).choose
  have : ∀ P, FiniteDimensional k (L P) := fun P => (liftPoint P).choose_spec.1
  refine ⟨iSup L, IntermediateField.finiteDimensional_iSup_of_finite (t := L), ?_⟩
  intro F hF
  refine ⟨originalBoundaryPointExtension_injective c j F, ?_⟩
  intro P
  have hL : L P ≤ F := (le_iSup L P).trans hF
  obtain ⟨p, hp, h⟩ := (liftPoint P).choose_spec.2
  let Q : T[L P] ⟶ Over.mk c := Over.homMk p hp
  let R := intermediateFieldPointInclusion hL ≫ Q
  have he : intermediateFieldPointMap F ≫ R = schemeHomOverToOverHom P.val :=
    (intermediateFieldPointMap_comp_inclusion_assoc hL Q).trans (Over.OverMorphism.ext h)
  have hr : R.left (IsLocalRing.closedPoint F) ∉ Set.range j := by
    have hpoint := congrArg
      (fun x : T[κ] ⟶ Over.mk c => x.left (IsLocalRing.closedPoint κ)) he
    change R.left ((intermediateFieldPointMap F).left (IsLocalRing.closedPoint κ)) =
      P.val.val (IsLocalRing.closedPoint κ) at hpoint
    rw [Subsingleton.elim (α := ↥(Spec (.of F)))
      ((intermediateFieldPointMap F).left (IsLocalRing.closedPoint κ))
      (IsLocalRing.closedPoint F)] at hpoint
    rw [hpoint]
    exact P.property
  exact ⟨⟨overHomToSchemeHomOver R, hr⟩, Subtype.ext (Subtype.ext (congrArg Over.Hom.left he))⟩

end EtaleFundamentalGroups.Tame
