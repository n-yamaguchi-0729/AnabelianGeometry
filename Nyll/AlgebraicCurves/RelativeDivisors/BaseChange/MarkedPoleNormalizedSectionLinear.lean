/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.MarkedPoleRiemannRoch
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf

/-! # Linearity of the actual marked-complement normalization -/

/-! # Linearity of the actual marked pole section function -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_exists_unique_section_of_pullbackSection_closedCover.AlgebraicGeometry
open Scheme.Modules.GlueSect

namespace AnabelianGeometry.WeightFiltration

/-- Restriction followed by evaluation in the canonical frame on the
marked complement is linear over the given curve base. -/
def markedPoleSectionLinear
    {R : Type u} [CommRing R] {X : Scheme.{u}}
    (c : X ⟶ Spec (.of R)) (I : X.IdealSheafData) (hI : I.IsInvertible) :
    let : Module R Γ(I.invModule, ⊤) := moduleSectionsOfHom c I.invModule ⊤
    let : Algebra R Γ(X, I.supportComplement) := algebraOfHom c I.supportComplement
    Γ(I.invModule, ⊤) →ₗ[R] Γ(X, I.supportComplement) := by
  intro sourceModule chartAlgebra
  let U := I.supportComplement
  let M := I.invModule
  let r : U ≤ ⊤ := le_top
  letI : Module R Γ(M, U) := moduleSectionsOfHom c M U
  haveI : IsScalarTower R Γ(X, U) Γ(M, U) := isScalarTower_sections c M U
  let restrict := restrictSections c M r
  let t := M.presheaf.map (homOfLE r).op (gsec I.invModuleSection)
  have hSpec (m : Γ(M, ⊤)) : markedPoleSectionFunction I hI m • t = restrict m :=
    markedPoleSectionFunction_spec I hI m
  have hInjective : Function.Injective fun x : Γ(X, U) => x • t :=
    (canonicalSection_frame_on_complement I hI le_top le_rfl).1
  refine { toFun := markedPoleSectionFunction I hI, map_add' := ?_, map_smul' := ?_ }
  · intro x y
    apply hInjective
    change markedPoleSectionFunction I hI (x + y) • t =
      (markedPoleSectionFunction I hI x + markedPoleSectionFunction I hI y) • t
    rw [add_smul, hSpec, hSpec, hSpec, map_add]
  · intro a x
    apply hInjective
    change markedPoleSectionFunction I hI (a • x) • t =
      (a • markedPoleSectionFunction I hI x) • t
    rw [smul_assoc, hSpec, hSpec, map_smul]

/-- The linear comparison retains the original normalized function. -/
@[simp] theorem markedPoleSectionLinear_apply
    {R : Type u} [CommRing R] {X : Scheme.{u}} (c : X ⟶ Spec (.of R))
    (I : X.IdealSheafData) (hI : I.IsInvertible) (m : Γ(I.invModule, ⊤)) :
    markedPoleSectionLinear c I hI m = markedPoleSectionFunction I hI m := rfl

end AnabelianGeometry.WeightFiltration
