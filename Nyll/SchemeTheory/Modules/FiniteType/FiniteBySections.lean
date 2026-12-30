/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Frames.ProjectivePresentationFromFrames
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentationCharts
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentationIso
public import Nyll.SchemeTheory.Modules.Tensor.TensorFrames
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers

/-! # Finite presentations from affine frame covers

On a trivializing open a section is a scalar times a frame. Tensor
products multiply those scalars, so a pure tensor is a frame precisely
where both entries are frames.
-/

open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one irrelevant_le_span_X)

@[expose] public section

open CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.ProjectiveFromSections (resT)

namespace AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
    {L M : X.Modules}

theorem PresentedBySections.changeModule {P : MorphismProperty Scheme.{u}}
    (e : L ≅ M) (h : PresentedBySections P L f) : PresentedBySections P M f := by
  obtain ⟨n, d, hd⟩ := h
  exact ⟨n, d.changeModule e, hd⟩

theorem FiniteBySections.of_iso {M M' : X.Modules} (e : M ≅ M')
    (hM : M.FiniteBySections f) : M'.FiniteBySections f :=
  PresentedBySections.changeModule (P := @IsFinite) e hM

private theorem basis_of_unit {V : X.Opens} {s : Γ(L, ⊤)} (h : IsFrameOn s V)
    (u : Γ(X, V)) (hu : IsUnit u) :
    Function.Bijective fun r : Γ(X, V) => r • (u • resT V s) := by
  simp only [← mul_smul]
  exact (h.bijective le_top le_rfl).comp (IsUnit.isUnit_iff_mulRight_bijective.mp hu)

/-- Testing a pure tensor can recover both frames without choosing
coherent transition functions on any overlaps. -/
theorem IsFrameOn.factors {V : X.Opens} {s x : Γ(L, ⊤)} {t y : Γ(M, ⊤)}
    (hx : IsFrameOn x V) (hy : IsFrameOn y V)
    (h : IsFrameOn (Modules.tensorSections s t) V) :
    IsFrameOn s V ∧ IsFrameOn t V := by
  have both (W : X.Opens) (k : W ≤ V) :
      Function.Bijective (fun a : Γ(X, W) => a • resT W s) ∧
      Function.Bijective (fun a : Γ(X, W) => a • resT W t) := by
    obtain ⟨a, ea⟩ := (hx.bijective le_top k).2 (resT W s)
    obtain ⟨b, eb⟩ := (hy.bijective le_top k).2 (resT W t)
    change a • resT W x = resT W s at ea
    change b • resT W y = resT W t at eb
    have ref := hx.tensorSections hy
    obtain ⟨c, hc, ec⟩ := ref.exists_isUnit_smul_eq h le_top k
    have eq : c = a * b := by
      apply (ref.bijective le_top k).1
      refine ec.trans ?_
      rw [map_homOfLE_tensorSections, map_homOfLE_tensorSections]
      dsimp only
      rw [mul_smul]
      change Modules.tensorSections (resT W s) (resT W t) =
        a • b • Modules.tensorSections (resT W x) (resT W y)
      rw [← ea, ← eb, tensorSections_smul_left, tensorSections_smul_right]
    rw [eq] at hc
    rw [← ea, ← eb]
    exact ⟨basis_of_unit (hx.mono k) a (isUnit_of_mul_isUnit_left hc),
      basis_of_unit (hy.mono k) b (isUnit_of_mul_isUnit_right hc)⟩
  exact ⟨fun W _ k => (both W k).1, fun W _ k => (both W k).2⟩

/-- A proper scheme over an affine base admits a finite presentation
from any cover by maximal affine frame opens. -/
theorem finiteBySections_of_frameCover [IsProper f] {n : ℕ}
    (s : Fin (n + 1) → Γ(L, ⊤)) (U : Fin (n + 1) → X.Opens) (cover : iSup U = ⊤)
    (frame : ∀ i, IsFrameOn (s i) (U i))
    (maximal : ∀ i V, IsFrameOn (s i) V → V ≤ U i)
    (affine : ∀ i, IsAffineOpen (U i)) : L.FiniteBySections f := by
  obtain ⟨d, eq, inside⟩ := exists_projPresentation_of_iSup_eq_top f L n s U cover
    (fun i _ k => (frame i).bijective le_top k)
  have charts (i : Fin (n + 1)) : d.chartOpen i = U i :=
    le_antisymm (maximal i _ (by rw [← eq]; exact d.framing i)) (inside i)
  have : IsProper (d.toProj ≫ ProjSpace.π R n) := by rw [d.toProj_π]; infer_instance
  refine ⟨n, d, IsFinite.iff_isProper_and_isAffineHom.mpr
    ⟨IsProper.of_comp _ (ProjSpace.π R n), ?_⟩⟩
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro p
  have full : iSup (ProjSpace.standardOpen R n) = ⊤ :=
    Proj.iSup_basicOpen_eq_top _ MvPolynomial.X (irrelevant_le_span_X R n)
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (full.ge (show p ∈ ⊤ from trivial))
  refine ⟨_, hi, Proj.isAffineOpen_basicOpen _ _ (X_mem_one R n i) one_pos, ?_⟩
  change IsAffineOpen (d.chartOpen i)
  rw [charts]
  exact affine i

private theorem chart_at {n : ℕ} (d : L.ProjPresentation f n) (x : X) :
    ∃ i, x ∈ d.chartOpen i :=
  Opens.mem_iSup.mp (d.chartOpen_cover.ge (show x ∈ ⊤ from trivial))

theorem FiniteBySections.tensor (hL : L.FiniteBySections f) (hM : M.FiniteBySections f) :
    (L ⊗ M).FiniteBySections f := by
  obtain ⟨n, d, hd⟩ := hL
  obtain ⟨m, e, he⟩ := hM
  have : IsProper f := by rw [← d.toProj_π]; infer_instance
  let I := Fin (n + 1) × Fin (m + 1)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := I)).ne'
  let index : I ≃ Fin (r + 1) := Fintype.equivFinOfCardEq hr
  let openPair (p : I) := d.chartOpen p.1 ⊓ e.chartOpen p.2
  let product (p : I) := tensorSections (d.σ p.1) (e.σ p.2)
  refine finiteBySections_of_frameCover (f := f) (product ∘ index.symm)
    (openPair ∘ index.symm) ?_ ?_ ?_ ?_
  · apply top_unique
    intro x _
    obtain ⟨i, hi⟩ := chart_at d x
    obtain ⟨j, hj⟩ := chart_at e x
    refine Opens.mem_iSup.mpr ⟨index (i, j), ?_⟩
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    exact ⟨hi, hj⟩
  · intro k
    exact ((d.framing (index.symm k).1).mono inf_le_left).tensorSections
      ((e.framing (index.symm k).2).mono inf_le_right)
  · intro k V hk x hx
    obtain ⟨i, hi⟩ := chart_at d x
    obtain ⟨j, hj⟩ := chart_at e x
    let W := V ⊓ openPair (i, j)
    have hw : x ∈ W := ⟨hx, hi, hj⟩
    have left : W ≤ d.chartOpen i := inf_le_right.trans inf_le_left
    have right : W ≤ e.chartOpen j := inf_le_right.trans inf_le_right
    have factors := IsFrameOn.factors ((d.framing i).mono left) ((e.framing j).mono right)
      (s := d.σ (index.symm k).1) (t := e.σ (index.symm k).2) (hk.mono inf_le_left)
    exact ⟨d.le_chartOpen factors.1 hw, e.le_chartOpen factors.2 hw⟩
  · intro k
    let p := index.symm k
    have hd' : IsAffineOpen (d.chartOpen p.1) :=
      (Proj.isAffineOpen_basicOpen _ _ (X_mem_one R n p.1) one_pos).preimage d.toProj
    have he' : IsAffineOpen (e.chartOpen p.2) :=
      (Proj.isAffineOpen_basicOpen _ _ (X_mem_one R m p.2) one_pos).preimage e.toProj
    have diag : IsAffineHom (Limits.pullback.diagonal f) := inferInstance
    exact isAffineHom_diagonal_iff.mp diag ⊤ (isAffineOpen_top _) _ le_top _ le_top hd' he'

theorem FiniteBySections.tensorPow [IsProper f] (hM : M.FiniteBySections f)
    {b : ℕ} (hb : 0 < b) : (M.tensorPow b).FiniteBySections f := by
  change 1 ≤ b at hb
  induction b, hb using Nat.le_induction with
  | base => exact hM.of_iso (Stacks.TensorPowers.oneIso M M).symm
  | succ b _ ih => exact ih.tensor hM

end AlgebraicGeometry.Scheme.Modules
