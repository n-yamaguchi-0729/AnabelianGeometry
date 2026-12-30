/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Projective.InvertibleTensorPow
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.HomTensorPowThreeSupportZeroSchemeIdealEq
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Frames.InvertibleIsFrameOnApp
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleGenericPointNotMemSupportZeroSchemeIdeal

import Mathlib.Topology.JacobsonSpace

/-! # Three translates avoiding a prescribed point -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TopologicalSpace
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry

section

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (.of k))
  [IsProper t] [IsIntegral X] [GrpObj (Over.mk t)]

local notation "Pt" => (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t)

/-- The two open conditions on the second parameter can be tested independently.
Their intersection contains the generic point, hence contains a rational point. -/
private theorem avoidThree (D : Set X) (closed : IsClosed D) (miss : genericPoint X ∉ D)
    (u : Pt) :
    let ev := fun p : Pt => p.left.base (IsLocalRing.closedPoint k)
    ∃ a b : Pt, ev (u * a) ∉ D ∧ ev (u * b) ∉ D ∧ ev (u * (a * b)⁻¹) ∉ D := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace t
  let ev := fun p : Pt => p.left.base (IsLocalRing.closedPoint k)
  have rational (W : Set X) (op : IsOpen W) (mem : genericPoint X ∈ W) :
      ∃ p : Pt, ev p ∈ W := by
    obtain ⟨x, hx, h⟩ := nonempty_inter_closedPoints (show W.Nonempty from ⟨_, mem⟩)
      op.isLocallyClosed
    have c := mem_closedPoints_iff.mp h
    refine ⟨Over.homMk (pointOfClosedPoint t x c) (pointOfClosedPoint_comp t x c), ?_⟩
    change (pointOfClosedPoint t x c).base (IsLocalRing.closedPoint k) ∈ W
    erw [pointOfClosedPoint_apply t x c]
    exact hx
  obtain ⟨w, hw⟩ := rational Dᶜ closed.isOpen_compl miss
  let a := u⁻¹ * w
  have good : ev (u * a) ∉ D := by
    unfold a
    rw [mul_inv_cancel_left]
    exact hw
  let const (x : Pt) := CartesianMonoidalCategory.toUnit (Over.mk t) ≫ x
  have evalConst (p x : Pt) : p ≫ const x = x := by
    have id : CartesianMonoidalCategory.toUnit (Over.mk (𝟙 (Spec (.of k)))) = 𝟙 _ :=
      Subsingleton.elim _ _
    unfold const
    rw [← Category.assoc, CartesianMonoidalCategory.comp_toUnit, id, Category.id_comp]
  let f := const u * 𝟙 (Over.mk t)
  let g := const u * (const a * 𝟙 (Over.mk t))⁻¹
  have first (p : Pt) : p ≫ f = u * p := by
    unfold f
    rw [MonObj.comp_mul, evalConst, Category.comp_id]
  have last (p : Pt) : p ≫ g = u * (a * p)⁻¹ := by
    unfold g
    rw [MonObj.comp_mul, evalConst, GrpObj.comp_inv, MonObj.comp_mul, evalConst, Category.comp_id]
  let W (m : Over.mk t ⟶ Over.mk t) := m.left.base ⁻¹' Dᶜ
  have op (m) : IsOpen (W m) := closed.isOpen_compl.preimage m.left.base.hom.continuous
  have generic (m) (p : Pt) (h : ev (p ≫ m) ∉ D) : genericPoint X ∈ W m :=
    ((genericPoint_spec X).mem_open_set_iff (op m)).mpr ⟨ev p, trivial, h⟩
  have hf := generic f a (by rw [first]; exact good)
  have hg := generic g (a⁻¹ * a⁻¹) (by rw [last, mul_inv_cancel_left, inv_inv]; exact good)
  obtain ⟨b, hb, hc⟩ := rational (W f ∩ W g) ((op f).inter (op g)) ⟨hf, hg⟩
  refine ⟨a, b, good, ?_, ?_⟩
  · rw [← first]
    exact hb
  · rw [← last]
    exact hc

end

theorem Scheme.Modules.exists_isFrameOn_tensorPow_three_of_forall_nonempty_pullback_tensor_iso
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [IsProper t] [IsIntegral X] [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)]
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (hsq : ∀ x y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t,
      Nonempty (
        (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫
          x)).left).obj L ⊗
        (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫
          y)).left).obj L ≅
        (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫
          (x * y))).left).obj L ⊗
        L))
    (θ : 𝟙_ X.Modules ⟶ L) (hθ : θ ≠ 0) :
    ∃ (N : ℕ) (σ : Fin (N + 1) → Γ(L.tensorPow 3, ⊤)) (U : Fin (N + 1) → X.Opens),
      iSup U = ⊤ ∧ ∀ i, Scheme.Modules.IsFrameOn (σ i) (U i) := by
  classical
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace t
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace t
  let H := 𝟙_ X.Modules ⟶ L.tensorPow 3
  let U (s : H) : X.Opens :=
    ⟨((Scheme.Modules.zeroSchemeIdeal s).support : Set X)ᶜ,
      (Scheme.Modules.zeroSchemeIdeal s).support.isClosed.isOpen_compl⟩
  have atClosed (x : X) (hx : IsClosed ({x} : Set X)) : ∃ s, x ∈ U s := by
    let u : Over.mk (𝟙 (Spec (.of k))) ⟶ Over.mk t :=
      Over.homMk (pointOfClosedPoint t x hx) (pointOfClosedPoint_comp t x hx)
    obtain ⟨a, b, ha, hb, hc⟩ := avoidThree t _ (Scheme.Modules.zeroSchemeIdeal θ).support.isClosed
      (hL.genericPoint_notMem_support_zeroSchemeIdeal θ hθ) u
    obtain ⟨s, hs⟩ := Scheme.Modules.exists_hom_tensorPow_three_support_zeroSchemeIdeal_eq
      k t L hL hsq θ a b
    have shift (p : Over.mk (𝟙 (Spec (.of k))) ⟶ Over.mk t) :
        (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ p)).left.base x =
          (u * p).left.base (IsLocalRing.closedPoint k) := by
      have eq : u ≫ (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ p)) =
          u * p := by
        rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc,
          CartesianMonoidalCategory.comp_toUnit,
          show CartesianMonoidalCategory.toUnit (Over.mk (𝟙 (Spec (.of k)))) = 𝟙 _ from
            Subsingleton.elim _ _, Category.id_comp]
      have atX : u.left.base (IsLocalRing.closedPoint k) = x := pointOfClosedPoint_apply t x hx _
      rw [← eq, Over.comp_left, ← atX]
      rfl
    refine ⟨s, ?_⟩
    change x ∉ ((Scheme.Modules.zeroSchemeIdeal s).support : Set X)
    rw [hs]
    simp only [Set.mem_union, Set.mem_preimage, shift]
    exact fun h => h.elim (fun h' => h'.elim ha hb) hc
  have covers : Set.univ ⊆ ⋃ s, (U s : Set X) := by
    intro x _
    by_contra missing
    obtain ⟨z, hz, closed⟩ := nonempty_inter_closedPoints
      (show (⋃ s, (U s : Set X))ᶜ.Nonempty from ⟨x, missing⟩)
      (isOpen_iUnion fun s => (U s).isOpen).isClosed_compl.isLocallyClosed
    exact hz (Set.mem_iUnion.mpr (atClosed z (mem_closedPoints_iff.mp closed)))
  obtain ⟨F, finite⟩ := isCompact_univ.elim_finite_subcover (fun s => (U s : Set X))
    (fun s => (U s).isOpen) covers
  have index (x : X) : ∃ i : ↥F, x ∈ U i.val := by
    obtain ⟨s, h⟩ := Set.mem_iUnion.mp (finite (Set.mem_univ x))
    obtain ⟨hs, hx⟩ := Set.mem_iUnion.mp h
    exact ⟨⟨s, hs⟩, hx⟩
  obtain ⟨i, _⟩ := index (genericPoint X)
  have pos : 0 < F.card := Finset.card_pos.mpr ⟨i.val, i.property⟩
  let e := (F.equivFinOfCardEq (Nat.succ_pred_eq_of_pos pos).symm).symm
  refine ⟨F.card.pred, fun j => (e j).val.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1),
    fun j => U (e j).val, ?_, fun j => ?_⟩
  · apply top_unique
    intro x _
    obtain ⟨r, hr⟩ := index x
    exact Opens.mem_iSup.mpr ⟨e.symm r, by rw [e.apply_symm_apply]; exact hr⟩
  · exact (hL.tensorPow 3).isFrameOn_app_of_disjoint_support_zeroSchemeIdeal _ _ disjoint_compl_left

end AlgebraicGeometry
