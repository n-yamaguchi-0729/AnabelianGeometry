/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
import Mathlib.Algebra.Module.Submodule.Equiv
import StacksFrontier.Topology.Sheaves.Cohomology.CechKunneth.Complex

/-! Čech cohomology on a cover by two affine opens. -/

public section

open CategoryTheory Opposite

noncomputable section

universe u

namespace AlgebraicGeometry

namespace Scheme.TwoAffineOpenCover

variable {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover)

local notation "K" => 𝒱.toOrderedAffineCover

/-- The degree-zero index of a chart. -/
@[expose] def idx0 (i : ULift.{u} (Fin 2)) : (K).Idx 0 :=
  ⟨fun _ => i, fun a b h => by omega⟩

/-- The degree-one index of the intersection of both charts. -/
@[expose] def idx01 : (K).Idx 1 :=
  ⟨ULift.up, fun _ _ h => h⟩

theorem eq_idx0 (s : (K).Idx 0) : s = 𝒱.idx0 (s.val 0) :=
  Subtype.ext (funext fun j => congrArg s.val (show j = 0 by omega))

theorem eq_idx01 (s : (K).Idx 1) : s = 𝒱.idx01 := by
  have h : (s.val 0).down < (s.val 1).down := s.property (show (0 : Fin 2) < 1 by decide)
  have h0 : (s.val 0).down = 0 := by omega
  have h1 : (s.val 1).down = 1 := by omega
  apply Subtype.ext
  funext j
  apply ULift.ext
  fin_cases j
  · exact h0
  · exact h1

theorem inter_idx0 (i : ULift.{u} (Fin 2)) : (K).inter (𝒱.idx0 i) = (K).U i := by
  change (⨅ _ : Fin 1, (K).U i) = (K).U i
  exact iInf_const

private theorem inter_idx01 (s : (K).Idx 1) : (K).inter s = 𝒱.U0 ⊓ 𝒱.U1 := by
  rw [𝒱.eq_idx01 s]
  exact le_antisymm (le_inf ((K).inter_le _ 0) ((K).inter_le _ 1))
    (le_iInf fun j => by
      fin_cases j
      · exact inf_le_left
      · exact inf_le_right)

theorem inter_le_inf (s : (K).Idx 1) : (K).inter s ≤ 𝒱.U0 ⊓ 𝒱.U1 := (inter_idx01 𝒱 s).le

theorem inf_le_inter (s : (K).Idx 1) : 𝒱.U0 ⊓ 𝒱.U1 ≤ (K).inter s := (inter_idx01 𝒱 s).ge

private theorem isEmpty_idx_of_two_le {i : ℕ} (hi : 2 ≤ i) : IsEmpty ((K).Idx i) :=
  ⟨fun s => by
    have h := Fintype.card_le_of_injective
      (show Fin (i + 1) → ULift.{u} (Fin 2) from s.val) s.property.injective
    simp only [Fintype.card_fin, Fintype.card_ulift] at h
    omega⟩

end Scheme.TwoAffineOpenCover

namespace OModulePresheaf

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover)
  {c : X ⟶ Spec (.of R)} (F : OModulePresheaf c)

local notation "K" => 𝒱.toOrderedAffineCover

/-- Transport of sections along an equality of open subsets. -/
@[expose] def resEq {U V : X.Opens} (h : U = V) : F.obj V ≃ₗ[R] F.obj U where
  toLinearMap := F.res h.le
  invFun := F.res h.ge
  left_inv x := (F.res_res h.ge h.le x).trans (F.res_refl_apply V x)
  right_inv x := (F.res_res h.le h.ge x).trans (F.res_refl_apply U x)

/-- Projection of a pair of sections onto the chart indexed by `i`. -/
@[expose] def pickₗ (i : ULift.{u} (Fin 2)) : F.obj 𝒱.U0 × F.obj 𝒱.U1 →ₗ[R] F.obj ((K).U i) := by
  rcases i with ⟨i⟩
  refine Fin.cases (motive := fun j : Fin 2 => F.obj 𝒱.U0 × F.obj 𝒱.U1 →ₗ[R]
    F.obj ((K).U ⟨j⟩)) (LinearMap.fst R (F.obj 𝒱.U0) (F.obj 𝒱.U1)) (fun j => ?_) i
  have hj : j = 0 := by omega
  subst j
  exact LinearMap.snd R (F.obj 𝒱.U0) (F.obj 𝒱.U1)

/-- Select the component corresponding to the given chart. -/
@[expose] def pick (p : F.obj 𝒱.U0 × F.obj 𝒱.U1) (i : ULift.{u} (Fin 2)) : F.obj ((K).U i) :=
  F.pickₗ 𝒱 i p

theorem pick_add (p q : F.obj 𝒱.U0 × F.obj 𝒱.U1) (i : ULift.{u} (Fin 2)) :
    F.pick 𝒱 (p + q) i = F.pick 𝒱 p i + F.pick 𝒱 q i := map_add _ _ _

theorem pick_smul (r : R) (p : F.obj 𝒱.U0 × F.obj 𝒱.U1) (i : ULift.{u} (Fin 2)) :
    F.pick 𝒱 (r • p) i = r • F.pick 𝒱 p i := map_smul _ _ _

/-- Evaluate a zero-cochain on the two charts. -/
@[expose] def cochainZeroTo : F.cochain K 0 →ₗ[R] F.obj 𝒱.U0 × F.obj 𝒱.U1 :=
  (LinearMap.comp (F.res (𝒱.inter_idx0 ⟨0⟩).ge) (LinearMap.proj (𝒱.idx0 ⟨0⟩))).prod
    (LinearMap.comp (F.res (𝒱.inter_idx0 ⟨1⟩).ge) (LinearMap.proj (𝒱.idx0 ⟨1⟩)))

/-- Assemble chart sections into a zero-cochain. -/
@[expose] def cochainZeroOf : F.obj 𝒱.U0 × F.obj 𝒱.U1 →ₗ[R] F.cochain K 0 :=
  LinearMap.pi fun s => (F.res ((K).inter_le s 0)).comp (F.pickₗ 𝒱 (s.val 0))

private def degreeZeroEquiv : F.cochain K 0 ≃ₗ[R] F.obj 𝒱.U0 × F.obj 𝒱.U1 where
  toLinearMap := F.cochainZeroTo 𝒱
  invFun := F.cochainZeroOf 𝒱
  left_inv x := by
    funext s
    have hs := 𝒱.eq_idx0 s
    generalize s.val 0 = i at hs
    subst s
    rcases i with ⟨i⟩
    fin_cases i
    · exact (F.res_res _ _ _).trans (F.res_refl_apply _ _)
    · exact (F.res_res _ _ _).trans (F.res_refl_apply _ _)
  right_inv x := by
    apply Prod.ext
    · exact (F.res_res _ _ _).trans (F.res_refl_apply _ _)
    · exact (F.res_res _ _ _).trans (F.res_refl_apply _ _)

/-- Evaluate a one-cochain on the overlap. -/
@[expose] def cochainOneTo : F.cochain K 1 →ₗ[R] F.obj (𝒱.U0 ⊓ 𝒱.U1) :=
  (F.res (𝒱.inf_le_inter 𝒱.idx01)).comp (LinearMap.proj 𝒱.idx01)

/-- Form a one-cochain from an overlap section. -/
@[expose] def cochainOneOf : F.obj (𝒱.U0 ⊓ 𝒱.U1) →ₗ[R] F.cochain K 1 :=
  LinearMap.pi fun s => F.res (𝒱.inter_le_inf s)

private def degreeOneEquiv : F.cochain K 1 ≃ₗ[R] F.obj (𝒱.U0 ⊓ 𝒱.U1) where
  toLinearMap := F.cochainOneTo 𝒱
  invFun := F.cochainOneOf 𝒱
  left_inv x := funext fun s => by
    rw [𝒱.eq_idx01 s]
    exact (F.res_res _ _ _).trans (F.res_refl_apply _ _)
  right_inv x := (F.res_res _ _ _).trans (F.res_refl_apply _ _)

private def baseSections : X.Opensᵒᵖ ⥤ ModuleCat.{u} R where
  obj V := ModuleCat.of R (F.obj V.unop)
  map f := ModuleCat.ofHom (F.res (leOfHom f.unop))
  map_id V := ModuleCat.hom_ext (F.res_refl V.unop)
  map_comp f g := ModuleCat.hom_ext (F.res_comp (leOfHom g.unop) (leOfHom f.unop))

private theorem restriction_face (x : F.cochain K 0) {s t : (K).Idx 0} (h : s = t)
    {W : X.Opens} (hs : W ≤ (K).inter s) (ht : W ≤ (K).inter t) :
    F.res hs (x s) = F.res ht (x t) := by
  let eval (v : Fin (0 + 1) → (K).ι) : (baseSections F).obj
      (op (Stacks.CechKunneth.inter (K).U v)) := x ⟨v, fun a b hlt => by omega⟩
  exact Stacks.CechKunneth.res_congr (baseSections F) (congrArg Subtype.val h) eval hs ht

private theorem map_cechDiff :
    (F.twoChartSections 𝒱).cechDiff ∘ₗ (F.cochainZeroTo 𝒱) =
      (F.cochainOneTo 𝒱) ∘ₗ F.d K 0 := by
  apply LinearMap.ext
  intro x
  change (F.twoChartSections 𝒱).cechDiff (F.cochainZeroTo 𝒱 x) =
    F.res (𝒱.inf_le_inter 𝒱.idx01) (F.d K 0 x 𝒱.idx01)
  erw [TwoChartCech.Sections.cechDiff_apply]
  change F.res inf_le_right (F.res _ (x (𝒱.idx0 ⟨1⟩))) -
      F.res inf_le_left (F.res _ (x (𝒱.idx0 ⟨0⟩))) = F.res _ (F.d K 0 x 𝒱.idx01)
  rw [F.d_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    ← sub_eq_add_neg]
  erw [map_sub]
  have face0 : (K).face 𝒱.idx01 0 = 𝒱.idx0 ⟨1⟩ := by
    apply Subtype.ext
    funext j
    exact congrArg (fun t => ((K).face 𝒱.idx01 0).val t) (show j = 0 by omega)
  have face1 : (K).face 𝒱.idx01 1 = 𝒱.idx0 ⟨0⟩ := by
    apply Subtype.ext
    funext j
    exact congrArg (fun t => ((K).face 𝒱.idx01 1).val t) (show j = 0 by omega)
  erw [F.res_res, F.res_res, F.res_res, F.res_res]
  exact congrArg₂ (fun a b : F.obj (𝒱.U0 ⊓ 𝒱.U1) => a - b)
    (restriction_face 𝒱 F x face0.symm _ _)
    (restriction_face 𝒱 F x face1.symm _ _)

/-- The degree-zero cocycles of the ordered cover are the compatible chart sections. -/
def twoChartH0Equiv : F.H0 K ≃ₗ[R] (F.twoChartSections 𝒱).H0 := by
  let e := degreeZeroEquiv 𝒱 F
  refine e.ofSubmodules _ _ ?_
  rw [Submodule.map_equiv_eq_comap_symm, ← LinearMap.ker_comp,
    ← LinearEquiv.ker_comp (degreeOneEquiv 𝒱 F)]
  apply congrArg LinearMap.ker
  apply LinearMap.ext
  intro x
  have h := LinearMap.congr_fun (map_cechDiff 𝒱 F) (e.symm x)
  change (F.twoChartSections 𝒱).cechDiff (e (e.symm x)) =
    (degreeOneEquiv 𝒱 F) (F.d K 0 (e.symm x)) at h
  exact h.symm.trans (congrArg _ (e.apply_symm_apply x))

/-- The zeroth cohomology equivalence takes the original two chart restrictions. -/
theorem twoChartH0Equiv_apply (z : F.H0 K) :
    (F.twoChartH0Equiv 𝒱 z).val = F.cochainZeroTo 𝒱 z.val := by rfl

/-- First cohomology of the ordered cover is the cokernel of the two-chart differential. -/
def twoChartHSuccZeroEquiv : F.HSucc K 0 ≃ₗ[R] (F.twoChartSections 𝒱).H1 := by
  have : IsEmpty ((K).Idx 2) := Scheme.TwoAffineOpenCover.isEmpty_idx_of_two_le 𝒱 le_rfl
  have ht : LinearMap.ker (F.d K 1) = ⊤ := LinearMap.ker_eq_top.mpr
    (LinearMap.ext fun _ => Subsingleton.elim _ _)
  let e := degreeOneEquiv 𝒱 F
  refine Submodule.Quotient.equiv _ _ ((LinearEquiv.ofTop _ ht).trans e) ?_
  have hr : (LinearMap.range (F.d K 0)).map e.toLinearMap =
      LinearMap.range (F.twoChartSections 𝒱).cechDiff := by
    rw [← LinearMap.range_comp]
    change LinearMap.range ((F.cochainOneTo 𝒱) ∘ₗ F.d K 0) = _
    rw [← map_cechDiff 𝒱 F]
    exact LinearMap.range_comp_of_range_eq_top _ (degreeZeroEquiv 𝒱 F).range
  rw [← hr]
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.val, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, ht.ge (Submodule.mem_top)⟩, hz, rfl⟩

theorem cechFinite_toOrderedAffineCover_iff
    (F : OModulePresheaf c) (𝒱 : X.TwoAffineOpenCover) :
    F.CechFinite 𝒱.toOrderedAffineCover ↔
      Module.Finite R (F.twoChartSections 𝒱).H0 ∧ Module.Finite R (F.twoChartSections 𝒱).H1 := by
  constructor
  · rintro ⟨h0, hpos⟩
    have := hpos 0
    exact ⟨Module.Finite.equiv (twoChartH0Equiv 𝒱 F),
      Module.Finite.equiv (F.twoChartHSuccZeroEquiv 𝒱)⟩
  · rintro ⟨h0, h1⟩
    refine ⟨Module.Finite.equiv (twoChartH0Equiv 𝒱 F).symm, fun i => ?_⟩
    cases i with
    | zero => exact Module.Finite.equiv (F.twoChartHSuccZeroEquiv 𝒱).symm
    | succ i =>
      have : IsEmpty (𝒱.toOrderedAffineCover.Idx (i + 2)) :=
        Scheme.TwoAffineOpenCover.isEmpty_idx_of_two_le 𝒱 (by omega)
      have : Subsingleton (F.cochain 𝒱.toOrderedAffineCover (i + 2)) := inferInstance
      have : Subsingleton (F.HSucc 𝒱.toOrderedAffineCover (i + 1)) := Quot.Subsingleton
      exact Module.Finite.of_finite

end OModulePresheaf

end AlgebraicGeometry
