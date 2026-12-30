/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring.Basic
public import Nyll.JacobianVarieties.Picard.Deformation.PicDualNumberDeformationClassSpec
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.StageHom
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverStageBaseChangeIsosStructureSheaf
public import Nyll.SchemeTheory.Modules.Frames.FrameTransitions
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverIsFrameOnPullbackStage
public import Nyll.JacobianVarieties.Picard.LineBundles.ModulesInvertibleIsoUnit
public import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization
public import Nyll.JacobianVarieties.Picard.Deformation.UniqueEqAppLEAddEpsMulAppLE

/-! Frames over the dual numbers and their transition function. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.RelPicard

open Scheme.TwoAffineOpenCover MonoidalCategory
open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsFrameOn_exists_isUnit_map_eq_mul_of_iso_tensorUnit.TwoChartCocycle

noncomputable section

/-- Coordinates on a split first-order thickening. -/
structure InfinitesimalChart {B D : Type u} [CommRing B] [CommRing D]
    (i : B →+* D) (r : D →+* B) (d : D) : Prop where
  /-- Reduction splits the inclusion. -/
  left : Function.LeftInverse r i
  /-- The infinitesimal element reduces to zero. -/
  reduce : r d = 0
  /-- The infinitesimal element has square zero. -/
  square : d * d = 0
  /-- Each element has unique constant and linear coefficients. -/
  unique : Function.Bijective fun p : B × B => i p.1 + d * i p.2

namespace InfinitesimalChart

variable {B D : Type u} [CommRing B] [CommRing D] {i : B →+* D} {r : D →+* B}
  {d : D} (H : InfinitesimalChart i r d)

include H

theorem expand (v : D) : ∃ b, v = i (r v) + d * i b := by
  obtain ⟨⟨a, b⟩, rfl⟩ := H.unique.surjective v
  refine ⟨b, ?_⟩
  change i a + d * i b = i (r (i a + d * i b)) + d * i b
  rw [map_add r, map_mul r, H.left a, H.reduce, zero_mul, add_zero]

theorem squareZero : RingHom.ker r ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  obtain ⟨a, ax⟩ := H.expand x
  obtain ⟨b, by'⟩ := H.expand y
  rw [RingHom.mem_ker] at hx hy
  rw [hx, map_zero, zero_add] at ax
  rw [hy, map_zero, zero_add] at by'
  change x * y = 0
  rw [ax, by', mul_mul_mul_comm, H.square, zero_mul]

/-- Divide the first-order coefficient by the constant term of a unit. -/
theorem factor {v : D} (hv : IsUnit v) : ∃ a, v = i (r v) * (1 + d * i a) := by
  obtain ⟨b, eq⟩ := H.expand v
  obtain ⟨c, hc⟩ := (hv.map r).exists_right_inv
  refine ⟨c * b, eq.trans ?_⟩
  rw [mul_add, mul_one, mul_left_comm (i (r v)) d, ← map_mul, ← mul_assoc, hc, one_mul]

theorem principal {v : D} (hv : r v = 1) : ∃ a, v = 1 + d * i a := by
  obtain ⟨a, eq⟩ := H.expand v
  exact ⟨a, by rwa [hv, map_one] at eq⟩

theorem principal_injective : Function.Injective fun a => 1 + d * i a := by
  intro x y eq
  have same : ((1 : B), x) = (1, y) := H.unique.injective (by
    change i 1 + d * i x = i 1 + d * i y
    rw [map_one]
    exact eq)
  exact congrArg Prod.snd same

end InfinitesimalChart

section

variable {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
  (A : Type u) [CommRing A] [Algebra R A] (V : C.TwoAffineOpenCover)

/-- The cover map induced by reduction modulo the infinitesimal element. -/
abbrev reductionCover := HomOver.stage V c (TrivSqZeroExt.fstHom R A A)

theorem reductionCover_split :
    (reductionCover c A V).hom ≫ (dualNumberThickening A V c).hom = 𝟙 _ := by
  unfold reductionCover dualNumberThickening
  rw [stage_composite]
  exact stage_identity V c

private theorem chart_of_stage
    {U : (pullback c (specMap R A)).Opens}
    {W : (pullback c (specMap R (DualNumber A))).Opens}
    (p : W ≤ (dualNumberThickening A V c).hom ⁻¹ᵁ U)
    (q : U ≤ (reductionCover c A V).hom ⁻¹ᵁ W) :
    let := algebraOfHom (pullback.snd c (specMap R A)) U
    let := algebraOfHom (pullback.snd c (specMap R (DualNumber A))) W
    ∀ e : DualNumber A ⊗[A] Γ(pullback c (specMap R A), U) ≃ₐ[DualNumber A]
        Γ(pullback c (specMap R (DualNumber A)), W),
      (∀ s, e (1 ⊗ₜ[A] s) = ((dualNumberThickening A V c).hom.appLE U W p).hom s) →
      InfinitesimalChart ((dualNumberThickening A V c).hom.appLE U W p).hom
        ((reductionCover c A V).hom.appLE W U q).hom (algebraMap
          (DualNumber A) _ DualNumber.eps) := by
  intro source target e he
  let j := dualNumberThickening A V c
  let k := reductionCover c A V
  refine ⟨?_, ?_, ?_, dualChart_bijective e _ he⟩
  · have split := reductionCover_split c A V
    intro x
    have eq : j.hom.appLE U W p ≫ k.hom.appLE W U q = 𝟙 _ :=
      (k.hom.appLE_comp_appLE j.hom _ _ _ p q).trans
        ((HomOver.same_app split _ le_rfl).trans (HomOver.identity_restriction U))
    exact ConcreteCategory.congr_hom eq x
  · exact (k.appLE_algebraMap q DualNumber.eps).trans (map_zero _)
  · rw [← map_mul, DualNumber.eps_mul_eps, map_zero]

theorem infinitesimal_open
    {U : (pullback c (specMap R A)).Opens}
    {W : (pullback c (specMap R (DualNumber A))).Opens}
    (hU : IsAffineOpen U) (p : (dualNumberThickening A V c).hom ⁻¹ᵁ U = W) :
    let := algebraOfHom (pullback.snd c (specMap R (DualNumber A))) W
    ∃ r : Γ(pullback c (specMap R (DualNumber A)), W) →+* Γ(pullback c (specMap R A), U),
      InfinitesimalChart ((dualNumberThickening A V c).hom.appLE U W p.ge).hom r
        (algebraMap (DualNumber A) _ DualNumber.eps) := by
  intro structureMap
  obtain ⟨e, he⟩ := exists_algEquiv_sections_stage_baseChange_of_isAffineOpen
    c A (DualNumber A) U hU W p
  have q : U ≤ (reductionCover c A V).hom ⁻¹ᵁ W := by
    rw [← p, ← Scheme.Hom.comp_preimage, reductionCover_split, Scheme.Hom.id_preimage]
  exact ⟨_, chart_of_stage c A V p.ge q e he⟩

/-- Include constants on the first chart. -/
abbrev constants0 : (deformationCharts A V c).A0 →+* (deformationCharts (DualNumber A) V c).A0 :=
  ((dualNumberThickening A V c).hom.appLE _ _ (dualNumberThickening A V c).U0_le).hom

/-- Include constants on the second chart. -/
abbrev constants1 : (deformationCharts A V c).A1 →+* (deformationCharts (DualNumber A) V c).A1 :=
  ((dualNumberThickening A V c).hom.appLE _ _ (dualNumberThickening A V c).U1_le).hom

/-- Include constants on the overlap. -/
abbrev constants01 : (deformationCharts A V c).A01 →+* (deformationCharts (DualNumber A) V c).A01 :=
  ((dualNumberThickening A V c).hom.appLE _ _ (dualNumberThickening A V c).inf_le).hom

theorem infinitesimal_charts :
    let k := reductionCover c A V
    let D := deformationCharts (DualNumber A) V c
    InfinitesimalChart (constants0 c A V) (k.hom.appLE _ _ k.U0_le).hom
      (algebraMap (DualNumber A) D.A0 DualNumber.eps) ∧
    InfinitesimalChart (constants1 c A V) (k.hom.appLE _ _ k.U1_le).hom
      (algebraMap (DualNumber A) D.A1 DualNumber.eps) ∧
    InfinitesimalChart (constants01 c A V) (k.hom.appLE _ _ k.inf_le).hom
      (algebraMap (DualNumber A) D.A01 DualNumber.eps) := by
  obtain ⟨s, t, u, hs, ht, hu⟩ := exists_stage_baseChangeIsos_structureSheaf V c A (DualNumber A)
  let j := dualNumberThickening A V c
  let k := reductionCover c A V
  exact ⟨chart_of_stage c A V j.U0_le k.U0_le s hs, chart_of_stage c A V j.U1_le k.U1_le t ht,
    chart_of_stage c A V j.inf_le k.inf_le u hu⟩

end

/-- Use the square-zero criterion on the ring of the open itself. -/
private theorem frame_of_split {X Y : Scheme.{u}} (f : Y ⟶ X)
    (L : X.Modules) (line : Scheme.Modules.IsInvertible L)
    (triv : Nonempty ((Scheme.Modules.pullback f).obj L ≅ 𝟙_ _))
    {U : X.Opens} {W : Y.Opens} (hu : IsAffineOpen U) (hw : IsAffineOpen W)
    (p : W ≤ f ⁻¹ᵁ U) {i : Γ(Y, W) →+* Γ(X, U)} {d : Γ(X, U)}
    (H : InfinitesimalChart i (f.appLE U W p).hom d) :
    ∃ a : Γ(L, U), Scheme.Modules.IsFrameOn a U := by
  have square := IsAffineOpen.SpecMap_appLE_fromSpec f hu hw p
  obtain ⟨j⟩ := trivial_of_split_squareZero _ i H.left H.squareZero
    ((Scheme.Modules.pullback hu.fromSpec).obj L) (line.pullback hu.fromSpec)
    (triv.map fun e => Stacks.Cech.pullbackSquareIso _ _ _ _ square L ≪≫
      (Scheme.Modules.pullback hw.fromSpec).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso _)
  exact Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit U
    (Scheme.Modules.pullbackAlongFactorizationIso _ _ _ hu.isoSpec_hom_fromSpec L ≪≫
      (Scheme.Modules.pullback hu.isoSpec.hom).mapIso j ≪≫ Scheme.Modules.pullbackUnitIso _)

/-- In a trivialized module rescale both frames to give the same section. -/
private theorem chart_rescalings {X : Scheme.{u}} {U V : X.Opens} {N : X.Modules}
    {a : Γ(N, U)} {b : Γ(N, V)} (ha : Scheme.Modules.IsFrameOn a U)
    (hb : Scheme.Modules.IsFrameOn b V) {v : Γ(X, U ⊓ V)}
    (eq : N.presheaf.map (homOfLE inf_le_right).op b =
      v • N.presheaf.map (homOfLE inf_le_left).op a) (e : N ≅ 𝟙_ _) :
    ∃ (x : Γ(X, U)) (y : Γ(X, V)), IsUnit x ∧ IsUnit y ∧
      X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op y * v =
        X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op x := by
  obtain ⟨x, hx, ax⟩ := ha.exists_isUnit_smul_eq
    ((Scheme.Modules.isFrameOn_unitSection (U := U) U).map_iso e.symm) le_rfl le_rfl
  obtain ⟨y, hy, by'⟩ := hb.exists_isUnit_smul_eq
    ((Scheme.Modules.isFrameOn_unitSection (U := V) V).map_iso e.symm) le_rfl le_rfl
  simp only [map_le_refl] at ax by'
  refine ⟨x, y, hx, hy, (ha inf_le_left inf_le_left).1 ?_⟩
  have natural {Z : X.Opens} (j : U ⊓ V ≤ Z) :
      N.presheaf.map (homOfLE j).op (e.inv.app Z (Scheme.Modules.unitSection Z)) =
        e.inv.app _ (Scheme.Modules.unitSection _) := by
    have h : e.inv.app _ ((𝟙_ X.Modules).presheaf.map (homOfLE j).op
      (Scheme.Modules.unitSection Z)) =
        N.presheaf.map (homOfLE j).op (e.inv.app Z (Scheme.Modules.unitSection Z)) :=
      PresheafOfModules.naturality_apply e.inv.val _ _
    rw [← h, Scheme.Modules.map_unitSection]
  change (X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op y * v) •
    N.presheaf.map (homOfLE inf_le_left).op a =
    X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op x •
      N.presheaf.map (homOfLE inf_le_left).op a
  rw [mul_smul, ← eq, ← Scheme.Modules.map_smul, ← Scheme.Modules.map_smul, ax, by']
  exact (natural inf_le_right).trans (natural inf_le_left).symm

theorem exists_isFrameOn_and_map_eq_oneAddEpsMul_smul_of_nonempty_pullback_iso_unit
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
    (A : Type u) [CommRing A] [Algebra R A] (𝒲 : C.TwoAffineOpenCover)
    (N : (Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R (DualNumber A))).Modules)
    (hN : Scheme.Modules.IsInvertible N)
    (h0 : Nonempty ((Scheme.Modules.pullback (RelPicard.baseChangeSnd c (dualNumberReductionOver R
      A))).obj N ≅
      SheafOfModules.unit.{u} (Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R
        A)).ringCatSheaf)) :
    ∃ (e₀ : Γ(N, (𝒲.pullback c (DualNumber A)).U0)) (e₁ : Γ(N, (𝒲.pullback c (DualNumber A)).U1))
      (g : ((𝒲.pullback c A).cover (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A))).A01),
      Scheme.Modules.IsFrameOn e₀ (𝒲.pullback c (DualNumber A)).U0 ∧
      Scheme.Modules.IsFrameOn e₁ (𝒲.pullback c (DualNumber A)).U1 ∧
      N.presheaf.map (homOfLE inf_le_right).op e₁ =
        (show Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R (DualNumber A)),
            (𝒲.pullback c (DualNumber A)).U0 ⊓ (𝒲.pullback c (DualNumber A)).U1) from oneAddEpsMul
              A 𝒲 c g) •
          N.presheaf.map (homOfLE inf_le_left).op e₀ := by
  let i := dualNumberThickening A 𝒲 c
  let r := reductionCover c A 𝒲
  let D := deformationCharts (DualNumber A) 𝒲 c
  let B := deformationCharts A 𝒲 c
  let V := 𝒲.pullback c (DualNumber A)
  let W := 𝒲.pullback c A
  obtain ⟨h, k, m⟩ := infinitesimal_charts c A 𝒲
  obtain ⟨a, ha⟩ := frame_of_split r.hom N hN h0 V.isAffineOpen_U0 W.isAffineOpen_U0 r.U0_le h
  obtain ⟨b, hb⟩ := frame_of_split r.hom N hN h0 V.isAffineOpen_U1 W.isAffineOpen_U1 r.U1_le k
  obtain ⟨v, hv⟩ := (ha inf_le_left inf_le_left).2 (N.presheaf.map (homOfLE inf_le_right).op b)
  dsimp only at hv
  obtain ⟨a', b', ha', hb', eq⟩ :=
    r.exists_isFrameOn_pullback_of_map_eq_smul N a b ha hb v hv.symm
  obtain ⟨x, y, hx, hy, rel⟩ := chart_rescalings ha' hb' eq h0.some
  change B.ρ1 y * r.map01 v = B.ρ0 x at rel
  obtain ⟨z, hz⟩ := (hx.map B.ρ0).exists_right_inv
  change D.A01 at v
  let w := constants01 c A 𝒲 (B.ρ1 y) * v * constants01 c A 𝒲 z
  have norm : (r.hom.appLE _ _ r.inf_le).hom w = 1 := by
    unfold w
    erw [map_mul, map_mul, m.left _, m.left _]
    exact (congrArg (· * z) rel).trans hz
  obtain ⟨t, ht⟩ := m.principal norm
  have ratio : D.ρ1 (constants1 c A 𝒲 y) * v =
      oneAddEpsMul A 𝒲 c t * D.ρ0 (constants0 c A 𝒲 x) := by
    change D.ρ1 (i.map1 y) * v = _ * D.ρ0 (i.map0 x)
    erw [← i.map01_ρ1, ← i.map01_ρ0]
    change constants01 c A 𝒲 (B.ρ1 y) * v = _ * constants01 c A 𝒲 (B.ρ0 x)
    rw [show oneAddEpsMul A 𝒲 c t = w from ht.symm]
    unfold w
    erw [mul_assoc _ (constants01 c A 𝒲 z), ← map_mul, mul_comm z, hz, map_one, mul_one]
  refine ⟨_, _, t, isFrameOn_unit_smul ha _ (hx.map (constants0 c A 𝒲)),
    isFrameOn_unit_smul hb _ (hy.map (constants1 c A 𝒲)), ?_⟩
  erw [Scheme.Modules.map_smul, Scheme.Modules.map_smul, ← hv, smul_smul, smul_smul]
  exact congrArg (fun z : Γ(pullback c (specMap R (DualNumber A)), V.U0 ⊓ V.U1) =>
    z • N.presheaf.map (homOfLE inf_le_left).op a) ratio

end

end AlgebraicGeometry.RelPicard
