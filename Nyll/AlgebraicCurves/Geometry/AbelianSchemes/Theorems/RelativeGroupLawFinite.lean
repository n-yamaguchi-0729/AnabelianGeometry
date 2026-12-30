/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.ProperFiniteFibre

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.EndDegree
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.KernelPair
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Action

/-! # Recovering finite fibres from a finite group kernel -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra

universe u

namespace GoodReductionJacobian.RelativeGroupLaw

/-- If the projections from the self-product factor through a finite
family over the second coordinate, every set-theoretic fibre is finite. -/
private theorem finiteFibres {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (a b : Z ⟶ X) [IsFinite b] (δ : pullback f f ⟶ Z)
    (first : δ ≫ a = pullback.fst f f) (second : δ ≫ b = pullback.snd f f)
    (y : Y) : (f ⁻¹' {y}).Finite := by
  rcases Set.eq_empty_or_nonempty (f ⁻¹' {y}) with empty | ⟨x, hx⟩
  · rw [empty]
    exact Set.finite_empty
  refine ((b.finite_preimage_singleton x).image a).subset ?_
  intro u hu
  obtain ⟨z, left, right⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := f)
    u x ((show f u = y from hu).trans (show f x = y from hx).symm)
  refine ⟨δ z, show b (δ z) = x from ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, second, right]
  · rw [← Scheme.Hom.comp_apply, first, left]

theorem isFinite_of_isFinite_endKerStr
    (K : Type u) [Field K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K)) [IsProper f]
    (L : RelativeGroupLaw K f) (β : SchemeHomOver f f)
    (hβ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) β =
        L.mul t (NeronModelInfra.schemeHomOverComp x β) (NeronModelInfra.schemeHomOverComp y β))
    [IsFinite (L.endKerStr β)] :
    IsFinite β.val := by
  have : IsProper (β.val ≫ f) := β.property.symm ▸ (inferInstance : IsProper f)
  refine (isFinite_iff_isProper_and_forall_finite_preimage_singleton β.val).mpr
    ⟨IsProper.of_comp _ f, ?_⟩
  let p := pullback.fst β.val β.val
  let q := pullback.snd β.val β.val
  let t := q ≫ f
  have triangle : p ≫ f = t := by
    have eq := congrArg (fun z => z ≫ f) (pullback.condition (f := β.val) (g := β.val))
    simp only [Category.assoc, β.property] at eq
    exact eq
  let x : SchemeHomOver t f := ⟨p, triangle⟩
  let y : SchemeHomOver t f := ⟨q, rfl⟩
  have equal : NeronModelInfra.schemeHomOverComp x β = NeronModelInfra.schemeHomOverComp y β :=
    Subtype.ext pullback.condition
  have hom : L.IsHom L β := hβ
  let d := L.mul t x (L.inv t y)
  have kernel : NeronModelInfra.schemeHomOverComp d β = L.one t := by
    unfold d
    rw [hom.mul, hom.inv, equal, L.mul_inv_cancel]
  let u := (L.unitKernelPointEquiv β t).symm ⟨d, kernel⟩
  let i := L.endKerι β
  have ui : u.val ≫ i = d.val := L.unitKernelPointEquiv_symm_comp_fst β t ⟨d, kernel⟩
  have fin : IsFinite (i ≫ f) := by
    rw [show i ≫ f = L.endKerStr β from L.endKerι_comp_base β]
    infer_instance
  let δ := pullback.lift u.val q (show u.val ≫ i ≫ f = q ≫ f by
    rw [← Category.assoc, ui, d.property])
  refine finiteFibres β.val (L.action i) (pullback.snd (i ≫ f) f) δ ?_ (pullback.lift_snd _ _ _)
  have over : δ ≫ actionSource f i = t := by
    unfold δ
    rw [actionSource, pullback.lift_snd_assoc]
  have first : GoodReductionJacobian.schemeHomOverComp δ over (L.actionFstPoint i) = d := by
    apply Subtype.ext
    unfold δ
    rw [GoodReductionJacobian.schemeHomOverComp_coe, actionFstPoint_coe,
      pullback.lift_fst_assoc, ui]
  have second : GoodReductionJacobian.schemeHomOverComp δ over (L.actionSndPoint i) = y :=
    Subtype.ext (pullback.lift_snd _ _ _)
  have eq := L.mul_natural _ t δ over (L.actionFstPoint i) (L.actionSndPoint i)
  rw [first, second] at eq
  unfold d at eq
  rw [ L.mul_assoc, L.inv_mul_cancel, L.mul_one] at eq
  exact congrArg Subtype.val eq

end GoodReductionJacobian.RelativeGroupLaw
