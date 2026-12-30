/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.KernelPair
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.EndDegree

/-! # The original group law on a multiplication kernel -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
variable (G : RelativeGroupLaw R f)

/-- The underlying original point of a point on the multiplication kernel. -/
abbrev schemeKerPointToBase (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (x : SchemeHomOver t (G.schemeKerStr n)) : SchemeHomOver t f :=
  ((G.torsionSubsetEquivSchemeKerPoints t n).symm x).val

theorem schemeKerPointToBase_injective (n : ℕ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) :
    Function.Injective (G.schemeKerPointToBase n t) := fun _ _ h =>
  (G.torsionSubsetEquivSchemeKerPoints t n).symm.injective (Subtype.ext h)

theorem schemeKerPointToBase_natural (n : ℕ) {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t (G.schemeKerStr n)) :
    G.schemeKerPointToBase n t' (schemeHomOverComp ψ hψ x) =
      schemeHomOverComp ψ hψ (G.schemeKerPointToBase n t x) := by
  apply Subtype.ext
  exact Category.assoc _ _ _

@[simp] theorem schemeKerPointToBase_of_torsion (n : ℕ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (x : G.torsionSubset t n) :
    G.schemeKerPointToBase n t (G.torsionSubsetEquivSchemeKerPoints t n x) = x.val :=
  congrArg Subtype.val ((G.torsionSubsetEquivSchemeKerPoints t n).symm_apply_apply x)

/-- The product of two points killed by the same integer is killed by that integer. -/
theorem mul_mem_torsionSubset (hc : G.IsCommutative) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x y : G.torsionSubset t n) :
    G.mul t x.val y.val ∈ G.torsionSubset t n := by
  let _ : CommGroup (SchemeHomOver t f) := G.pointCommGroup hc t
  have hx : x.val ^ n = 1 := (G.pointGroup_pow_eq_nsmul t x.val n).trans x.property
  have hy : y.val ^ n = 1 := (G.pointGroup_pow_eq_nsmul t y.val n).trans y.property
  change G.nsmul t n (G.mul t x.val y.val) = G.one t
  rw [← G.pointGroup_pow_eq_nsmul]
  change (x.val * y.val) ^ n = 1
  rw [mul_pow, hx, hy, _root_.one_mul]

/-- Inversion preserves the points killed by a fixed integer. -/
theorem inv_mem_torsionSubset {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x : G.torsionSubset t n) :
    G.inv t x.val ∈ G.torsionSubset t n := by
  let _ : Group (SchemeHomOver t f) := G.pointGroup t
  have hx : x.val ^ n = 1 := (G.pointGroup_pow_eq_nsmul t x.val n).trans x.property
  change G.nsmul t n (G.inv t x.val) = G.one t
  rw [← G.pointGroup_pow_eq_nsmul]
  change x.val⁻¹ ^ n = 1
  rw [inv_pow, hx, inv_one]

/-- The relative group law on the actual multiplication kernel, inherited from
its original group law on all test-scheme points. -/
def schemeKerLaw (hc : G.IsCommutative) (n : ℕ) : RelativeGroupLaw R (G.schemeKerStr n) where
  mul t x y := G.torsionSubsetEquivSchemeKerPoints t n
    ⟨G.mul t (G.schemeKerPointToBase n t x) (G.schemeKerPointToBase n t y),
      mul_mem_torsionSubset G hc t n _ _⟩
  one t := G.torsionSubsetEquivSchemeKerPoints t n ⟨G.one t, G.isTorsionPoint_unit t n⟩
  inv t x := G.torsionSubsetEquivSchemeKerPoints t n
    ⟨G.inv t (G.schemeKerPointToBase n t x), inv_mem_torsionSubset G t n _⟩
  mul_assoc t x y z := by simp only [schemeKerPointToBase_of_torsion, G.mul_assoc]
  one_mul t x := by
    simp only [schemeKerPointToBase_of_torsion, G.one_mul, schemeKerPointToBase,
      Subtype.coe_eta, Equiv.apply_symm_apply]
  mul_one t x := by
    simp only [schemeKerPointToBase_of_torsion, G.mul_one, schemeKerPointToBase,
      Subtype.coe_eta, Equiv.apply_symm_apply]
  inv_mul_cancel t x := by simp only [schemeKerPointToBase_of_torsion, G.inv_mul_cancel]
  mul_natural t t' ψ hψ x y := by
    apply G.schemeKerPointToBase_injective n t'
    simp only [schemeKerPointToBase_natural, schemeKerPointToBase_of_torsion, G.mul_natural]

variable (hc : G.IsCommutative) (n : ℕ)

@[simp] theorem schemeKerPointToBase_mul {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (x y : SchemeHomOver t (G.schemeKerStr n)) :
    G.schemeKerPointToBase n t ((G.schemeKerLaw hc n).mul t x y) =
      G.mul t (G.schemeKerPointToBase n t x) (G.schemeKerPointToBase n t y) := by
  simp only [schemeKerLaw, schemeKerPointToBase_of_torsion]

@[simp] theorem schemeKerPointToBase_one {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    G.schemeKerPointToBase n t ((G.schemeKerLaw hc n).one t) = G.one t := by
  simp only [schemeKerLaw, schemeKerPointToBase_of_torsion]

theorem IsCommutative.schemeKerLaw : (G.schemeKerLaw hc n).IsCommutative := by
  intro T t x y
  apply G.schemeKerPointToBase_injective n t
  rw [schemeKerPointToBase_mul, schemeKerPointToBase_mul, hc.mul_comm]

end GoodReductionJacobian.RelativeGroupLaw
