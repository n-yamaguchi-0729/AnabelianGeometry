/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation

/-! # Rational representatives of torsion divisors

Keep the unit witnessing a principal multiple with its divisor. A Weil
datum consists of two such representatives subject to the incidence
condition on their finite supports. Either representative may be changed
independently of the other.
-/

@[expose] public section

noncomputable section

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {n : ℕ}

variable (K F) in
/-- A divisor with rational support whose multiple is principal. -/
structure WeilRepresentative (n : ℕ) where
  /-- The divisor representing the torsion class. -/
  divisor : Divisor K F
  /-- A function cutting out the multiple of the divisor. -/
  witness : Fˣ
  /-- The order of the function at each place equals the scaled coefficient. -/
  orders : ∀ v : Place K F, v.ord witness = (n : ℤ) * divisor v
  /-- All places in the support are rational. -/
  split : ∀ v ∈ divisor.support, v.IsRational

namespace WeilRepresentative

variable (a b : WeilRepresentative K F n)

/-- A sum of divisor representatives is represented by the product of the units. -/
def combine : WeilRepresentative K F n where
  divisor := a.divisor + b.divisor
  witness := a.witness * b.witness
  orders v := by
    rw [Units.val_mul, v.ord_mul a.witness.ne_zero b.witness.ne_zero, a.orders, b.orders,
      add_apply, mul_add]
  split v hv := by
    classical
    exact (Finset.mem_union.mp (Finsupp.support_add hv)).elim (a.split v) (b.split v)

theorem regular (v : Place K F) (h : v ∉ a.divisor.support) : v.ord a.witness = 0 :=
  (a.orders v).trans (by rw [Finsupp.notMem_support_iff.mp h, mul_zero])

/-- Evaluate the witnessing function as a unit on the complementary support. -/
def evaluate (apart : Disjoint a.divisor.support b.divisor.support) : Kˣ :=
  Units.mk0 (Divisor.evalFun (a.witness : F) b.divisor)
    (Divisor.evalFun_ne_zero_of_ord_eq_zero a.witness.ne_zero b.split fun v hv =>
      a.regular v fun ha => Finset.disjoint_left.mp apart ha hv)

end WeilRepresentative

variable (K F) in
/-- Two representatives with disjoint support for computing the Weil pairing. -/
structure WeilDatum (n : ℕ) where
  /-- Representative in the first argument. -/
  left : WeilRepresentative K F n
  /-- Representative in the second argument. -/
  right : WeilRepresentative K F n
  /-- Disjointness ensures that both evaluations are defined and nonzero. -/
  apart : Disjoint left.divisor.support right.divisor.support

namespace WeilDatum

variable (d : WeilDatum K F n)

/-- Divisor in the first argument. -/
abbrev D₁ := d.left.divisor
/-- Divisor in the second argument. -/
abbrev D₂ := d.right.divisor
/-- Function for the first divisor. -/
abbrev f₁ : F := d.left.witness
/-- Function for the second divisor. -/
abbrev f₂ : F := d.right.witness

theorem f₁_ne_zero : d.f₁ ≠ 0 := d.left.witness.ne_zero
theorem f₂_ne_zero : d.f₂ ≠ 0 := d.right.witness.ne_zero

theorem ord_f₁ (v : Place K F) : v.ord d.f₁ = (n : ℤ) * d.D₁ v := d.left.orders v
theorem ord_f₂ (v : Place K F) : v.ord d.f₂ = (n : ℤ) * d.D₂ v := d.right.orders v

theorem disjoint (v : Place K F) : d.D₁ v = 0 ∨ d.D₂ v = 0 := by
  by_cases h : v ∈ d.D₁.support
  · exact Or.inr (Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp d.apart h))
  exact Or.inl (Finsupp.notMem_support_iff.mp h)

theorem rational (v : Place K F) (h : d.D₁ v ≠ 0 ∨ d.D₂ v ≠ 0) : v.IsRational :=
  h.elim (fun hv => d.left.split v (Finsupp.mem_support_iff.mpr hv))
    (fun hv => d.right.split v (Finsupp.mem_support_iff.mpr hv))

/-- Assemble representatives from pointwise order and support checks. -/
def ofOrders (D E : Divisor K F) (f g : F) (hf : f ≠ 0) (hg : g ≠ 0)
    (a : ∀ v : Place K F, v.ord f = (n : ℤ) * D v)
    (b : ∀ v : Place K F, v.ord g = (n : ℤ) * E v)
    (avoid : ∀ v, D v = 0 ∨ E v = 0)
    (rat : ∀ v, D v ≠ 0 ∨ E v ≠ 0 → v.IsRational) : WeilDatum K F n :=
  ⟨⟨D, Units.mk0 f hf, a, fun v h => rat v (.inl (Finsupp.mem_support_iff.mp h))⟩,
    ⟨E, Units.mk0 g hg, b, fun v h => rat v (.inr (Finsupp.mem_support_iff.mp h))⟩,
    Finset.disjoint_left.mpr fun {v} h k =>
      (avoid v).elim (Finsupp.mem_support_iff.mp h) (Finsupp.mem_support_iff.mp k)⟩

/-- Exchange the two representatives. -/
def symm : WeilDatum K F n := ⟨d.right, d.left, d.apart.symm⟩

/-- Evaluate the first function on the second divisor. -/
def cross : Kˣ := d.left.evaluate d.right d.apart

/-- The Weil pairing as a ratio of divisor evaluations. -/
def pairing : K := Divisor.evalFun d.f₁ d.D₂ / Divisor.evalFun d.f₂ d.D₁

theorem pairing_ne_zero : d.pairing ≠ 0 := div_ne_zero d.cross.ne_zero d.symm.cross.ne_zero

theorem symm_pairing : d.symm.pairing = d.pairing⁻¹ := (inv_div _ _).symm

/-- Add the first representatives while keeping the common second representative. -/
def addLeft (e : WeilDatum K F n) (h : d.D₂ = e.D₂) (_ : d.f₂ = e.f₂) :
    WeilDatum K F n := by
  classical
  refine ⟨d.left.combine e.left, d.right, Finset.disjoint_left.mpr ?_⟩
  intro v hv hw
  have same : v ∈ e.D₂.support := h ▸ (show v ∈ d.D₂.support from hw)
  exact (Finset.mem_union.mp (Finsupp.support_add hv)).elim
    (fun k => Finset.disjoint_left.mp d.apart k hw)
    (fun k => Finset.disjoint_left.mp e.apart k same)

end WeilDatum

end AlgebraicCurve

end
