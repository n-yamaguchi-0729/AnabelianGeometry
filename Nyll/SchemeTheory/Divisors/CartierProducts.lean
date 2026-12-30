/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Divisors.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Regular.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Finite sums of effective Cartier divisors

On a common affine neighbourhood, flat restriction preserves the regularity
of each local defining equation. Their product is again a non-zero-divisor
and generates the product ideal sheaf. This constructs the effective Cartier
property for arbitrary finite products, including the empty divisor.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}}

theorem isRegular_restrict {U V : X.affineOpens} (hVU : V ≤ U)
    (a : Γ(X, U.val)) (ha : IsRegular a) :
    IsRegular ((X.presheaf.map (homOfLE (X := X.Opens) hVU).op).hom a) := by
  let f : Γ(X, U.val) →+* Γ(X, V.val) :=
    (X.presheaf.map (homOfLE (X := X.Opens) hVU).op).hom
  let : Algebra Γ(X, U.val) Γ(X, V.val) := f.toAlgebra
  have hflat : f.Flat := by
    have h := Scheme.Hom.flat_appLE (𝟙 X) U.property V.property hVU
    change f.Flat at h
    exact h
  have : Module.Flat Γ(X, U.val) Γ(X, V.val) := hflat
  have hregular := IsSMulRegular.of_flat (S := Γ(X, V.val)) ha.left
  change IsSMulRegular Γ(X, V.val) (f a) at hregular
  exact (Commute.isRegular_iff (Commute.all (f a))).mpr hregular

/-- Multiplying two effective Cartier ideals at a point gives an effective
Cartier ideal there, with the product of the restricted defining equations. -/
theorem IsEffectiveCartierAt.mul {I J : X.IdealSheafData} {x : X}
    (hI : I.IsEffectiveCartierAt x) (hJ : J.IsEffectiveCartierAt x) :
    (I * J).IsEffectiveCartierAt x := by
  obtain ⟨U, hxU, a, ha, hIa⟩ := hI
  obtain ⟨V, hxV, b, hb, hJb⟩ := hJ
  obtain ⟨W, hW, hxW, hWUV⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (U := U.val ⊓ V.val) (x := x) ⟨hxU, hxV⟩
  let T : X.affineOpens := ⟨W, hW⟩
  have hTU : T ≤ U := hWUV.trans inf_le_left
  have hTV : T ≤ V := hWUV.trans inf_le_right
  let f : Γ(X, U.val) →+* Γ(X, T.val) := (X.presheaf.map (homOfLE (X := X.Opens) hTU).op).hom
  let g : Γ(X, V.val) →+* Γ(X, T.val) := (X.presheaf.map (homOfLE (X := X.Opens) hTV).op).hom
  refine ⟨T, hxW, f a * g b,
    (isRegular_restrict hTU a ha).mul (isRegular_restrict hTV b hb), ?_⟩
  have hI' : I.ideal T = Ideal.span {f a} := by
    rw [← I.map_ideal hTU, hIa, Ideal.map_span, Set.image_singleton]
    rfl
  have hJ' : J.ideal T = Ideal.span {g b} := by
    rw [← J.map_ideal hTV, hJb, Ideal.map_span, Set.image_singleton]
    rfl
  change I.ideal T * J.ideal T = Ideal.span {f a * g b}
  rw [hI', hJ', Ideal.span_singleton_mul_span_singleton]

/-- The product ideal represents the sum of two effective Cartier divisors. -/
theorem IsEffectiveCartier.mul {I J : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier) :
    (I * J).IsEffectiveCartier :=
  fun x => (hI x).mul (hJ x)

/-- Finite products of effective Cartier ideal sheaves are effective Cartier. -/
theorem isEffectiveCartier_finset_prod {ι : Type*} (s : Finset ι)
    (I : ι → X.IdealSheafData) (hI : ∀ i ∈ s, (I i).IsEffectiveCartier) :
    (∏ i ∈ s, I i).IsEffectiveCartier := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty]
      exact isEffectiveCartier_top
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact (hI i (Finset.mem_insert_self i s)).mul
        (ih (fun j hj => hI j (Finset.mem_insert_of_mem hj)))

end AlgebraicGeometry.Scheme.IdealSheafData
