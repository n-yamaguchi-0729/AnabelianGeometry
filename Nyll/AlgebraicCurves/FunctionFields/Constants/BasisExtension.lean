/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Flat.Basic
import StacksFrontier.RingTheory.Spectrum.Prime.IrreducibleFibres

/-! # Linear disjointness from independent coordinates -/

public section

namespace AlgebraicCurve

open scoped TensorProduct
open MvPolynomial

variable {k F E T ι : Type*} [Field k] [Field F] [Field E] [Field T]
    [Algebra k F] [Algebra k E] [Algebra E T] [Algebra k T] [IsScalarTower k E T]

/-- Algebraicity over an arbitrary coordinate ring survives
embedding in any larger algebra which contains its coordinates. -/
theorem algebraic_over_generators {s : Set F} [Algebra.IsAlgebraic (Algebra.adjoin k s) F]
    {R : Type*} [CommRing R] [Nontrivial R] [Algebra k R] [Algebra E R] [IsScalarTower k E R]
    (j : F →ₐ[k] R) (A : Subalgebra E R) (hx : ∀ x ∈ s, j x ∈ A) (y : F) :
    IsAlgebraic A (j y) := by
  let B := Algebra.adjoin k s
  have h : B ≤ (A.restrictScalars k).comap j := Algebra.adjoin_le hx
  let i : B →+* A := (j.toRingHom.comp (algebraMap B F)).codRestrict A.toSubring
    (fun b ↦ h b.property)
  have hi : Function.Injective i := fun _ _ he ↦
    Subtype.ext (j.injective (congrArg (fun z : A ↦ (z : R)) he))
  exact (Algebra.IsAlgebraic.isAlgebraic (R := B) y).ringHom_of_comp_eq
    i j.toRingHom hi (RingHom.ext fun _ ↦ rfl)

variable [IsAlgClosed k] {x : ι → F} (j : F →ₐ[k] T)

/-- For an algebraically closed base, linear disjointness only
requires checking algebraic independence of a transcendence basis
over the enlarged constants. No finite generation is needed. -/
theorem basisExtensionMulMap_injective (hx : IsTranscendenceBasis k x)
    (hi : AlgebraicIndependent E (j ∘ x)) :
    Function.Injective (Algebra.TensorProduct.lift (Algebra.ofId E T) j
      (fun _ _ ↦ Commute.all _ _)) := by
  let R := E ⊗[k] F
  have : IsDomain R := isDomain_tensorProduct_of_isAlgClosed k E F
  let i : F →ₐ[k] R := Algebra.TensorProduct.includeRight
  let A := Algebra.adjoin E (Set.range (i ∘ x))
  have := hx.1.isTranscendenceBasis_iff_isAlgebraic.mp hx
  have : Algebra.IsAlgebraic A R := by
    constructor
    intro z
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => exact hu.add hv
    | tmul a y =>
      let c : A := ⟨algebraMap E R a, A.algebraMap_mem a⟩
      have h := algebraic_over_generators (s := Set.range x) i A (by
        rintro _ ⟨b, rfl⟩
        exact Algebra.subset_adjoin ⟨b, rfl⟩) y
      have he : algebraMap A R c * i y = a ⊗ₜ[k] y := by
        change (a ⊗ₜ[k] (1 : F)) * ((1 : E) ⊗ₜ[k] y) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [← he]
      exact (isAlgebraic_algebraMap c).mul h
  let m : R →ₐ[E] T := Algebra.TensorProduct.lift (Algebra.ofId E T) j (fun _ _ ↦ Commute.all _ _)
  have he : (fun a ↦ m ((i ∘ x) a)) = j ∘ x := by
    funext a
    change algebraMap E T 1 * j (x a) = j (x a)
    rw [map_one, one_mul]
  let _ : Algebra R T := m.toRingHom.toAlgebra
  let _ : Algebra A T := (m.toRingHom.comp (algebraMap A R)).toAlgebra
  have tower := IsScalarTower.of_algebraMap_eq (R := ↥A) (S := R) (A := T) fun _ ↦ rfl
  change Function.Injective (algebraMap R T)
  refine Algebra.IsAlgebraic.injective_tower_top (R := A) R ?_
  have represent (u : A) : ∃ p : MvPolynomial ι E, aeval (i ∘ x) p = (u : R) := by
    have hu : (u : R) ∈ Algebra.adjoin E (Set.range (i ∘ x)) := u.property
    rw [← aeval_range] at hu
    exact hu
  intro u v h
  obtain ⟨p, hp⟩ := represent u
  obtain ⟨q, hq⟩ := represent v
  change m (u : R) = m (v : R) at h
  rw [← hp, ← hq, comp_aeval_apply, comp_aeval_apply, he] at h
  exact Subtype.ext (hp.symm.trans ((congrArg (aeval (i ∘ x)) (hi h)).trans hq))

/-- Linear independence over constants persists under a base
extension preserving the independence of the coordinates. -/
theorem linearIndependent_of_basisExtension (hx : IsTranscendenceBasis k x)
    (hi : AlgebraicIndependent E (j ∘ x)) {J : Type*} {b : J → F}
    (hb : LinearIndependent k b) : LinearIndependent E (j ∘ b) := by
  let m : E ⊗[k] F →ₐ[E] T :=
    Algebra.TensorProduct.lift (Algebra.ofId E T) j (fun _ _ ↦ Commute.all _ _)
  have h : Function.Injective m := basisExtensionMulMap_injective j hx hi
  have he : j ∘ b = m.toLinearMap ∘ (fun a ↦ (1 : E) ⊗ₜ[k] b a) := by
    funext a
    change j (b a) = algebraMap E T 1 * j (b a)
    rw [map_one, one_mul]
  rw [he]
  have ha : LinearIndependent E (fun a ↦ (1 : E) ⊗ₜ[k] b a) :=
    Module.Flat.linearIndependent_one_tmul hb
  exact ha.map' m.toLinearMap (LinearMap.ker_eq_bot.mpr h)

/-- A coordinate test for linear disjointness after extension of
an algebraically closed field of constants. -/
theorem linearDisjoint_of_basisExtension (hx : IsTranscendenceBasis k x)
    (hi : AlgebraicIndependent E (j ∘ x)) : j.fieldRange.LinearDisjoint E := by
  let b := Module.Free.chooseBasis k F
  let e := AlgEquiv.ofInjectiveField j
  apply IntermediateField.LinearDisjoint.of_basis_left (b.map e.toLinearEquiv)
  exact linearIndependent_of_basisExtension j hx hi b.linearIndependent

end AlgebraicCurve
