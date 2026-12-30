/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Radical
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Hilbert 90 on an open subgroup

For a cocycle factoring through restrictions to a finite extension, sum over
distinct restrictions. The extension need not be normal. A cocycle obtained
from an action on one algebraic element has this finiteness property.
-/

public section

namespace Nyll.NeukirchUchida.KummerMap

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {H : OpenSubgroup Gal(A/K)}

/-- Distinct embeddings cannot cancel identically with nonzero weights. -/
theorem exists_nonzero_weighted_sum {E : IntermediateField K A}
    {I : Set (E →ₐ[K] A)} [Fintype I] (w : I → A) (i₀ : I) (hw : w i₀ ≠ 0) :
    ∃ a : E, ∑ i : I, w i * i.val a ≠ 0 := by
  have hl : LinearIndependent A (fun i : I ↦ (i.val : E → A)) :=
    (linearIndependent_monoidHom E A).comp (fun i : I ↦ (i.val : E →* A))
      (fun _ _ h ↦ Subtype.ext (AlgHom.toMonoidHom_injective h))
  by_contra! h
  have hz : ∑ i : I, w i • (i.val : E → A) = 0 := by
    ext b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h, Pi.zero_apply]
  exact hw (Fintype.linearIndependent_iff.mp hl _ hz i₀)

/-- Reindex the sum by an automorphism that permutes the embeddings and
transforms their weights by a common scalar. -/
theorem act_weighted_sum {E : IntermediateField K A} {I : Set (E →ₐ[K] A)}
    [Fintype I] (w : I → A) (a : E) (g : Gal(A/K)) (r : A)
    (h : ∀ i : I, ∃ j : I, (∀ x : E, j.val x = g (i.val x)) ∧ g (w i) = r * w j) :
    g (∑ i : I, w i * i.val a) = r * ∑ i : I, w i * i.val a := by
  choose p hp hw using h
  have hinj : Function.Injective p := by
    intro i j he
    apply Subtype.ext
    ext x
    exact g.injective (by rw [← hp, ← hp, he])
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_bijective p (Finite.injective_iff_bijective.mp hinj) _ _ (fun i ↦ ?_)
  rw [map_mul, hp, hw, mul_assoc]

/-- A cocycle constant on equal restrictions to a finite intermediate field
is a coboundary, even if the acting subgroup is infinite. -/
theorem finite_hilbert90 (E : IntermediateField K A) [FiniteDimensional K E]
    (c : H → A) (hc : ∀ g, c g ≠ 0)
    (hmul : ∀ g t : H, c (g * t) = c g * g.val (c t))
    (hres : ∀ g t : H, (∀ a : E, g.val a = t.val a) → c g = c t) :
    ∃ v : A, v ≠ 0 ∧ ∀ g : H, g.val v = c g * v := by
  classical
  let ρ : H → E →ₐ[K] A := fun g ↦ g.val.toAlgHom.comp E.val
  let I := Set.range ρ
  let s (i : I) : H := i.property.choose
  have hs (i : I) : ρ (s i) = i.val := i.property.choose_spec
  let := Fintype.ofFinite I
  obtain ⟨a, ha⟩ := exists_nonzero_weighted_sum (I := I)
    (fun i ↦ (c (s i))⁻¹) ⟨ρ 1, 1, rfl⟩ (inv_ne_zero (hc _))
  refine ⟨_, ha, fun g ↦ act_weighted_sum _ _ _ _ (fun i ↦ ?_)⟩
  let j : I := ⟨ρ (g * s i), _, rfl⟩
  refine ⟨j, fun x ↦ ?_, ?_⟩
  · rw [← hs i]
    rfl
  · have hci : c (s j) = c (g * s i) :=
      hres _ _ (fun x ↦ DFunLike.congr_fun (hs j) x)
    rw [map_inv₀, hci, hmul, mul_inv, ← mul_assoc, mul_inv_cancel₀ (hc g), one_mul]

/-- A transported cocycle depending on the image of one algebraic element
factors through a finite extension on the target side. -/
theorem hilbert90_of_orbit [IsGalois K A] [IsGalois L B]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (u : B) (c : H → A) (hc : ∀ g, c g ≠ 0)
    (hmul : ∀ g t : H, c (g * t) = c g * g.val (c t))
    (hu : ∀ g t : H, φ g.val u = φ t.val u → c g = c t) :
    ∃ v : A, v ≠ 0 ∧ ∀ g : H, g.val v = c g * v := by
  obtain ⟨J, hJ⟩ := exists_open_fixedField L ({u} : Set B)
  let U := J.comap φ.toMulEquiv.toMonoidHom (map_continuous φ)
  have := finiteDimensional_fixedField_of_isOpen U.toSubgroup U.isOpen
  apply finite_hilbert90 (fixedField U.toSubgroup) c hc hmul
  intro g t he
  have hfix : g.val⁻¹ * t.val ∈ U.toSubgroup := by
    have hU : (fixedField U.toSubgroup).fixingSubgroup = U.toSubgroup :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨U.toSubgroup, U.isClosed⟩
    rw [← hU, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    change g.val.symm (t.val x) = x
    exact g.val.symm_apply_eq.mpr (he ⟨x, hx⟩).symm
  apply hu
  have h := (mem_fixedField_iff _ _).mp (hJ (Set.mem_singleton u)) (φ (g.val⁻¹ * t.val)) hfix
  rw [map_mul, map_inv, AlgEquiv.mul_apply] at h
  exact ((φ g.val).symm_apply_eq.mp h).symm

end Nyll.NeukirchUchida.KummerMap
