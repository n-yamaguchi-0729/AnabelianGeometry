/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Alignment
public import Nyll.NeukirchUchida.Positive.Perfection
public import Nyll.GaloisCohomology.FieldTheory.FiniteAlgebraicConstants

/-! # Recovery of the finite field of constants -/

public section

universe u

open IntermediateField

namespace Nyll.NeukirchUchida.Positive

variable {K : Type u} {A : Type*} [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]
    (k : Type*) [Field k] [Algebra k K]

/-- Among separable constants in the algebraic closure, the fixed elements
are exactly the constants belonging to the original field. This works even
when the original field is imperfect. -/
theorem fixed_separable_constant_iff [Algebra k A] [IsScalarTower k K A] {x : A}
    (hx : x ∈ separableClosure k A) :
    (∀ g : Gal(A/K), g x = x) ↔ x ∈ Set.range (algebraMap (algebraicClosure k K) A) := by
  constructor
  · intro h
    have hm : x ∈ separableClosure K A ⊓ perfectClosure K A :=
      ⟨mem_separableClosure_iff.mpr ((mem_separableClosure_iff.mp hx).tower_top K),
        (mem_perfection_iff_fixed x).mpr h⟩
    rw [separableClosure_inf_perfectClosure] at hm
    obtain ⟨y, rfl⟩ := mem_bot.mp hm
    have hm' := (map_mem_separableClosure_iff (IsScalarTower.toAlgHom k K A)).mp hx
    have hy : y ∈ algebraicClosure k K := mem_algebraicClosure_iff.mpr
      (mem_separableClosure_iff.mp hm').isIntegral.isAlgebraic
    exact ⟨⟨y, hy⟩, rfl⟩
  · rintro ⟨y, rfl⟩ g
    exact g.commutes (y : K)

variable {L B : Type*} [Field L] [Field B] [Algebra L B] [IsAlgClosure L B]
    [Infinite K] [Infinite L] (l : Type*) [Field l] [Finite k] [Finite l]
    [Algebra l L] [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

include φ in
private theorem constant_card_le :
    Nat.card (algebraicClosure k K) ≤ Nat.card (algebraicClosure l L) := by
  let C := algebraicClosure k K
  let D := algebraicClosure l L
  have : Finite C := FieldTheory.finite_algebraicClosure_of_finite_base k K
  have : Finite D := FieldTheory.finite_algebraicClosure_of_finite_base l L
  obtain ⟨p, hp, hK, hL⟩ := common_prime_of_iso k l φ
  have : CharP C p := (algebraMap C K).charP (algebraMap C K).injective p
  have : CharP B p := charP_of_injective_ringHom (algebraMap L B).injective p
  let _ : Algebra l B := ((algebraMap L B).comp (algebraMap l L)).toAlgebra
  have : IsScalarTower l L B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra (ZMod p) C := ZMod.algebra _ _
  let _ : Algebra (ZMod p) B := ZMod.algebra _ _
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  let i := algebraMap C A
  let j := (IsAlgClosed.lift : C →ₐ[ZMod p] B).toRingHom
  have hmem (x : C) : j x ∈ separableClosure l B := by
    have hx : x ∈ separableClosure C C := mem_separableClosure_iff.mpr
      (Algebra.IsSeparable.isSeparable C x)
    rw [mem_constants_iff l]
    rcases (mem_constants_iff C x).mp hx with h | ⟨n, hn, he⟩
    · exact Or.inl (by rw [h, map_zero])
    exact Or.inr ⟨n, hn, by rw [← map_pow, he, map_one]⟩
  have h (x : C) : j x ∈ Set.range (algebraMap D B) := by
    apply (fixed_separable_constant_iff (K := L) l (hmem x)).mp
    intro t
    obtain ⟨g, rfl⟩ := φ.surjective t
    obtain ⟨y, hy, hy'⟩ := align_constants k l C i j φ g x
    have he : y = x := i.injective (hy.symm.trans (g.commutes (x : K)))
    exact hy'.trans (congrArg j he)
  choose f hf using h
  exact Nat.card_le_card_of_injective f fun x y he ↦
    j.injective ((hf x).symm.trans ((congrArg (algebraMap D B) he).trans (hf y)))

include φ in
/-- The absolute Galois group determines the size of the full finite
constant field, even for different choices of the finite ground field. -/
theorem constant_card_eq :
    Nat.card (algebraicClosure k K) = Nat.card (algebraicClosure l L) :=
  le_antisymm (constant_card_le k l φ) (constant_card_le l k φ.symm)

end Nyll.NeukirchUchida.Positive
