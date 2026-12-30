/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.AvoidEmbeddings
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.SeparableDegree

/-! # One test for all restrictions of an algebraic Galois action -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField

variable {K A : Type*} [Field K] [Field A]
    (k R : Type*) [Field k] [Finite k] [Algebra k K] [Algebra.EssFiniteType k K]
    [Field R] [Algebra R A] [Algebra.IsAlgebraic R A] (j : K →+* A)

include k in
/-- On a field finitely generated over a finite field, every action over
a base with algebraic ambient extension has only finitely many restrictions. -/
theorem finite_restrictions :
    Set.Finite (Set.range fun g : Gal(A/R) ↦ g.toRingEquiv.toRingHom.comp j) := by
  obtain ⟨s, hs, he⟩ := fg_def.mp (fg_top k K)
  let t := s ∪ Set.range (algebraMap k K)
  have ht : t.Finite := hs.union (Set.finite_range _)
  let M := adjoin R (j '' t)
  have : Finite (j '' t) := ht.image j
  have : FiniteDimensional R M := finiteDimensional_adjoin
    fun _ _ ↦ Algebra.IsIntegral.isIntegral _
  have hj (x : K) : j x ∈ M := by
    have hx : x ∈ adjoin k s := he.symm ▸ mem_top
    induction hx using adjoin_induction with
    | mem a ha => exact subset_adjoin R _ ⟨a, Or.inl ha, rfl⟩
    | algebraMap c => exact subset_adjoin R _ ⟨_, Or.inr ⟨c, rfl⟩, rfl⟩
    | add x y _ _ hx hy => rw [map_add]; exact M.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact M.mul_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact M.inv_mem hx
  let i := j.codRestrict M hj
  let f (σ : M →ₐ[R] A) := σ.toRingHom.comp i
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨g.toAlgHom.comp M.val, rfl⟩

include k in
/-- One translated characteristic power distinguishes all the restrictions.
The unshifted term can be specified before the finite family is computed. -/
theorem exists_restriction_test [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] (x : K) :
    ∃ t : K, ∀ g h : Gal(A/R), g (j (x + t ^ p)) = h (j (x + t ^ p)) →
      ∀ y, g (j y) = h (j y) := by
  have : CharP A p := charP_of_injective_ringHom j.injective p
  let f (g : Gal(A/R)) := g.toRingEquiv.toRingHom.comp j
  have : Finite (Set.range f) := finite_restrictions k R j
  obtain ⟨t, ht⟩ := exists_separating_pow_shift p
    (Subtype.val : Set.range f → K →+* A) Subtype.val_injective x
  refine ⟨t, fun g h he y ↦ ?_⟩
  have he' : (⟨f g, Set.mem_range_self g⟩ : Set.range f) = ⟨f h, Set.mem_range_self h⟩ := ht he
  exact DFunLike.congr_fun (congrArg (fun z : Set.range f ↦ z.val) he') y

end Nyll.NeukirchUchida.Positive
