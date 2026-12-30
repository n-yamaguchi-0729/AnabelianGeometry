/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.Powers
public import Nyll.NeukirchUchida.Rigid.Pair
public import Nyll.NeukirchUchida.Rigid.Quadratic
public import Nyll.NeukirchUchida.Horizontal.Prolongation
public import Nyll.ValuedFieldTheory.Ramification.ClosedSubgroups

/-!
# A valuation with full decomposition group

Apply the rigid sum criterion to a pair generating the absolute Galois group.
A decomposition group of any prolongation is closed. If proper, the Frattini
test would give a split quadratic extension detected on principal units.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open Nyll.NeukirchUchida.Cyclotomic

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [CharZero K] [IsAlgClosure K A]
    {σ τ : Gal(A/K)}

/-- In a pro-2 absolute Galois group, trivial signs on principal units imply
that all automorphisms preserve the valuation. -/
theorem full_decomposition (U : ValuationSubring A) (hp : ∀ g : Gal(A/K), IsPElement 2 g)
    (h : Generate σ τ) (hu : ∀ x ∈ (U.comap (algebraMap K A)).principalUnitGroup,
      squareCharacter σ x = 0 ∧ squareCharacter τ x = 0) :
    U.decompositionSubgroup K = ⊤ := by
  by_contra hn
  obtain ⟨J, hj, hi⟩ := exists_index_prime hp
    (RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup_isClosed K U) hn
  have hm (g : Gal(A/K)) (hg : ∀ x ∈ (U.comap (algebraMap K A)).principalUnitGroup,
      squareCharacter g x = 0) : g ∈ J := by
    by_contra h'
    obtain ⟨x, hx, he⟩ := exists_moved_principal U J hj hi h'
    exact he (hg x hx)
  rw [h J (hm σ fun x hx ↦ (hu x hx).1) (hm τ fun x hx ↦ (hu x hx).2),
    Subgroup.index_top] at hi
  exact (by decide : (1 : ℕ) ≠ 2) hi

/-- A field with the indicated pro-2 generating pair has a nontrivial
valuation with a unique prolongation to its algebraic closure. -/
theorem Pair.decomposition (h : Pair σ τ) (hs : ∀ z : A, z ^ 2 = -1 → σ z = z)
    (ht : ∀ z : A, z ^ 2 = -1 → τ z = z) :
    ∃ U : ValuationSubring A, U ≠ ⊤ ∧ U.decompositionSubgroup K = ⊤ := by
  have hp := h.generate.isPElement h.power h.left h.right
  obtain ⟨J, hj, hj'⟩ := h.separateLeft
  obtain ⟨I, hi, hi'⟩ := h.separateRight
  obtain ⟨x, hx, hx'⟩ := h.generate.exists_sign hp hj hj'
  have hg : Generate τ σ := fun V ht hs ↦ h.generate V hs ht
  obtain ⟨y, hy, -⟩ := hg.exists_sign hp hi hi'
  obtain ⟨V, _, hv, -, hu⟩ := (commuteRadicals_power h.power).valuation hs ht hx hx' hy
  obtain ⟨U, he⟩ := Horizontal.prolong (A := A) V
  refine ⟨U, ?_, full_decomposition U hp h.generate (by rwa [he])⟩
  intro hu'
  apply hv
  rw [← he, hu']
  exact top_unique (fun _ _ ↦ ValuationSubring.mem_top _)

end Nyll.NeukirchUchida.Rigid
