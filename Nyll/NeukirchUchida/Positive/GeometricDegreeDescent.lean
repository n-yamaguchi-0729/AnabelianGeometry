/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.GeometricOrbits
public import Nyll.NeukirchUchida.Positive.SeparatingTest
public import Mathlib.Algebra.Ring.Aut

/-! # Purely inseparable descent from one-sided geometric degree bounds -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField Module

variable {p : ℕ} [Fact p.Prime] {K L A : Type*} [Field K] [Field L] [Field A]
    [Algebra (ZMod p) K] [Algebra (ZMod p) L] [Algebra (ZMod p) A]
    [Algebra K A] [Algebra L A] [IsAlgClosure K A] [Algebra.EssFiniteType (ZMod p) L]

private theorem geometric_orbit_comp [Infinite L] (R : Type*) [Field R] [Algebra R K]
    [Algebra.IsSeparable R K]
    (hc : ∀ x : algebraicClosure (ZMod p) K, (x : K) ∈ Set.range (algebraMap R K))
    (hd : ∀ g : Gal(A/L), (∀ z, g (algebraMap K A (algebraMap R K z)) =
      algebraMap K A (algebraMap R K z)) → ∀ y, g (algebraMap K A y) = algebraMap K A y)
    (hb : ∀ x : L, ∃ S : Set A, S.Finite ∧ S.ncard ≤ finrank R K ∧
      ∀ g : RingAut A, (∀ z : algebraicClosure (ZMod p) A, g z = z) →
        (∀ y, g (algebraMap K A (algebraMap R K y)) = algebraMap K A (algebraMap R K y)) →
        g (algebraMap L A x) ∈ S)
    (x : L) : algebraMap L A x ∈ perfectClosure (constantExtension (ZMod p) K A) A := by
  let _ : Algebra R A := Algebra.compHom A (algebraMap R K)
  have : IsScalarTower R K A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (ZMod p) K A := IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have : IsAlgClosure R A := ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.trans R K A⟩
  have : CharP L p := charP_of_injective_ringHom (algebraMap (ZMod p) L).injective p
  refine mem_geometric_perfection_of_orbit_bound (ZMod p) R p hc hd ?_ x
  intro y
  obtain ⟨S, hS, hn, hm⟩ := hb y
  exact ⟨S, hS, hn, fun g h ↦ hm g.toRingEquiv h g.commutes⟩

variable [IsAlgClosure L A] [Algebra.EssFiniteType (ZMod p) K]

/-- If each element of a second finitely generated field has at most the
degree of the first field many conjugates over each rational projection
with algebraically closed constants, then that element belongs to the
perfection of the geometric constant extension of the first field.
No reciprocal bound on the elements of the first field is needed. -/
theorem geometric_degree_descent
    (hb : ∀ (k : IntermediateField (ZMod p) K) [Finite k] (s : Set K),
      IsTranscendenceBasis k (Subtype.val : s → K) → ∀ x : L,
      ∃ S : Set A, S.Finite ∧ S.ncard ≤ finrank (adjoin k s) K ∧
        ∀ g : RingAut A, (∀ z : algebraicClosure (ZMod p) A, g z = z) →
          (∀ y ∈ s, g (algebraMap K A y) = algebraMap K A y) → g (algebraMap L A x) ∈ S)
    (x : L) : algebraMap L A x ∈ perfectClosure (constantExtension (ZMod p) K A) A := by
  let E := constantExtension (ZMod p) K A
  have ha (h : IsAlgebraic (ZMod p) (algebraMap L A x)) :
      algebraMap L A x ∈ perfectClosure E A :=
    (perfectClosure E A).algebraMap_mem
      ⟨_, subset_adjoin K _ (mem_algebraicClosure_iff.mpr h)⟩
  rcases finite_or_infinite K with hK | hK
  · have : IsScalarTower (ZMod p) K A := IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
    have := Algebra.IsAlgebraic.trans (ZMod p) K A
    exact ha (Algebra.IsAlgebraic.isAlgebraic _)
  rcases finite_or_infinite L with hL | hL
  · have : IsScalarTower (ZMod p) L A := IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
    have := Algebra.IsAlgebraic.trans (ZMod p) L A
    exact ha (Algebra.IsAlgebraic.isAlgebraic _)
  let k := algebraicClosure (ZMod p) K
  have : Finite k := FieldTheory.finite_algebraicClosure_of_finite_base (ZMod p) K
  have : Algebra.EssFiniteType k K := Algebra.EssFiniteType.of_comp (ZMod p) k K
  have : CharP K p := charP_of_injective_ringHom (algebraMap (ZMod p) K).injective p
  obtain ⟨s, hs, hsep, hd⟩ := exists_detecting_basis k L (algebraMap K A) p
  let R := adjoin k s
  refine geometric_orbit_comp R ?_ ?_ ?_ x
  · exact fun z ↦ ⟨algebraMap k R z, rfl⟩
  · intro g hg
    exact hd g fun y hy ↦ hg ⟨y, subset_adjoin k s hy⟩
  · intro y
    obtain ⟨S, hS, hn, hm⟩ := hb k s hs y
    exact ⟨S, hS, hn, fun g h hg ↦ hm g h fun z hz ↦ hg ⟨z, subset_adjoin k s hz⟩⟩

end Nyll.NeukirchUchida.Positive
