/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Invariant.Profinite
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.GroupTheory.Index

/-!
# Separating a maximal ideal from a conjugate

For a profinite action on a discrete commutative ring, a maximal ideal with stabilizer
contained in an open subgroup of index two admits an anti-invariant element reducing to one.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Rigid

open scoped Pointwise

variable {G R : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [CommRing R] [MulSemiringAction G R]
    [TopologicalSpace R] [DiscreteTopology R] [ContinuousSMul G R]

/-- The two restrictions to the ring of invariants are distinct maximal ideals. -/
theorem exists_separator (P : Ideal R) [P.IsMaximal] (J : OpenSubgroup G)
    (hJ : MulAction.stabilizer G P ≤ J.toSubgroup) {σ : G} (hs : σ ∉ J) :
    ∃ z : R, (∀ g ∈ J, g • z = z) ∧ z - 1 ∈ P ∧ σ • z ∈ P := by
  let S := FixedPoints.subring R J.toSubgroup
  have : CompactSpace J.toSubgroup := isCompact_iff_compactSpace.mp J.isClosed.isCompact
  have : Algebra.IsInvariant S R J.toSubgroup := ⟨fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have : Algebra.IsIntegral S R := Algebra.IsInvariant.isIntegral_of_profinite (G := J.toSubgroup)
  let Q := σ⁻¹ • P
  have : Q.IsMaximal := by
    change (P.map (MulSemiringAction.toRingEquiv G R σ⁻¹ : R →+* R)).IsMaximal
    infer_instance
  have : (P.under S).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal _
  have : (Q.under S).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal _
  have hn : P.under S ≠ Q.under S := by
    intro he
    obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
      (G := J.toSubgroup) P Q he
    change σ⁻¹ • P = g.val • P at hg
    have hd : σ * g.val ∈ MulAction.stabilizer G P := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, ← hg, smul_inv_smul]
    exact hs (by simpa using J.mul_mem (hJ hd) (J.inv_mem g.property))
  obtain ⟨a, ha, b, hb, he⟩ := (Ideal.isCoprime_of_isMaximal hn).exists
  refine ⟨b.val, fun g hg ↦ b.property ⟨g, hg⟩, ?_, ?_⟩
  · have he' : a.val + b.val = 1 := congrArg Subtype.val he
    rw [← he', sub_add_cancel_right]
    exact P.neg_mem ha
  · exact Ideal.mem_inv_pointwise_smul_iff.mp (show b.val ∈ σ⁻¹ • P from hb)

/-- A sign eigenvector congruent to one at a place splitting in a quadratic extension. -/
theorem exists_antiInvariant (P : Ideal R) [P.IsMaximal] (J : OpenSubgroup G)
    (hJ : MulAction.stabilizer G P ≤ J.toSubgroup) (hi : J.toSubgroup.index = 2)
    {σ : G} (hs : σ ∉ J) :
    ∃ y : R, y - 1 ∈ P ∧ σ • y = -y ∧ ∀ g : G, g • (y ^ 2) = y ^ 2 := by
  obtain ⟨z, hz, h1, h0⟩ := exists_separator P J hJ hs
  obtain ⟨a, -, ha⟩ := Subgroup.index_eq_two_iff_exists_notMem_and'.mp hi
  have h (g : G) (hg : g ∉ J) : σ⁻¹ * g ∈ J := by
    simpa using J.mul_mem (J.inv_mem ((ha σ).resolve_right hs)) ((ha g).resolve_right hg)
  have ho (g : G) (hg : g ∉ J) : g • z = σ • z := by
    simpa [mul_smul] using congrArg (σ • ·) (hz _ (h g hg))
  have ht (g : G) (hg : g ∉ J) : g * σ ∈ J := by
    by_contra h'
    have he := J.mul_mem (J.inv_mem (h g hg)) (h (g * σ) h')
    exact hs (by simpa using he)
  refine ⟨z - σ • z, ?_, ?_, fun g ↦ ?_⟩
  · rw [sub_right_comm]
    exact P.sub_mem h1 h0
  · rw [smul_sub, ← mul_smul, hz _ (ht σ hs), neg_sub]
  · rw [smul_pow', smul_sub, ← mul_smul]
    by_cases hg : g ∈ J
    · have h' : g * σ ∉ J := fun h' ↦ hs (by simpa using J.mul_mem (J.inv_mem hg) h')
      rw [hz _ hg, ho _ h']
    · rw [ho _ hg, hz _ (ht g hg), ← neg_sub, neg_sq]

end Nyll.NeukirchUchida.Rigid
