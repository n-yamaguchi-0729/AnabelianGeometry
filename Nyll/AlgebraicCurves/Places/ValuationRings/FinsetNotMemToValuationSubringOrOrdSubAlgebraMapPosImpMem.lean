/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Places.Basic

/-!
# Finiteness of poles and places above finitely many constants
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Place_exists_finset_forall_notMem_toValuationSubring_or_ord_sub_algebraMap_pos_imp_mem

open AlgebraicCurve IsLocalRing

theorem ExistsBadset.ord_neg_of_notMem {K F : Type*} [Field K] [Field F] [Algebra K F]
    {w : Place K F} {f : F} (hf : f ∉ w.toValuationSubring) : w.ord f < 0 := by
  exact lt_of_not_ge fun h => hf (w.mem_toValuationSubring_of_ord_nonneg h)

theorem ExistsBadset.exists_finset_forall_notMem_or_ord_sub_pos_imp_mem
    {K F : Type*} [Field K] [Field F] [Algebra K F] [HasPrincipalDivisors K F]
    (jel : F) (hnc : ∀ c : K, jel ≠ algebraMap K F c) (S : Finset K) :
    ∃ T : Finset (Place K F), ∀ t : Place K F,
      (jel ∉ t.toValuationSubring ∨ ∃ s ∈ S, 0 < t.ord (jel - algebraMap K F s)) → t ∈ T := by
  classical
  let support (f : F) := {v : Place K F | v.ord f ≠ 0}
  have hsupport (f : F) : (support f).Finite :=
    HasPrincipalDivisors.finite_setOf_ord_ne_zero f
  have hbound : (support jel ∪ ⋃ s : S, support (jel - algebraMap K F s)).Finite :=
    (hsupport jel).union (Set.finite_iUnion fun s => hsupport (jel - algebraMap K F s))
  refine ⟨hbound.toFinset, fun t ht => hbound.mem_toFinset.mpr ?_⟩
  rcases ht with hpole | ⟨s, hs, hzero⟩
  · have hj0 : jel ≠ 0 := by simpa only [map_zero] using hnc 0
    exact Set.mem_union_left _ (lt_of_not_ge fun h => hpole (t.mem_of_ord_nonneg hj0 h)).ne
  · exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hzero.ne'⟩)

end Place_exists_finset_forall_notMem_toValuationSubring_or_ord_sub_algebraMap_pos_imp_mem
end AlgebraicCurves.Places.Proofs

namespace AlgebraicCurve.Place



open _root_.AlgebraicCurves.Places.Proofs in
open Place_exists_finset_forall_notMem_toValuationSubring_or_ord_sub_algebraMap_pos_imp_mem in
open AlgebraicCurve IsLocalRing in
theorem exists_finset_forall_notMem_toValuationSubring_or_ord_sub_algebraMap_pos_imp_mem
    {K F : Type*} [Field K] [Field F] [Algebra K F] [HasPrincipalDivisors K F]
    (x : F) (hx : ∀ c : K, x ≠ algebraMap K F c) (S : Finset K) :
    ∃ T : Finset (Place K F), ∀ t : Place K F,
      (x ∉ t.toValuationSubring ∨ ∃ s ∈ S, 0 < t.ord (x - algebraMap K F s)) → t ∈ T :=
  ExistsBadset.exists_finset_forall_notMem_or_ord_sub_pos_imp_mem x hx S
end AlgebraicCurve.Place
end ProofImplementation
