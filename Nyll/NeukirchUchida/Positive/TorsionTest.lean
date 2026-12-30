/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Characteristic
public import Nyll.GaloisCohomology.FormalHilbert90.TrivialOrientationCriterion

/-! # An intrinsic test involving only open-subgroup abelianizations -/

public section

namespace Nyll.NeukirchUchida.Positive

open AbFaithfulness ProCGroups.Abelian

variable {k K : Type*} [Field k] [Finite k] [Field K] [Infinite K]
    [Algebra k K] [Algebra.EssFiniteType k K] {ℓ : ℕ} [Fact ℓ.Prime]

include k in
/-- A prime is the characteristic if and only if the topological
abelianization of every open subgroup has no nonidentity element
killed by that prime. -/
theorem charP_iff_no_torsion (S : Type*) [Field S] [Algebra K S] [IsSepClosure K S] :
    CharP K ℓ ↔ ∀ H : OpenSubgroup Gal(S/K),
      ∀ a : TopologicalAbelianization H.toSubgroup, a ^ ℓ = 1 → a = 1 :=
  (charP_iff_formalHilbert90 (k := k) S).trans
    (formalHilbert90_trivial_iff_no_primary_torsion (ProfiniteGrp.of Gal(S/K)))

include k in
/-- The same test directly on the automorphisms of an algebraic closure. -/
theorem charP_iff_no_torsion_algebraic (A : Type*) [Field A] [Algebra K A]
    [IsAlgClosure K A] : CharP K ℓ ↔ ∀ H : OpenSubgroup Gal(A/K),
      ∀ a : TopologicalAbelianization H.toSubgroup, a ^ ℓ = 1 → a = 1 := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : CompactSpace Gal(A/K) := (separableGalois K A).symm.toHomeomorph.compactSpace
  exact (charP_iff_formalHilbert90_algebraic (k := k) A).trans
    (formalHilbert90_trivial_iff_no_primary_torsion (ProfiniteGrp.of Gal(A/K)))

end Nyll.NeukirchUchida.Positive
