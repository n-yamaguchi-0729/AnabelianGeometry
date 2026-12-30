/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Absolute.NormalKernel
public import Nyll.ProCGroups.Topologies.CommonQuotient

/-! # Recovering the absolute Galois quotient of an arithmetic group -/

public section

universe u v

open Nyll.NeukirchUchida.Absolute ProCGroups.FiniteGeneration

namespace AnabelianGeometry.ArithmeticIsomorphisms

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero L]
    [Algebra.EssFiniteType ℚ K] [Algebra.EssFiniteType ℚ L]
    [IsAlgClosure K A] [IsAlgClosure L B]
    {G : Type u} {H : Type v} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [CompactSpace G] [CompactSpace H]
    (p : G →* Gal(A/K)) (q : H →* Gal(B/L)) (hp : Function.Surjective p)
    (hq : Function.Surjective q) (hcp : Continuous p) (hcq : Continuous q)
    (hG : TopologicallyFinitelyGenerated p.ker ∨ Group.IsSolvable p.ker)
    (hH : TopologicallyFinitelyGenerated q.ker ∨ Group.IsSolvable q.ker)
    (e : G ≃ₜ* H)

include hp hq hcp hcq hG hH in
/-- An unmarked isomorphism preserves the geometric kernels as soon
as each is topologically finitely generated or solvable. -/
theorem geometric_ker_iff (x : G) : p x = 1 ↔ q (e x) = 1 := by
  have : CompactSpace p.ker :=
    (isClosed_singleton.preimage hcp).isClosedEmbedding_subtypeVal.compactSpace
  have : CompactSpace q.ker :=
    (isClosed_singleton.preimage hcq).isClosedEmbedding_subtypeVal.compactSpace
  constructor
  · exact fun hx ↦ normal_le_ker (q.comp e.toMulEquiv.toMonoidHom)
      (hq.comp e.surjective) (hcq.comp e.continuous_toFun) _ hG hx
  intro hx
  have he : p (e.symm (e x)) = 1 := normal_le_ker (p.comp e.symm.toMulEquiv.toMonoidHom)
    (hp.comp e.symm.surjective) (hcp.comp e.symm.continuous_toFun) _ hH (show e x ∈ q.ker from hx)
  rwa [e.symm_apply_apply] at he

include hp hq hcp hcq hG hH in
/-- An unmarked arithmetic isomorphism induces a unique isomorphism
between the two absolute Galois groups, compatible with the original
arithmetic projections on every group element. -/
theorem existsUnique_baseEquiv :
    ∃! φ : Gal(A/K) ≃ₜ* Gal(B/L), ∀ x, φ (p x) = q (e x) := by
  refine ProCGroups.existsUnique_continuousMulEquiv_of_ker_eq p (q.comp e.toMulEquiv.toMonoidHom)
    hp (hq.comp e.surjective) hcp (hcq.comp e.continuous_toFun) ?_
  exact Subgroup.ext fun x ↦ geometric_ker_iff p q hp hq hcp hcq hG hH e x

end AnabelianGeometry.ArithmeticIsomorphisms
