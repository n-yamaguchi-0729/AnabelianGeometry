/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Absolute.QuadraticCommutators
public import Nyll.GaloisCohomology.FieldTheory.QuadraticFixedTests
public import Nyll.ProCGroups.FiniteGeneration.OpenSubgroups

/-! # Topologically finitely generated normal subgroups of absolute Galois groups -/

public section

universe u v

open ProCGroups.FiniteGeneration

namespace Nyll.NeukirchUchida.Absolute

variable {K : Type u} {A : Type v} [Field K] [Field A] [Algebra K A] [CharZero K]
    [Algebra.EssFiniteType ℚ K] [IsAlgClosure K A]

/-- A compact topologically finitely generated normal subgroup of the
absolute Galois group of a finitely generated characteristic-zero
field is trivial. -/
theorem eq_bot_of_topologicallyFinitelyGenerated (N : Subgroup Gal(A/K))
    [N.Normal] [CompactSpace N] (hfg : TopologicallyFinitelyGenerated N) : N = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  apply Subgroup.mem_bot.mpr
  apply eq_one_of_quadratic_commutators g
  intro a
  let U : OpenSubgroup Gal(A/K) :=
    ⟨MulAction.stabilizer Gal(A/K) a, stabilizer_isOpen_of_isIntegral _⟩
  let M := U.comap N.subtype continuous_subtypeVal
  let ρ : M.toSubgroup →* Gal(A/K) := N.subtype.comp M.toSubgroup.subtype
  have hρ : Continuous ρ := continuous_subtypeVal.comp continuous_subtypeVal
  obtain ⟨s, hs, ht⟩ := GaloisCohomology.exists_finite_quadratic_tests ρ hρ
    (topologicallyFinitelyGenerated_openSubgroup hfg M)
  refine ⟨s ∪ g '' s, hs.union (hs.image _), ?_⟩
  intro σ ha hb hc z hz
  let c := g⁻¹ * σ⁻¹ * g * σ
  have hm : c ∈ N := by
    have h := N.mul_mem (N.inv_mem hg) (Subgroup.Normal.conj_mem (H := N) g hg σ⁻¹)
    simpa only [c, inv_inv, mul_assoc] using h
  have hfix (x : A) (hx : σ x = x) (hy : σ (g x) = g x) : c x = x := by
    change g.symm (σ.symm (g (σ x))) = x
    rw [hx, σ.symm_apply_eq.mpr hy.symm, g.symm_apply_apply]
  let m : M.toSubgroup := ⟨⟨c, hm⟩, hfix _ ha hb⟩
  exact ht m (fun w hw ↦ hfix w (hc _ (.inl hw)) (hc _ (.inr ⟨w, hw, rfl⟩)))
    z (fun τ ↦ hz (ρ τ) τ.property)

end Nyll.NeukirchUchida.Absolute
