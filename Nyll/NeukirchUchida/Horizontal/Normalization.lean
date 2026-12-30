/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.InertiaTests
public import Nyll.ValuedFieldTheory.Ramification.InertiaSubgroup
public import Nyll.SchemeTheory.RingTheory.Ramification.FiniteLevelInertiaImage

/-! # Decomposition and inertia on the normalization of a valuation ring -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing EtaleFundamentalGroups.Inertia
open scoped Pointwise

attribute [local instance] normalizationInertiaImageAction

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsGalois K A]
    (V : ValuationSubring K) [Algebra V A] [IsScalarTower V K A]
    (U : ValuationSubring A)

/-- The normalization is exactly the ring of elements integral at all
conjugate valuations, equivariantly for the Galois action. -/
theorem normalization_conjugates (hV : U.comap (algebraMap K A) = V) :
    ∃ j : integralClosure V A →+* integralConjugates K U, Function.Surjective j ∧
      (∀ a, (j a : A) = (a : A)) ∧ ∀ (g : Gal(A/K)) a, j (g • a) = g • j a := by
  subst V
  let V := U.comap (algebraMap K A)
  let R := integralConjugates K U
  let f : V →+* U := U.comapHom (algebraMap K A)
  have ha (x : V) : algebraMap V A x = algebraMap K A (x : K) :=
    IsScalarTower.algebraMap_apply V K A x
  have hm (a : integralClosure V A) : (a : A) ∈ R := by
    intro g
    have hi : IsIntegral U (g (a : A)) :=
      IsIntegral.map_of_comp_eq f g.toRingHom (by
        apply RingHom.ext
        intro x
        change algebraMap K A (x : K) = g (algebraMap V A x)
        rw [ha, g.commutes]) a.property
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
    exact hb ▸ b.property
  let j := (integralClosure V A).toSubring.subtype.codRestrict R hm
  refine ⟨j, ?_, fun _ ↦ rfl, fun g a ↦ Subtype.ext (algebraMap_galRestrict_apply V g a)⟩
  intro a
  have hi : IsIntegral V (a : A) :=
    IsIntegral.map_of_comp_eq (RingHom.id V) R.subtype (RingHom.ext ha)
      (Algebra.IsIntegral.isIntegral a)
  exact ⟨⟨a, hi⟩, rfl⟩

/-- A prolongation gives a prime of the integral closure whose stabilizer
and inertia are the two original subgroups of the absolute group.
The Galois extension may be infinite. -/
theorem normalization_prime (hV : U.comap (algebraMap K A) = V) :
    ∃ Q : Ideal (integralClosure V A), Q.IsPrime ∧ Q.LiesOver (maximalIdeal V) ∧
      MulAction.stabilizer Gal(A/K) Q = U.decompositionSubgroup K ∧
      Q.inertia Gal(A/K) = U.inertiaSubgroupIn K := by
  obtain ⟨j, hs, hj, hjg⟩ := normalization_conjugates V U hV
  subst V
  let V := U.comap (algebraMap K A)
  let r := (reduceConjugates K U).comp j
  let Q := RingHom.ker r
  have hD (g : U.decompositionSubgroup K) (a : integralClosure V A) :
      r (g.val • a) = residueAction K U g (r a) := by
    rw [RingHom.comp_apply, hjg]
    rfl
  refine ⟨Q, RingHom.ker_isPrime r, ?_, ?_, ?_⟩
  · constructor
    apply Ideal.ext
    intro a
    have he : atPlace K U (j (algebraMap V (integralClosure V A) a)) =
        U.comapHom (algebraMap K A) a :=
      Subtype.ext ((hj _).trans (IsScalarTower.algebraMap_apply V K A a))
    change a ∈ maximalIdeal V ↔
      residue U (atPlace K U (j (algebraMap V (integralClosure V A) a))) = 0
    rw [he, ← residue_eq_zero_iff]
    exact (map_eq_zero (ResidueField.map (U.comapHom (algebraMap K A)))).symm
  · apply Subgroup.ext
    intro g
    rw [← Subgroup.inv_mem_iff, MulAction.mem_stabilizer_iff, Ideal.ext_iff]
    simp only [Ideal.mem_inv_pointwise_smul_iff, Q, RingHom.mem_ker]
    constructor
    · intro hg
      apply decomposition_of_preserves_reduction
      intro d
      obtain ⟨a, rfl⟩ := hs d
      rw [← hjg]
      exact (not_congr (hg a)).mpr
    · intro hg a
      rw [hD ⟨g, hg⟩]
      exact map_eq_zero _
  · apply Subgroup.ext
    intro g
    rw [U.mem_inertiaSubgroupIn_iff K]
    change (∀ a, r (g • a - a) = 0) ↔ _
    simp only [map_sub, sub_eq_zero]
    constructor
    · intro hg
      have he (d : integralConjugates K U) :
          reduceConjugates K U (g • d) = reduceConjugates K U d := by
        obtain ⟨a, rfl⟩ := hs d
        rw [← hjg]
        exact hg a
      obtain ⟨t, ht, hi⟩ := inertia_of_preserves_reduction K U g he
      exact ⟨t, hi, ht⟩
    · rintro ⟨t, hi, rfl⟩ a
      rw [← residueAction_ker, MonoidHom.mem_ker] at hi
      rw [hD t, hi]
      rfl

end Nyll.NeukirchUchida.Horizontal
