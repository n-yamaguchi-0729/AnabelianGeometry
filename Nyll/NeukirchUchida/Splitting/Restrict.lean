/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.Ramification.ProfiniteInertiaMap
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Decomposition groups in the algebraic closure of ℚ

The integral closure at infinite level is viewed as a discrete Galois set.
The stabilizer of a prime surjects onto the stabilizer at each normal level.
-/

public section

open NumberField IntermediateField MulAction
open scoped Pointwise

namespace Nyll.NeukirchUchida.Splitting

variable {A : Type*} [Field A] [CharZero A] [IsGalois ℚ A]

theorem continuous_on_integers
    [TopologicalSpace (𝓞 A)] [DiscreteTopology (𝓞 A)] : ContinuousSMul Gal(A/ℚ) (𝓞 A) := by
  apply continuousSMul_iff_stabilizer_isOpen.mpr
  intro x
  convert stabilizer_isOpen_of_isIntegral (K := ℚ) (x : A) using 1
  ext g
  exact (RingOfIntegers.eq_iff (x := g • x) (y := x)).symm

private theorem invariant_integers (E : IntermediateField ℚ A) :
    Algebra.IsInvariant (𝓞 E) (𝓞 A) E.fixingSubgroup where
  isInvariant x hx := by
    have hx' : (x : A) ∈ E := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup E, mem_fixedField_iff]
      exact fun g hg ↦ congrArg RingOfIntegers.val (hx ⟨g, hg⟩)
    let a : E := ⟨x, hx'⟩
    have ha : IsIntegral ℤ a := IsIntegral.tower_bot (algebraMap E A).injective x.property
    exact ⟨⟨a, ha⟩, RingOfIntegers.ext rfl⟩

theorem map_stabilizer (E : IntermediateField ℚ A) [Normal ℚ E] (P : Ideal (𝓞 A))
    [P.IsPrime] : (stabilizer Gal(A/ℚ) P).map (AlgEquiv.restrictNormalHom E) =
      stabilizer Gal(E/ℚ) (P.under (𝓞 E)) := by
  let _ : TopologicalSpace (𝓞 A) := ⊥
  have : DiscreteTopology (𝓞 A) := ⟨rfl⟩
  have := continuous_on_integers (A := A)
  have := invariant_integers E
  have : CompactSpace E.fixingSubgroup :=
    isCompact_iff_compactSpace.mp (InfiniteGalois.fixingSubgroup_isClosed E).isCompact
  exact SchemeTheory.map_stabilizer_of_surjective_of_profinite
    (AlgEquiv.restrictNormalHom E) E.fixingSubgroup _ P
    (AlgEquiv.restrictNormalHom_surjective A) E.restrictNormalHom_ker.ge
    (fun g x ↦ RingOfIntegers.ext (g.restrictNormal_commutes E x))

theorem stabilizer_le_iff (E : IntermediateField ℚ A) [Normal ℚ E] (P : Ideal (𝓞 A))
    [P.IsPrime] : stabilizer Gal(A/ℚ) P ≤ E.fixingSubgroup ↔
      stabilizer Gal(E/ℚ) (P.under (𝓞 E)) = ⊥ := by
  rw [← map_stabilizer, Subgroup.map_eq_bot_iff, E.restrictNormalHom_ker]

omit [IsGalois ℚ A] in
theorem under_smul_restrict (E : IntermediateField ℚ A) [Normal ℚ E]
    (P : Ideal (𝓞 A)) (g : Gal(A/ℚ)) :
    (g • P).under (𝓞 E) = AlgEquiv.restrictNormalHom E g • P.under (𝓞 E) := by
  ext x
  have he : algebraMap (𝓞 E) (𝓞 A) (AlgEquiv.restrictNormalHom E g⁻¹ • x) =
      g⁻¹ • algebraMap (𝓞 E) (𝓞 A) x := RingOfIntegers.ext ((g⁻¹).restrictNormal_commutes E x)
  rw [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_under, ← map_inv, he]

theorem under_smul_eq_iff (E : IntermediateField ℚ A) [Normal ℚ E]
    (P : Ideal (𝓞 A)) [P.IsPrime] (hP : stabilizer Gal(A/ℚ) P ≤ E.fixingSubgroup)
    (g : Gal(A/ℚ)) : (g • P).under (𝓞 E) = P.under (𝓞 E) ↔ g ∈ E.fixingSubgroup := by
  rw [under_smul_restrict, ← mem_stabilizer_iff, (stabilizer_le_iff E P).mp hP,
    Subgroup.mem_bot, ← MonoidHom.mem_ker, E.restrictNormalHom_ker]

end Nyll.NeukirchUchida.Splitting
