/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.PrimitiveImage
public import Nyll.NeukirchUchida.Dimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Degree bounds force descent to the original field

Choose one transcendental coordinate of the target field that generates
its compositum over the source field. Extend it to a transcendence basis.
A second primitive element from the source field then gives a single
degree bound for the compositum, leaving no room for a proper extension
of the target field.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IntermediateField Module

variable (F D A : Type*) [Field F] [Field D] [Field A] [CharZero F] [CharZero D]
    [Algebra F A] [Algebra D A] [Algebra.EssFiniteType ℚ D]

omit [CharZero F] in
private theorem degree_descent_step (R : Type*) [Field R] [CharZero R]
    [Algebra R F] [Algebra R A] [IsScalarTower R F A]
    [Algebra.IsAlgebraic R A] [FiniteDimensional R F]
    (hD : Algebra.trdeg ℚ D ≠ 0) (t : R) (ht : ∀ a, algebraMap F A a ∈ D⟮algebraMap R A t⟯)
    (hdeg : ∀ y : D, finrank R R⟮algebraMap D A y⟯ ≤ finrank R F) :
    ∀ y, algebraMap D A y ∈ Set.range (algebraMap F A) := by
  obtain ⟨d, hd⟩ := (trdeg_ne_zero_iff.mp hD).transcendental
  obtain ⟨b, _, hb⟩ := primitive_image R (algebraMap D A) hd
  let M := R⟮algebraMap D A b⟯
  have : FiniteDimensional R M := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have hF (a) : algebraMap F A a ∈ M := by
    refine adjoin_induction D (motive := fun z _ ↦ z ∈ M) ?_ hb
      (fun _ _ _ _ h h' ↦ M.add_mem h h') (fun _ _ h ↦ M.inv_mem h)
      (fun _ _ _ _ h h' ↦ M.mul_mem h h') (ht a)
    rintro _ rfl
    exact M.algebraMap_mem _
  let f : F →ₐ[R] M :=
    (IsScalarTower.toAlgHom R F A).codRestrict M.toSubalgebra hF
  have hi : Function.Injective f.toLinearMap := f.injective
  have he : finrank R F = finrank R M :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) (hdeg b)
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
  intro y
  obtain ⟨a, ha⟩ := hs ⟨_, hb y⟩
  exact ⟨a, congrArg Subtype.val ha⟩

variable [Algebra.EssFiniteType ℚ F] [Algebra.IsAlgebraic F A] [Algebra.IsAlgebraic D A]

/-- It suffices to test all rational subfields spanned by transcendence bases.
The bound is required on each element separately. -/
theorem image_subset_of_degree (hF : Algebra.trdeg ℚ F ≠ 0) (hD : Algebra.trdeg ℚ D ≠ 0)
    (h : ∀ (s : Set F), IsTranscendenceBasis ℚ ((↑) : s → F) →
      ∀ y : D, finrank (adjoin ℚ s) (adjoin ℚ s)⟮algebraMap D A y⟯ ≤
          finrank (adjoin ℚ s) F) :
    ∀ y, algebraMap D A y ∈ Set.range (algebraMap F A) := by
  obtain ⟨x, hx⟩ := (trdeg_ne_zero_iff.mp hF).transcendental
  obtain ⟨t, ht, he⟩ := primitive_image D (algebraMap F A) hx
  have h₀ : AlgebraicIndepOn ℚ id ({t} : Set F) :=
    (algebraicIndependent_singleton_iff (ι := ↥({t} : Set F)) ⟨t, rfl⟩).mpr ht
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_superset h₀
  let R := adjoin ℚ s
  have ha : Algebra.IsAlgebraic R F := by
    have halg := hb.isAlgebraic_field
    rw [Subtype.range_coe] at halg
    exact halg
  have : Algebra.EssFiniteType R F := Algebra.EssFiniteType.of_comp ℚ R F
  have : FiniteDimensional R F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : Algebra.IsAlgebraic R A := Algebra.IsAlgebraic.trans R F A
  exact degree_descent_step F D A R hD ⟨t, subset_adjoin ℚ s (hs rfl)⟩ he (h s hb)

end Nyll.NeukirchUchida.Horizontal
