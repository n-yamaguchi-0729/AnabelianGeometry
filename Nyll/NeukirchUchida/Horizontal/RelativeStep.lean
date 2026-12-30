/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.FlagSpecialization
public import Nyll.NeukirchUchida.Horizontal.CurveFinite
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.SeparatingTranscendental
public import Nyll.GaloisCohomology.FieldTheory.FiniteAlgebraicConstants

/-!
# Unramified square classes on a relative curve

On extending the constants to their algebraic closure, the geometric
classes are bounded by the curve theorem. One place with finite residue
degree controls the remaining classes, by refining it by valuations
of the residue field that admit a discrete coarsening.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IntermediateField AlgebraicCurve

universe u

variable (K F : Type u) [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
    [Algebra.EssFiniteType K F] [Algebra.EssFiniteType ℚ K]

private theorem geometric_curve (A : Type u) [Field A] [Algebra K A] [Algebra F A]
    [IsScalarTower K F A] [IsAlgClosure F A] (h : Algebra.trdeg K F = 1) :
    (squareExtend (adjoin F (algebraicClosure K A : Set A)) '' {x : Fˣ | FlagEven x}).Finite := by
  let C := algebraicClosure K A
  let L := adjoin F (C : Set A)
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed F
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed K
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap K C).injective
  obtain ⟨_, _, _, _, _⟩ :=
    relative_constant_extension K F A C C Set.Subset.rfl
      (fun _ hz ↦ subset_adjoin K _ hz)
  have hl : Algebra.trdeg C L = 1 := (relative_constant_trdeg K F A).trans h
  obtain ⟨t, ht, hfin, hsep⟩ := exists_separating_transcendental_of_trdeg_eq_one hl
  have := isCurveOver_of_transcendental ht hfin hsep
  obtain ⟨s, hs, hf, he⟩ := exists_separating_transcendental_of_trdeg_eq_one h
  have := isCurveOver_of_transcendental hs hf he
  have : ∀ v : Place K F, FiniteDimensional K v.ResidueField := IsCurveOver.finite_residueField
  refine (finite_unramified_curve C L).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨Units.map (algebraMap F L).toMonoidHom x, ?_, rfl⟩
  intro v
  let w : Place K L :=
    ⟨v.toValuationSubring, fun c ↦ by
      rw [IsScalarTower.algebraMap_apply K C L]
      exact v.algebraMap_mem' _, v.ne_top', v.isPrincipalIdealRing'⟩
  exact FlagEven.ord hx w

private theorem trdeg_finite (K E : Type u) [Field K] [Field E] [CharZero K] [CharZero E]
    [Algebra K E] [FiniteDimensional K E] : Algebra.trdeg ℚ E = Algebra.trdeg ℚ K := by
  rw [← trdeg_add_eq ℚ K, trdeg_eq_zero (R := K) (A := E), add_zero]

variable (A : Type*) [Field A] [CharZero A] [IsAlgClosed A] [Algebra F A]

local notation "S" => (algebraicClosure ℚ A : Set A)

/-- Finiteness for finite extensions of the relative constants implies finiteness
for the function field of the relative curve. -/
theorem relative_curve_step (h : Algebra.trdeg K F = 1)
    (ih : ∀ (E : Type u) [Field E] [CharZero E] [Algebra.EssFiniteType ℚ E] [Algebra E A],
      Algebra.trdeg ℚ E = Algebra.trdeg ℚ K →
      (squareExtend (adjoin E S) '' {x : Eˣ | FlagEven x}).Finite) :
    (squareExtend (adjoin F S) '' {x : Fˣ | FlagEven x}).Finite := by
  apply finite_squares_of_relative K F (AlgebraicClosure F) _ FlagEven FlagEven.div
    FlagEven.mul_sq (geometric_curve K F (AlgebraicClosure F) h)
  let C := algebraicClosure K F
  have : FiniteDimensional K C := FieldTheory.finite_algebraic_subextension K C F
  have : Algebra.EssFiniteType C F := Algebra.EssFiniteType.of_comp K C F
  have hC := trdeg_add_eq K C (A := F)
  rw [trdeg_eq_zero (R := K) (A := C), zero_add, h] at hC
  obtain ⟨t, ht, hfin, hsep⟩ := exists_separating_transcendental_of_trdeg_eq_one hC
  have := isCurveOver_of_transcendental ht hfin hsep
  obtain ⟨v⟩ := nonempty_place_of_transcendental_of_finiteDimensional C t ht hfin
  let E := v.ResidueField
  have : FiniteDimensional C E := IsCurveOver.finite_residueField v
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap C E).injective
  have : Algebra.EssFiniteType ℚ C := Algebra.EssFiniteType.comp ℚ K C
  have : Algebra.EssFiniteType ℚ E := Algebra.EssFiniteType.comp ℚ C E
  apply finite_specialization C F A v
  intro _
  exact ih E ((trdeg_finite C E).trans (trdeg_finite K C))

end Nyll.NeukirchUchida.Horizontal
