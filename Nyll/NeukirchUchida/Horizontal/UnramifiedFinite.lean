/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.RelativeStep
public import Nyll.NeukirchUchida.Transcendental

/-!
# Finiteness of unramified geometric square classes

Induct on transcendence degree over the rationals. In the positive-dimensional
case, separate off one variable and apply the relative curve theorem. The
induction hypothesis is needed on a finite residue extension of the field of
the remaining variables.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IntermediateField

universe u

variable (F : Type u) (A : Type*) [Field F] [Field A] [CharZero F] [CharZero A]
    [Algebra F A] [IsAlgClosed A]

local notation "S" => (algebraicClosure ℚ A : Set A)

private theorem finite_even_algebraic [Algebra.IsAlgebraic ℚ F] :
    (squareExtend (adjoin F S) '' {x : Fˣ | FlagEven x}).Finite := by
  refine (Set.finite_singleton 1).subset ?_
  rintro _ ⟨x, _, rfl⟩
  have : IsAlgClosed (algebraicClosure ℚ A) := IsAlgClosure.isAlgClosed ℚ
  have hx : algebraMap F A (x : F) ∈ algebraicClosure ℚ A := by
    exact mem_algebraicClosure_iff.mpr
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x : F)).algHom (IsScalarTower.toAlgHom ℚ F A))
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (⟨_, hx⟩ : algebraicClosure ℚ A)
    (by decide : 0 < 2)
  exact (squareExtend_eq_one_iff _ _).mpr ⟨⟨_, subset_adjoin F S y.property⟩,
    Subtype.ext (congrArg (fun c : algebraicClosure ℚ A ↦ (c : A)) hy)⟩

/-- Square classes even at all places with a discrete coarsening and
finitely generated characteristic-zero residue field have finite image on
adjoining the algebraic numbers. -/
theorem finite_unramified [Algebra.EssFiniteType ℚ F] :
    (squareExtend (adjoin F S) '' {x : Fˣ | FlagEven x}).Finite := by
  suffices ∀ n : ℕ, ∀ (L : Type u) [Field L] [CharZero L] [Algebra L A]
      [Algebra.EssFiniteType ℚ L], (Algebra.trdeg ℚ L).toNat = n →
      (squareExtend (adjoin L S) '' {x : Lˣ | FlagEven x}).Finite from this _ F rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L _ _ _ _ hL
    by_cases halg : Algebra.IsAlgebraic ℚ L
    · exact finite_even_algebraic L A
    obtain ⟨x, hx⟩ : ∃ x : L, Transcendental ℚ x := by
      by_contra! he
      exact halg ⟨fun y ↦ by simpa only [Transcendental, not_not] using he y⟩
    obtain ⟨K, hK, hd, _⟩ := exists_curve_parameter hx
    have : Algebra.EssFiniteType K L := Algebra.EssFiniteType.of_comp ℚ K L
    have hd' := congrArg Cardinal.toNat hd
    rw [Cardinal.toNat_add (trdeg_lt_aleph0 ℚ K) Cardinal.one_lt_aleph0,
      Cardinal.one_toNat, hL] at hd'
    have htr : Algebra.trdeg K L = 1 := by
      have he := congrArg Cardinal.toNat (trdeg_add_eq ℚ K (A := L))
      rw [Cardinal.toNat_add (trdeg_lt_aleph0 ℚ K) (trdeg_lt_aleph0 K L), hL] at he
      exact Cardinal.toNat_eq_one.mp (by omega)
    apply relative_curve_step K L A htr
    intro E _ _ _ _ he
    exact ih _ (by omega : (Algebra.trdeg ℚ K).toNat < n) E (congrArg Cardinal.toNat he)

end Nyll.NeukirchUchida.Horizontal
