/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.RelativeConstants
public import Nyll.NeukirchUchida.Horizontal.SquareControl
public import Nyll.NeukirchUchida.Horizontal.PlaceEven

/-!
# Specializing square classes after adjoining the absolute constants

Finite extensions stay finite after adjoining all algebraic numbers.
Thus the geometric classes of relative constants can be counted after
one specialization to a finite residue extension.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IntermediateField AlgebraicCurve

variable (K F E A : Type*) [Field K] [Field F] [Field E] [Field A]
    [CharZero K] [CharZero F] [CharZero E] [CharZero A] [Algebra K F] [Algebra K E]
    [Algebra F A] [Algebra E A] [FiniteDimensional K E] [Algebra.EssFiniteType K F]

local notation "S" => (algebraicClosure ℚ A : Set A)
local notation "R" => adjoin K S
local notation "T" => adjoin F S
local notation "U" => adjoin E S

omit [CharZero F] [CharZero K] [Algebra.EssFiniteType K F] in
private theorem finite_after_constants [Algebra K A] [IsScalarTower K E A]
    [Algebra R U] [Algebra K U] [IsScalarTower K E U] [IsScalarTower K R U]
    [Algebra.EssFiniteType R U] : FiniteDimensional R U := by
  have : Algebra.IsAlgebraic E U := isAlgebraic_adjoin fun x hx ↦
    (mem_algebraicClosure_iff.mp hx).isIntegral.tower_top
  have : Algebra.IsAlgebraic K U := Algebra.IsAlgebraic.trans K E U
  have : Algebra.IsAlgebraic R U := Algebra.IsAlgebraic.tower_top (K := K) R
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

private theorem finite_after_specialization [Algebra K A] [IsScalarTower K E A]
    [IsScalarTower K F A]
    (h : (squareExtend U '' {x : Eˣ | FlagEven x}).Finite)
    (hs : ∀ x : Kˣ, FlagEven (Units.map (algebraMap K F).toMonoidHom x) →
      FlagEven (Units.map (algebraMap K E).toMonoidHom x)) :
    (squareExtend T '' (Units.map (algebraMap K F).toMonoidHom ''
      {x : Kˣ | FlagEven (Units.map (algebraMap K F).toMonoidHom x)})).Finite := by
  obtain ⟨_, _, _, _, _⟩ :=
    relative_constant_extension K F A R S (subset_adjoin K S) le_rfl
  obtain ⟨_, _, _, _, _⟩ :=
    relative_constant_extension K E A R S (subset_adjoin K S) le_rfl
  have : FiniteDimensional R U := finite_after_constants K E A
  let s := {x : Kˣ | FlagEven (Units.map (algebraMap K F).toMonoidHom x)}
  let t := Units.map (algebraMap K R).toMonoidHom '' s
  suffices (squareExtend T '' t).Finite by
    refine this.subset ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (squareExtend_tower R T x).trans (squareExtend_tower F T x).symm⟩
  apply finite_constant_squares R T U
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine ⟨x / y, ?_, map_div _ _ _⟩
    change FlagEven _
    rw [map_div]
    exact FlagEven.div hx hy
  refine h.subset ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨_, hs x hx, (squareExtend_tower E U x).trans (squareExtend_tower R U x).symm⟩

omit [Algebra K E] [Algebra E A] [FiniteDimensional K E] [CharZero E] in
/-- One place with finite residue extension suffices to control the relative constants. -/
theorem finite_specialization [IsAlgClosed A] (v : Place K F) [CharZero v.ResidueField]
    [FiniteDimensional K v.ResidueField]
    (h : ∀ [Algebra v.ResidueField A],
      (squareExtend (adjoin v.ResidueField S) '' {x : v.ResidueFieldˣ | FlagEven x}).Finite) :
    (squareExtend T '' (Units.map (algebraMap K F).toMonoidHom ''
      {x : Kˣ | FlagEven (Units.map (algebraMap K F).toMonoidHom x)})).Finite := by
  let : Algebra K A := ((algebraMap F A).comp (algebraMap K F)).toAlgebra
  have : IsScalarTower K F A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let j : v.ResidueField →ₐ[K] A := IsAlgClosed.lift
  let : Algebra v.ResidueField A := j.toAlgebra
  have : IsScalarTower K v.ResidueField A :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (j.commutes x).symm
  exact finite_after_specialization K F v.ResidueField A h (FlagEven.specialize v)

end Nyll.NeukirchUchida.Horizontal
