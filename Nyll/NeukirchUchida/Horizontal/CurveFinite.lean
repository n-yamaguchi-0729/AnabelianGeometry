/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.SquareFinite
public import Nyll.NeukirchUchida.Horizontal.CurveSystem

/-! # Unramified square classes on a geometric curve -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open AlgebraicCurve KummerMap

/-- A function with even orders at every point has one of finitely many
square classes. No bound on the support of its divisor is needed. -/
theorem finite_unramified_curve (k F : Type*) [Field k] [Field F] [Algebra k F] [CharZero k]
    [IsAlgClosed k] [Algebra.EssFiniteType k F] [IsCurveOver k F] :
    Set.Finite (classOf 2 '' {a : Fˣ | ∀ v : Place k F, Even (v.ord a.val)}) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨r, V, s, hr, hv, hs, he⟩ := exists_curve_square_system k F
  exact (finite_square_classes hr hs).subset (Set.image_mono fun a ha ↦ he a a.ne_zero ha)

end Nyll.NeukirchUchida.Horizontal
