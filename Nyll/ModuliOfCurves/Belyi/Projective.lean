/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Belyi.Models
public import Nyll.ModuliOfCurves.GenusZero.ThreePunctures
public import Mathlib.FieldTheory.AbsoluteGaloisGroup

/-!
# The Belyi representation on the projective line punctured at 0, 1 and ∞
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Belyi

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open GenusZero Monodromy

universe u
variable (k : Type u) [Field k]

/-- The actual open of the projective line after extension to an algebraic closure. -/
abbrev geometricLine : Scheme.{u} :=
  Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
    (tripleFiber k).hom

variable [CharZero k] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ geometricLine k)

/-- A concrete geometric base point, obtained from the rational value 2
in the normalized coordinate. -/
def basePoint : Spec (.of (AlgebraicClosure k)) ⟶ geometricLine k :=
  let i := algebraMap k (AlgebraicClosure k)
  let e := (normalizedTripleIso k).symm ≪≫ chartIso k
  atTwo (AlgebraicClosure k) ≫ (base_pullback i).isoPullback.hom ≫
    (compareFibers (Spec.map (CommRingCat.ofHom i)) e).inv

/-- The continuous action of the absolute Galois group on the geometric
étale fundamental group of the thrice punctured projective line, modulo inner
automorphisms. -/
def representation :
    Field.absoluteGaloisGroup k →ₜ* ProCGroups.ContinuousAut.Outer (Aut (fiber x)) := by
  let e := (normalizedTripleIso k).symm ≪≫ chartIso k
  let := affine_model k e
  let := connected_model k (AlgebraicClosure k) e
  exact geometricOuterAction k (AlgebraicClosure k) _ (tripleFiber k).hom x

/-- Belyi's theorem. For every algebraic extension of ℚ this representation
on the full fundamental group is faithful. -/
theorem injective [Algebra.IsAlgebraic ℚ k] :
    Function.Injective (representation k x) := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure k) :=
    Algebra.IsAlgebraic.trans ℚ k (AlgebraicClosure k)
  exact fourPoint_injective k (AlgebraicClosure k) (normalizedTripleIso k).symm x

end Nyll.ModuliOfCurves.Belyi
