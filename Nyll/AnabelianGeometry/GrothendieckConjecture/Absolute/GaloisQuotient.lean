/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.AbsoluteQuotients
public import Nyll.AnabelianGeometry.GrothendieckConjecture.Absolute.BaseField
public import Nyll.ProCGroups.Abelian.SolvableArithmeticKernels

/-! # The canonical Galois quotient of a truncated arithmetic fundamental group -/

public section

universe u v

namespace AnabelianGeometry.Absolute

variable {k l A B : Type u} [Field k] [Field l] [Field A] [Field B]
    [CharZero k] [CharZero l] [Field.FG k] [Field.FG l]
    [Algebra k A] [Algebra l B] [IsSepClosure k A] [IsSepClosure l B]
    [IsAlgClosed A] [IsAlgClosed B]
    {G H : Type v} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [CompactSpace G] [CompactSpace H]

/-- Even when the two arithmetic maps have different codomains, the
comparison on their solvable truncations forces a unique Galois comparison. -/
theorem unique_galois_of_solvable (p : G →ₜ* Gal(A/k)) (q : H →ₜ* Gal(B/l))
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hG : Group.IsSolvable p.toMonoidHom.ker) (hH : Group.IsSolvable q.toMonoidHom.ker)
    (e : G ≃ₜ* H) :
    ∃! φ : Gal(A/k) ≃ₜ* Gal(B/l), ∀ x, φ (p x) = q (e x) := by
  have : IsAlgClosure k A := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosure l B := ⟨inferInstance, inferInstance⟩
  have := FieldTheory.essFiniteType_rat_of_fg k ‹Field.FG k›
  have := FieldTheory.essFiniteType_rat_of_fg l ‹Field.FG l›
  exact ArithmeticIsomorphisms.existsUnique_baseEquiv p.toMonoidHom q.toMonoidHom
    hp hq p.continuous_toFun q.continuous_toFun (.inr hG) (.inr hH) e

end AnabelianGeometry.Absolute
