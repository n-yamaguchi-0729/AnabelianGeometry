/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.Absolute.GaloisQuotient
public import Nyll.ProCGroups.Abelian.ArithmeticDerivedRepointing

/-! # Unmarked three-step comparisons over different fields -/

public section

universe u v

open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.Absolute

variable {k l A B : Type u} [Field k] [Field l] [Field A] [Field B]
    [CharZero k] [CharZero l] [Field.FG k] [Field.FG l]
    [Algebra k A] [Algebra l B] [IsSepClosure k A] [IsSepClosure l B]
    [IsAlgClosed A] [IsAlgClosed B]
    {G H J : Type v} [Group G] [Group H] [Group J]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace J]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup J]
    [CompactSpace G] [CompactSpace H]
    (p : G →ₜ* Gal(A/k)) (q : H →ₜ* Gal(B/l))

/-- An arbitrary comparison determines the isomorphism of arithmetic quotients. -/
theorem uniqueThreeStepGalois (hp : Function.Surjective p) (hq : Function.Surjective q)
    (e : ArithmeticThreeStepQuotient p.ker ≃ₜ* ArithmeticThreeStepQuotient q.ker) :
    ∃! φ : Gal(A/k) ≃ₜ* Gal(B/l), ∀ z,
      φ (arithmeticThreeStepProjection p z) = arithmeticThreeStepProjection q (e z) := by
  refine unique_galois_of_solvable
    (arithmeticThreeStepProjection p) (arithmeticThreeStepProjection q)
    ?_ ?_ (isSolvable_ker_arithmeticThreeStepProjection p)
    (isSolvable_ker_arithmeticThreeStepProjection q) e
  · intro x
    obtain ⟨z, rfl⟩ := hp x
    exact ⟨arithmeticThreeStepMk p.ker z, rfl⟩
  intro x
  obtain ⟨z, rfl⟩ := hq x
  exact ⟨arithmeticThreeStepMk q.ker z, rfl⟩

omit [CharZero k] [CharZero l] [Field.FG k] [Field.FG l] [IsSepClosure k A]
  [IsSepClosure l B] [IsAlgClosed A] [IsAlgClosed B] [CompactSpace G] [CompactSpace H] in
/-- Transport along the actual path on the target, retaining every original
representative and the original comparison. -/
theorem repointThreeStep
    (e : ArithmeticThreeStepQuotient p.ker ≃ₜ* ArithmeticThreeStepQuotient q.ker)
    (φ : Gal(A/k) ≃ₜ* Gal(B/l))
    (he : ∀ z, φ (arithmeticThreeStepProjection p z) = arithmeticThreeStepProjection q (e z))
    (r : J →ₜ* Gal(A/k)) (t : H ≃ₜ* J) (ht : ∀ z, φ (r (t z)) = q z) :
    ∃ b : ArithmeticThreeStepQuotient q.ker ≃ₜ* ArithmeticThreeStepQuotient r.ker,
      (∀ z, b (arithmeticThreeStepMk q.ker z) = arithmeticThreeStepMk r.ker (t z)) ∧
      ∀ z, arithmeticThreeStepProjection r (b (e z)) = arithmeticThreeStepProjection p z := by
  let b : ArithmeticThreeStepQuotient q.ker ≃ₜ* ArithmeticThreeStepQuotient r.ker :=
    ProCGroups.QuotientGroup.congrₜ (arithmeticThirdDerived q.ker) (arithmeticThirdDerived r.ker) t
      (embeddedDerived_map_of_repointing q r φ t ht 3)
  refine ⟨b, fun _ ↦ rfl, fun z ↦ φ.injective ?_⟩
  rw [he]
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (arithmeticThirdDerived q.ker) (e z)
  rw [← hx]
  exact ht x

end AnabelianGeometry.Absolute
