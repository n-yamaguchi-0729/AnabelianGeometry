/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.Absolute.GaloisQuotient
public import Nyll.ProCGroups.Abelian.ArithmeticDerivedRepointing

/-! # Unmarked mixed comparisons over different fields -/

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
    (σ : Set ℕ) (p : G →ₜ* Gal(A/k)) (q : H →ₜ* Gal(B/l))

/-- An arbitrary comparison determines the isomorphism of arithmetic quotients. -/
theorem uniqueMixedGalois (hp : Function.Surjective p) (hq : Function.Surjective q)
    (e : ArithmeticQuotient σ p.ker ≃ₜ* ArithmeticQuotient σ q.ker) :
    ∃! φ : Gal(A/k) ≃ₜ* Gal(B/l), ∀ z,
      φ (arithmeticProjection σ p z) = arithmeticProjection σ q (e z) := by
  refine unique_galois_of_solvable
    (arithmeticProjection σ p) (arithmeticProjection σ q)
    ?_ ?_ (isSolvable_ker_arithmeticProjection p σ)
    (isSolvable_ker_arithmeticProjection q σ) e
  · intro x
    obtain ⟨z, rfl⟩ := hp x
    exact ⟨arithmeticMk σ p.ker z, rfl⟩
  intro x
  obtain ⟨z, rfl⟩ := hq x
  exact ⟨arithmeticMk σ q.ker z, rfl⟩

omit [Field.FG k] [Field.FG l] [IsAlgClosed A] [IsAlgClosed B] in
/-- Transport along the actual path on the target, retaining every original
representative and the original comparison. -/
theorem repointMixed
    (e : ArithmeticQuotient σ p.ker ≃ₜ* ArithmeticQuotient σ q.ker)
    (φ : Gal(A/k) ≃ₜ* Gal(B/l))
    (he : ∀ z, φ (arithmeticProjection σ p z) = arithmeticProjection σ q (e z))
    [CompactSpace J] (r : J →ₜ* Gal(A/k)) (t : H ≃ₜ* J) (ht : ∀ z, φ (r (t z)) = q z) :
    ∃ b : ArithmeticQuotient σ q.ker ≃ₜ* ArithmeticQuotient σ r.ker,
      (∀ z, b (arithmeticMk σ q.ker z) = arithmeticMk σ r.ker (t z)) ∧
      ∀ z, arithmeticProjection σ r (b (e z)) = arithmeticProjection σ p z := by
  let b : ArithmeticQuotient σ q.ker ≃ₜ* ArithmeticQuotient σ r.ker :=
    arithmeticCongr σ q.ker r.ker t (ker_map_of_repointing q r φ t ht)
  refine ⟨b, fun _ ↦ rfl, fun z ↦ φ.injective ?_⟩
  rw [he]
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (arithmeticKernel σ q.ker) (e z)
  rw [← hx]
  exact ht x

end AnabelianGeometry.Absolute
