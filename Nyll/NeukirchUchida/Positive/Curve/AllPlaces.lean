/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.PlaceTest
public import Nyll.NeukirchUchida.Positive.Curve.PlacesEquiv
public import Nyll.NeukirchUchida.Positive.Curve.GeometricTorsion

/-! # Descending a place test over algebraic constant fields -/

public section

namespace Nyll.NeukirchUchida.Positive

open AlgebraicCurve

local notation "Places" F:max => {V : ValuationSubring F // V ≠ ⊤}

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B]

/-- A nontrivial prolongation restricts to a place on a finite
extension of a rational function field with algebraic constants. -/
theorem geometric_place {k S : Type*} [Field k] [Finite k] [Field S] [Algebra k S]
    [Algebra (separableClosure k S) K] [Algebra.IsAlgebraic K A] (t : K)
    [FiniteDimensional (IntermediateField.adjoin (separableClosure k S) ({t} : Set K)) K]
    (u : Places A) :
    ∃ v : Place (separableClosure k S) K,
      u.val.comap (algebraMap K A) = v.toValuationSubring := by
  let C := separableClosure k S
  let V := u.val.comap (algebraMap K A)
  have hn : V ≠ ⊤ := fun h ↦ u.property (u.val.eq_top_of_comap_eq_top h)
  have hm (c : C) : algebraMap C K c ∈ V := by
    rcases (mem_constants_iff k (c : S)).mp c.property with hc | ⟨n, hn, hc⟩
    · have h : c = 0 := Subtype.ext hc
      rw [h, map_zero]
      exact V.zero_mem
    · have h : c ^ n = 1 := Subtype.ext hc
      have : NeZero n := ⟨hn.ne'⟩
      apply Horizontal.mem_of_pow_mem V (n := n)
      rw [← map_pow, h, map_one]
      exact V.one_mem
  exact ⟨⟨V, hm, hn,
    ValuationSubring.isPrincipalIdealRing_of_finiteDimensional_adjoin t V hm hn⟩, rfl⟩

variable {k l : Type*} [Field k] [Field l] [Algebra k K] [Algebra l L]
    {e : Places A ≃ Places B} {f : K ≃* L}

/-- Descend the prolongation test to an equivalence of the two sets of
places, preserving normalized orders and principal units. -/
theorem PreservesPlaces.descend (h : PreservesPlaces e (algebraMap K A) (algebraMap L B) f)
    (ha : ∀ u : Places A, ∃ v : Place k K, u.val.comap (algebraMap K A) = v.toValuationSubring)
    (hb : ∀ u : Places B, ∃ w : Place l L, u.val.comap (algebraMap L B) = w.toValuationSubring) :
    ∃ p : Place k K ≃ Place l L,
      (∀ v x, (p v).ord (f x) = v.ord x) ∧
      ∀ v x, (p v).HasValue (f x) 1 ↔ v.HasValue x 1 := by
  choose u hu using curveAbove (A := A) k (K := K)
  choose p hp using fun v ↦ hb (e (u v))
  have hm (v : Place k K) (x : K) :
      x ∈ v.toValuationSubring ↔ f x ∈ (p v).toValuationSubring := by
    rw [← hu, ← hp]
    exact (h _ _).1
  have hi : Function.Injective p := by
    intro v w hvw
    apply Place.ext
    apply SetLike.ext
    intro x
    rw [hm, hm, hvw]
  have hs : Function.Surjective p := by
    intro w
    obtain ⟨a, ha'⟩ := curveAbove (A := B) l w
    obtain ⟨b, rfl⟩ := e.surjective a
    obtain ⟨v, hv⟩ := ha b
    refine ⟨v, Place.ext ?_⟩
    apply SetLike.ext
    intro y
    obtain ⟨x, rfl⟩ := f.surjective y
    rw [← hm, ← hv, ← ha']
    exact (h b x).1
  have hc (v : Place k K) := h.compare v (p v) (u v) (hu v) (hp v)
  exact ⟨Equiv.ofBijective p ⟨hi, hs⟩, fun v ↦ (hc v).1, fun v ↦ (hc v).2⟩

end Nyll.NeukirchUchida.Positive
