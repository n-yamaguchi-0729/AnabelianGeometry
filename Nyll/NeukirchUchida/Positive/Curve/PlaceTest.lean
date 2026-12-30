/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Places.Evaluation.Value
public import Nyll.ValuedFieldTheory.Valuation.ComapResidueCharacteristic

/-! # A valuation criterion for multiplicative equivalences -/

@[expose] public section

namespace Nyll.NeukirchUchida.Positive

open AlgebraicCurve

local notation "Places" F:max => {V : ValuationSubring F // V ≠ ⊤}

section Orders

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
    [Algebra k K] [Algebra l L]

/-- A multiplicative equivalence carrying one valuation ring onto the
other preserves normalized orders. Multiplicativity suffices to
transport units and irreducibles of the valuation monoids. -/
theorem ord_mulEquiv_of_mem (v : Place k K) (w : Place l L) (f : K ≃* L)
    (hm : ∀ x, x ∈ v.toValuationSubring ↔ f x ∈ w.toValuationSubring) (x : K) :
    w.ord (f x) = v.ord x := by
  let e : v.toValuationSubring ≃* w.toValuationSubring :=
    { toFun := fun x ↦ ⟨f x, (hm x).mp x.property⟩
      invFun := fun y ↦ ⟨f.symm y, (hm (f.symm y)).mpr (by
        rw [f.apply_symm_apply]
        exact y.property)⟩
      left_inv := fun x ↦ Subtype.ext (f.symm_apply_apply x)
      right_inv := fun y ↦ Subtype.ext (f.apply_symm_apply y)
      map_mul' := fun x y ↦ Subtype.ext (map_mul f (x : K) (y : K)) }
  by_cases hx : x = 0
  · rw [hx, map_zero, w.ord_zero, v.ord_zero]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  obtain ⟨u, hu⟩ := v.exists_unit_mul_zpow hx hπ
  let u' : w.toValuationSubringˣ := Units.map e.toMonoidHom u
  have he : f x = ((u' : w.toValuationSubring) : L) * ((e π : L) ^ v.ord x) := by
    change f x = f ((u : v.toValuationSubring) : K) * f (π : K) ^ v.ord x
    rw [← map_zpow₀, ← map_mul, ← hu]
  rw [he]
  exact w.ord_unit_smul_zpow u' ((MulEquiv.irreducible_iff e).mpr hπ) _

/-- Test a principal unit after passing to any prolongation. -/
theorem principalUnit_iff_comap {A : Type*} [Field A] (v : Place k K)
    (i : K →+* A) (U : ValuationSubring A) (hv : U.comap i = v.toValuationSubring) (x : K) :
    v.HasValue x 1 ↔ i x - 1 ∈ U.nonunits := by
  rw [v.hasValue_iff_vanishesAt_sub, map_one]
  change (∃ hx, (⟨x - 1, hx⟩ : v.toValuationSubring) ∈
    IsLocalRing.maximalIdeal v.toValuationSubring) ↔ _
  rw [← ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal, ← hv,
    ValuationSubring.mem_nonunits_comap_iff, map_sub, map_one]

end Orders

section Test

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]

/-- A test independent of the choice of finite stage or of the
coefficient fields. It uses the actual prolongations in the closures. -/
def PreservesPlaces (e : Places A ≃ Places B) (i : K →+* A) (j : L →+* B)
    (f : K ≃* L) : Prop :=
  ∀ u x, (i x ∈ u.val ↔ j (f x) ∈ (e u).val) ∧
    (i x - 1 ∈ u.val.nonunits ↔ j (f x) - 1 ∈ (e u).val.nonunits)

variable {e : Places A ≃ Places B} {i : K →+* A} {j : L →+* B} {f : K ≃* L}

/-- The test is symmetric. -/
theorem PreservesPlaces.symm (h : PreservesPlaces e i j f) :
    PreservesPlaces e.symm j i f.symm := by
  intro w y
  obtain ⟨u, rfl⟩ := e.surjective w
  obtain ⟨x, rfl⟩ := f.surjective y
  rw [e.symm_apply_apply, f.symm_apply_apply]
  exact ⟨(h u x).1.symm, (h u x).2.symm⟩

/-- The test restricts along compatible embeddings. -/
theorem PreservesPlaces.restrict (h : PreservesPlaces e i j f)
    {D C : Type*} [Field D] [Field C] {i' : D →+* A} {j' : C →+* B} {f' : D ≃* C}
    (hc : ∀ x, ∃ y, i' x = i y ∧ j' (f' x) = j (f y)) :
    PreservesPlaces e i' j' f' := by
  intro u x
  obtain ⟨y, h1, h2⟩ := hc x
  rw [h1, h2]
  exact h u y

/-- At any two places obtained by restriction the normalized orders
and principal units already agree. -/
theorem PreservesPlaces.compare (h : PreservesPlaces e i j f)
    {k l : Type*} [Field k] [Field l] [Algebra k K] [Algebra l L]
    (v : Place k K) (w : Place l L) (u : Places A)
    (hv : u.val.comap i = v.toValuationSubring) (hw : (e u).val.comap j = w.toValuationSubring) :
    (∀ x, w.ord (f x) = v.ord x) ∧ (∀ x, w.HasValue (f x) 1 ↔ v.HasValue x 1) := by
  constructor
  · refine ord_mulEquiv_of_mem v w f (fun x ↦ ?_)
    rw [← hv, ← hw]
    exact (h u x).1
  · intro x
    rw [principalUnit_iff_comap v i _ hv, principalUnit_iff_comap w j _ hw]
    exact (h u x).2.symm

end Test

end Nyll.NeukirchUchida.Positive
