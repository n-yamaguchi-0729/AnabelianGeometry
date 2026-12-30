/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Algebra.BigOperators.Pi

/-!
# Specializations as germs

A specialization is defined on integral elements. Eventual integrality of
each field element supplies a field embedding into the ultraproduct. Finite
products commute with this construction.
-/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Horizontal

open Filter

variable {A Ω J : Type*} [Field A] [Field Ω] (U : ValuationSubring A) (i : U →+* Ω)

open scoped Classical in
/-- Specialization of a field element, extended by zero at its poles. -/
def specialize (x : A) : Ω :=
  if h : x ∈ U then i ⟨x, h⟩ else 0

theorem specialize_mem {x : A} (hx : x ∈ U) :
    specialize U i x = i ⟨x, hx⟩ := by
  rw [specialize, dite_eq_left hx]

theorem specialize_sub {x y : A} (hx : x ∈ U) (hy : y ∈ U) :
    specialize U i (x - y) = specialize U i x - specialize U i y := by
  rw [specialize_mem _ _ (U.sub_mem hx hy), specialize_mem _ _ hx,
    specialize_mem _ _ hy, ← map_sub]
  rfl

theorem specialize_nat (n : ℕ) : specialize U i (n : A) = n := by
  rw [specialize_mem _ _ (natCast_mem U n), ← map_natCast i]
  exact congrArg i (Subtype.ext (map_natCast U.subtype n).symm)

variable (u : Ultrafilter J) (V : J → ValuationSubring A) (e : ∀ t, V t →+* Ω)

/-- Simultaneous specialization of the whole field as germs. -/
def germMap (h : ∀ x : A, ∀ᶠ t in u.toFilter, x ∈ V t) : A →+* Germ u.toFilter Ω where
  toFun x := Germ.ofFun (fun t ↦ specialize (V t) (e t) x)
  map_zero' := by
    refine Germ.coe_eq.mpr (Eventually.of_forall fun t ↦ ?_)
    change specialize (V t) (e t) 0 = 0
    simpa using specialize_nat (V t) (e t) 0
  map_one' := by
    refine Germ.coe_eq.mpr (Eventually.of_forall fun t ↦ ?_)
    change specialize (V t) (e t) 1 = 1
    simpa using specialize_nat (V t) (e t) 1
  map_add' x y := by
    apply Germ.coe_eq.mpr
    filter_upwards [h x, h y] with t hx hy
    change specialize (V t) (e t) (x + y) = specialize (V t) (e t) x + specialize (V t) (e t) y
    rw [specialize_mem _ _ ((V t).add_mem _ _ hx hy), specialize_mem _ _ hx,
      specialize_mem _ _ hy, ← map_add]
    rfl
  map_mul' x y := by
    apply Germ.coe_eq.mpr
    filter_upwards [h x, h y] with t hx hy
    change specialize (V t) (e t) (x * y) = specialize (V t) (e t) x * specialize (V t) (e t) y
    rw [specialize_mem _ _ ((V t).mul_mem _ _ hx hy), specialize_mem _ _ hx,
      specialize_mem _ _ hy, ← map_mul]
    rfl

/-- A product identity holding eventually holds in the ultrapower. -/
theorem germ_shift_product {I : Type*} [Fintype I] (n : ℕ) (f : J → Ω) (z : I → J → Ω)
    (h : ∀ᶠ t in u.toFilter, f t = ∏ a, ((n : Ω) - z a t)) :
    (Germ.ofFun f : Germ u.toFilter Ω) = ∏ a, ((n : Germ u.toFilter Ω) - Germ.ofFun (z a)) := by
  let g : (J → Ω) →+* Germ u.toFilter Ω := Germ.coeRingHom _
  have he : g f = g (∏ a, ((n : J → Ω) - z a)) := by
    apply Germ.coe_eq.mpr
    filter_upwards [h] with t ht
    rw [Finset.prod_apply, ht]
    rfl
  rw [map_prod] at he
  simp_rw [map_sub, map_natCast] at he
  exact he

end Nyll.NeukirchUchida.Horizontal
