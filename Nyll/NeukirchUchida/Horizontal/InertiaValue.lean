/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.InertiaTests
public import Nyll.NeukirchUchida.Horizontal.ResidueKummer

/-!
# Descent of values of radicals fixed by inertia

In residue characteristic zero the value of an inertia-fixed radical
comes from the base. Average a suitable multiple over a finite Galois
subextension. Independence of the reduced characters ensures this trace
has the required value. There is no rank or completeness hypothesis.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing

variable (K : Type*) {A : Type*} [Field K] [Field A] [Algebra K A] [IsGalois K A]
    (U : ValuationSubring A) [CharZero (ResidueField U)]

private theorem sum_fixed {E : Type*} [Field E] [Algebra K E] [IsGalois K E]
    [FiniteDimensional K E] (x : E) : ∃ a : K, algebraMap K E a = ∑ g : Gal(E/K), g x := by
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro h
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ rfl

/-- An inertia-fixed radical has the same value as a base element. -/
theorem exists_base_value_of_inertia {x : A} (hx : x ≠ 0) {n : ℕ} [NeZero n]
    (hp : ∀ g : Gal(A/K), (g x) ^ n = x ^ n)
    (h : ∀ g ∈ U.inertiaSubgroup K, g.val x = x) :
    ∃ a : K, U.valuation (algebraMap K A a / x) = 1 := by
  classical
  obtain ⟨s, hs⟩ := finite_inertia_tests K U x h
  let t := insert x ((Subtype.val : integralConjugates K U → A) '' (s : Set _))
  have : Finite t := (s.finite_toSet.image _).insert _
  let E := FiniteGaloisIntermediateField.adjoin K t
  let u : E := ⟨x, FiniteGaloisIntermediateField.subset_adjoin K _ (Set.mem_insert _ _)⟩
  let i := algebraMap E A
  let B := (integralConjugates K U).comap i
  let β (g : Gal(E/K)) : B →+* U :=
    (g.liftNormal A).toRingEquiv.toRingHom.comp (i.comp B.subtype)
      |>.codRestrict U fun b ↦ b.property (g.liftNormal A)
  let f (g : Gal(E/K)) := ((residue U).comp (β g)).toMonoidHom
  let z (g : Gal(E/K)) : U := ⟨g.liftNormal A x / x, mem_of_pow_mem U (n := n) (by
    rw [div_pow, hp, div_self (pow_ne_zero n hx)]
    exact U.one_mem)⟩
  have hw (g : Gal(E/K)) (hg : f g = f 1) : residue U (z g) = 1 := by
    have hfix : g.liftNormal A x = x := by
      apply hs
      intro b hb
      let c : E := ⟨b, FiniteGaloisIntermediateField.subset_adjoin K _
        (Set.mem_insert_of_mem _ ⟨b, hb, rfl⟩)⟩
      let a : B := ⟨c, b.property⟩
      have ha : β 1 a = atPlace K U b := Subtype.ext ((1 : Gal(E/K)).liftNormal_commutes A c)
      change f g a = residue U (atPlace K U b)
      rw [hg, ← ha]
      rfl
    have hz : z g = 1 := Subtype.ext (show g.liftNormal A x / x = 1 by rw [hfix, div_self hx])
    rw [hz, map_one]
  obtain ⟨c, hc⟩ := exists_nonzero_character_sum f (fun g ↦ residue U (z g)) 1 hw
  obtain ⟨a, ha⟩ := sum_fixed K (u * (c : E))
  let w := ∑ g : Gal(E/K), z g * β g c
  have hw₀ : residue U w ≠ 0 := by
    unfold w
    simp only [map_sum, map_mul]
    exact hc
  have he : U.subtype w = algebraMap K A a / x := by
    unfold w
    rw [IsScalarTower.algebraMap_apply K E A, ha, map_sum, map_sum, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    rw [map_mul, map_mul, map_mul]
    change g.liftNormal A (algebraMap E A u) / x * g.liftNormal A (algebraMap E A (c : E)) = _
    rw [g.liftNormal_commutes, g.liftNormal_commutes, div_mul_eq_mul_div, div_eq_mul_inv]
  refine ⟨a, ?_⟩
  rw [← he]
  exact (U.valuation_eq_one_iff w).mp ((residue_ne_zero_iff_isUnit _).mp hw₀)

end Nyll.NeukirchUchida.Horizontal
