/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ValuedFieldTheory.Valuation.Subring.Residue.RationalCoordinates
public import Nyll.NeukirchUchida.Horizontal.AlgebraicSpecialization
public import Mathlib.Algebra.MvPolynomial.Funext

/-! # Constant specializations on a generic family of centres -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IntermediateField MvPolynomial IsLocalRing

/-- Rational centres can be chosen so that every fixed nonzero
polynomial eventually has nonzero value. -/
theorem exists_generic_centres (k ι : Type*) [Field k] [Infinite k] :
    ∃ c : Finset (MvPolynomial ι k) → ι → k,
      ∀ P : MvPolynomial ι k, P ≠ 0 → ∀ᶠ s in atTop, eval (c s) P ≠ 0 := by
  classical
  have hex (s : Finset (MvPolynomial ι k)) :
      ∃ c : ι → k, ∀ P ∈ s.erase 0, eval c P ≠ 0 := by
    let Q := ∏ P ∈ s.erase 0, P
    have hn : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ h ↦ (Finset.mem_erase.mp h).1
    have h := (not_congr (MvPolynomial.funext_iff (p := Q) (q := 0))).mp hn
    obtain ⟨c, hc⟩ := not_forall.mp h
    unfold Q at hc
    rw [map_zero, map_prod] at hc
    exact ⟨c, Finset.prod_ne_zero_iff.mp hc⟩
  choose c hc using hex
  refine ⟨c, fun P hP ↦ ?_⟩
  filter_upwards [eventually_ge_atTop ({P} : Finset (MvPolynomial ι k))] with s hs
  exact hc s P (Finset.mem_erase.mpr ⟨hP, hs (Finset.mem_singleton_self P)⟩)

variable {k ι I A : Type*} [Field k] [Field A] [Algebra k A] {l : Filter I}
    {x : ι → A} {c : I → ι → k}
    (hc : ∀ P : MvPolynomial ι k, P ≠ 0 → ∀ᶠ i in l, eval (c i) P ≠ 0)
    (U : I → ValuationSubring A)
    (hu : ∀ i a, algebraMap k A a ∈ U i)
    (hx : ∀ i j, x j - algebraMap k A (c i j) ∈ (U i).nonunits)

include hc hx in
private theorem rational_at_centres (t : adjoin k (Set.range x)) :
    ∀ᶠ i in l, ∃ y : U i, (y : A) = (t : A) ∧
      ∃ a : k, residue (U i) y = (U i).coefficientReduction (hu i) a := by
  obtain ⟨P, Q, he⟩ := (mem_adjoin_range_iff k x _).mp t.property
  by_cases hq : Q = 0
  · rw [hq, map_zero, div_zero] at he
    exact Eventually.of_forall fun i ↦ ⟨0, he.symm, 0, by rw [map_zero, map_zero]⟩
  filter_upwards [hc Q hq] with i hi
  obtain ⟨y, hy, hy'⟩ := (U i).fraction_at_centre (hu i) (hx i) P Q hi
  exact ⟨y, hy.trans he.symm, _, hy'⟩

include hc hx hu in
/-- If a transcendence basis has constant reductions at a generic
family of centres, every element of the algebraic extension also
has constant reduction eventually. -/
theorem generic_centres [IsAlgClosed k] (hb : IsTranscendenceBasis k x) (a : A) :
    ∀ᶠ i in l, ∃ b : k, a - algebraMap k A b ∈ (U i).nonunits := by
  let F := adjoin k (Set.range x)
  have := hb.isAlgebraic_field
  have hg : GenericFamily l U := by
    apply genericFamily_of_comap (K := F)
    intro t
    filter_upwards [rational_at_centres hc U hu hx t] with i hi
    obtain ⟨y, hy, _⟩ := hi
    exact show (t : A) ∈ U i from hy ▸ y.property
  let R := fun i ↦ ResidueField (U i)
  let _ : ∀ i, Algebra k (R i) := fun i ↦ ((U i).coefficientReduction (hu i)).toAlgebra
  have ha (t : F) : ∀ᶠ i in l, ∃ ht : algebraMap F A t ∈ U i,
      IsAlgebraic k (residue (U i) ⟨algebraMap F A t, ht⟩) := by
    filter_upwards [rational_at_centres hc U hu hx t] with i hi
    obtain ⟨y, hy, b, he⟩ := hi
    have ht : algebraMap F A t ∈ U i := show (t : A) ∈ U i from hy ▸ y.property
    refine ⟨ht, ?_⟩
    rw [show (⟨_, ht⟩ : U i) = y from Subtype.ext hy.symm, he]
    exact isAlgebraic_algebraMap (A := R i) b
  have h := algebraic_specialization (R := R) (K := F) (fun _ ↦ k)
    (fun i ↦ RingHom.id (R i)) hg ha a
  filter_upwards [h] with i hi
  obtain ⟨ha, he⟩ := hi
  have hm : residue (U i) ⟨a, ha⟩ ∈ algebraicClosure k (R i) :=
    mem_algebraicClosure_iff.mpr he
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k (R i))] at hm
  obtain ⟨b, hb⟩ := mem_bot.mp hm
  exact ⟨b, ((U i).coefficientReduction_eq_iff (hu i) ⟨a, ha⟩ b).mp hb⟩

end Nyll.NeukirchUchida.Horizontal
