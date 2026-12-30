/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DisjointGerms
public import Nyll.NeukirchUchida.Positive.Rank.PowerRatio
public import Nyll.NeukirchUchida.Positive.AperiodicResidue
public import Nyll.ValuedFieldTheory.Valuation.Subring.Residue.ResidueEmbedding
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Detection of nonconstant functions on the moving slices -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IsLocalRing AlgebraicCurve
open Horizontal (GenericFamily germMap specialize_mem specialize)

variable {A K : Type*} [Field A] [Field K]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) A] [Algebra (ZMod p) K]
    [IsAlgClosed A] [Algebra K A] [Algebra.IsAlgebraic K A]

local notation "C" => algebraicClosure (ZMod p) A
local notation "I" => ℕ × C

private theorem constant_of_periodic (U : ValuationSubring A)
    {y : ResidueField U} (hy : ¬ Aperiodic p y) : ∃ c : C, constantReduction (ZMod p) U c = y := by
  let _ : Algebra (ZMod p) (ResidueField U) :=
    ((constantReduction (ZMod p) U).comp (algebraMap (ZMod p) C)).toAlgebra
  obtain ⟨c, hc⟩ := constant_of_power_ratio (p := p) U (a := 1) (b := y) one_ne_zero
    (Nat.zero_lt_one) (by
      rw [pow_one, pow_one, one_div]
      exact ((not_aperiodic_iff (ZMod p)).mp hy).inv)
  exact ⟨c, by simpa only [one_mul] using hc.symm⟩

omit [Algebra (ZMod p) A] [IsAlgClosed A] in
private theorem outside_of_independent_pair {E X : Type*} [Field E] [Field X]
    (j : E →+* X) (g : A →+* X) (a : A)
    (hi : let _ := j.toAlgebra
          LinearIndependent E (g ∘ ![a, 1])) : g a ∉ Set.range j := by
  let _ := j.toAlgebra
  rintro ⟨v, hv⟩
  apply (linearIndependent_fin2.mp hi).2 v
  change v • g 1 = g a
  rw [map_one, Algebra.smul_def, mul_one]
  exact hv

/-- On moving slices every function transcendental over the prime
field remains transcendental in almost every residue field. Both
the slice degree and the additive constant are allowed to vary. -/
theorem aperiodic_moving_slices {l : Ultrafilter I} {U : I → ValuationSubring A}
    (hl : l.toFilter ≤ (atTop : Filter ℕ).curry cofinite)
    (hg : GenericFamily ((atTop : Filter ℕ).curry cofinite) U)
    {x : Fin (d + 1) → K} {t : K}
    (hd : Algebra.trdeg (ZMod p) K = ↑(d + 2))
    (hx : IsTranscendenceBasis (ZMod p) (Fin.cons t x : Fin (d + 2) → K))
    (h : ∀ i : I, IndependentAt p (U i) (algebraMap K A ∘ x) ∧
      algebraMap K A (t - x 0 ^ i.1) - (i.2 : A) ∈ (U i).nonunits)
    {a : A} (ha : a ∉ C) : ∀ᶠ i in l, AperiodicResidue p (U i) a := by
  by_contra hn
  choose e _ using fun i ↦
    (U i).exists_residue_embedding (k := C) (integral_constant (ZMod p) (U i))
  let E := Germ l.toFilter C
  let g := germMap l U (fun i ↦ (e i).comp (residue (U i))) (hg.mono hl)
  let j := Germ.familyMap l.toFilter (fun i ↦ (e i).comp (constantReduction (ZMod p) (U i)))
  let b : Fin 2 → A := ![a, 1]
  have hb : LinearIndependent C b := by
    refine linearIndependent_fin2.mpr ⟨one_ne_zero, fun c he ↦ ?_⟩
    change c • (1 : A) = a at he
    rw [Algebra.smul_def, mul_one] at he
    exact ha (he ▸ c.property)
  have hi := linearIndependent_moving_germs e hl hg hd hx h hb
  have hu (i : I) : ∃ c : C, ∀ hi : a ∈ U i, ¬ AperiodicResidue p (U i) a →
      constantReduction (ZMod p) (U i) c = residue (U i) ⟨a, hi⟩ := by
    by_cases he : a ∈ U i
    · by_cases hh : AperiodicResidue p (U i) a
      · exact ⟨0, fun _ hn ↦ (hn hh).elim⟩
      obtain ⟨c, hc⟩ := constant_of_periodic (p := p) (U i)
        (y := residue (U i) ⟨a, he⟩) (fun h ↦ hh ⟨he, h⟩)
      exact ⟨c, fun _ _ ↦ hc⟩
    exact ⟨0, fun h ↦ (he h).elim⟩
  choose u hu using hu
  let v : E := Germ.ofFun u
  refine outside_of_independent_pair j g a hi ⟨v, Germ.coe_eq.mpr ?_⟩
  filter_upwards [(hg.mono hl) a, Ultrafilter.eventually_not.mpr hn] with i hr h'
  rw [specialize_mem _ _ hr]
  exact congrArg (e i) (hu i hr h')

end Nyll.NeukirchUchida.Positive
