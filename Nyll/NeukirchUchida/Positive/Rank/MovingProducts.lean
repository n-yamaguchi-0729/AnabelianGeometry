/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.ShiftedGerms
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.ProductEmbedding
public import Nyll.NeukirchUchida.Positive.Rank.DisjointGerms
public import Nyll.GaloisCohomology.FieldTheory.ClosedUltrapower
public import Nyll.ValuedFieldTheory.Valuation.Subring.Residue.ResidueEmbedding

/-! # Recovering individual functions from shifted products on moving slices -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IsLocalRing AlgebraicCurve
open Horizontal (GenericFamily germMap specialize_mem specialize)

variable {A K J : Type*} [Field A] [Field K]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) A] [Algebra (ZMod p) K]
    [IsAlgClosed A] [Algebra K A] [Algebra.IsAlgebraic K A]

local notation "C" => algebraicClosure (ZMod p) A
local notation "I" => ℕ × C

/-- Shifted products that agree, up to constants and variable
powers, with reductions of fixed functions determine each
nonconstant factor as the reduction of one fixed function.
Only finitely many shifts are needed. -/
theorem specialize_of_moving_products {l : Ultrafilter I} {U : I → ValuationSubring A}
    (hl : l.toFilter ≤ (atTop : Filter ℕ).curry cofinite)
    (hg : GenericFamily ((atTop : Filter ℕ).curry cofinite) U)
    {x : Fin (d + 1) → K} {t : K}
    (hd : Algebra.trdeg (ZMod p) K = ↑(d + 2))
    (hx : IsTranscendenceBasis (ZMod p) (Fin.cons t x : Fin (d + 2) → K))
    (h : ∀ i : I, IndependentAt p (U i) (algebraMap K A ∘ x) ∧
      algebraMap K A (t - x 0 ^ i.1) - (i.2 : A) ∈ (U i).nonunits)
    (s : Finset J) (y : ∀ i, J → ResidueField (U i)) (w : Finset C)
    (hw : 2 * s.card < w.card)
    (hv : ∀ b ∈ w, ∃ m : ℕ, m ≠ 0 ∧ ∃ a : A, ∀ᶠ i in l, ∃ ha : a ∈ U i, ∃ c : C,
      (∏ q ∈ s, (y i q - constantReduction (ZMod p) (U i) b)) ^ m =
        residue (U i) ⟨a, ha⟩ * constantReduction (ZMod p) (U i) c)
    {q : J} (hq : q ∈ s) (hy : ∀ᶠ i in l, Aperiodic p (y i q)) :
    ∃ a : A, ∀ᶠ i in l, ∃ ha : a ∈ U i, residue (U i) ⟨a, ha⟩ = y i q := by
  choose e _ using fun i ↦
    (U i).exists_residue_embedding (k := C) (integral_constant (ZMod p) (U i))
  let X := Germ l.toFilter A
  let E := Germ l.toFilter C
  let _ : Algebra C E := ((Germ.coeRingHom l.toFilter).comp (Pi.constRingHom I C)).toAlgebra
  let g := germMap l U (fun i ↦ (e i).comp (residue (U i))) (hg.mono hl)
  let j := Germ.familyMap l.toFilter (fun i ↦ (e i).comp (constantReduction (ZMod p) (U i)))
  let z (r : J) : X := Germ.ofFun fun i ↦ e i (y i r)
  have hc : IsAlgClosed C := IsAlgClosure.isAlgClosed (ZMod p)
  have he : IsAlgClosed E := Germ.isAlgClosed l
  have ht : IsAlgClosed X := Germ.isAlgClosed l
  have hj (a : C) : g (algebraMap C A a) = j (algebraMap C E a) := by
    refine Germ.coe_eq.mpr (Eventually.of_forall fun i ↦ ?_)
    exact specialize_mem (U i) ((e i).comp (residue (U i)))
      (integral_constant (ZMod p) (U i) a)
  have hm (b : C) (hb : b ∈ w) : ∃ m : ℕ, m ≠ 0 ∧ ∃ (a : A) (u : E),
      (∏ r ∈ s, (z r - g (b : A))) ^ m = g a * j u := by
    obtain ⟨m, hn, a, ha⟩ := hv b hb
    exact ⟨m, hn, a, mixed_shift_germ e (hg.mono hl) s y b m a ha⟩
  let B := Module.Free.chooseBasis C A
  have hi := linearIndependent_moving_germs e hl hg hd hx h B.linearIndependent
  obtain ⟨a, ha⟩ := range_of_mixed_products g j hj B hi s z w hw hm hq
    (outside_coefficient_germs e (y := fun i ↦ y i q) hy)
  have h' : ∀ᶠ i in l, specialize (U i) ((e i).comp (residue (U i))) a = e i (y i q) :=
    Germ.coe_eq.mp ha
  refine ⟨a, ?_⟩
  filter_upwards [h', (hg.mono hl) a] with i hi ha
  rw [specialize_mem _ _ ha] at hi
  exact ⟨ha, (e i).injective hi⟩

end Nyll.NeukirchUchida.Positive
