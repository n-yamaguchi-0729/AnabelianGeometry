/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DisjointGerms
public import Nyll.GaloisCohomology.FieldTheory.EmbeddingOrbit
public import Nyll.GaloisCohomology.FieldTheory.ClosedUltrapower

/-! # Descending finite orbits of moving specializations -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IsLocalRing GaloisCohomology
open Horizontal (GenericFamily germMap specialize_mem)

variable {A K T : Type*} [Field A] [Field K] [Field T]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) A] [Algebra (ZMod p) K]
    [IsAlgClosed A] [IsAlgClosed T] [Algebra K A] [Algebra.IsAlgebraic K A]

local notation "C" => algebraicClosure (ZMod p) A
local notation "I" => ℕ × C

/-- Any germ with finite orbit under the automorphisms fixing
the simultaneous specializations of the original field and
preserving the constant germs arises from an original function. -/
theorem moving_germ_descent {l : Ultrafilter I} {U : I → ValuationSubring A}
    (e : ∀ i, ResidueField (U i) →+* T)
    (hl : l.toFilter ≤ (atTop : Filter ℕ).curry cofinite)
    (hg : GenericFamily ((atTop : Filter ℕ).curry cofinite) U)
    {x : Fin (d + 1) → K} {t : K}
    (hd : Algebra.trdeg (ZMod p) K = ↑(d + 2))
    (hx : IsTranscendenceBasis (ZMod p) (Fin.cons t x : Fin (d + 2) → K))
    (h : ∀ i : I, IndependentAt p (U i) (algebraMap K A ∘ x) ∧
      algebraMap K A (t - x 0 ^ i.1) - (i.2 : A) ∈ (U i).nonunits)
    (z : Germ l.toFilter T) :
    let g := germMap l U (fun i ↦ (e i).comp (residue (U i))) (hg.mono hl)
    let j := Germ.familyMap l.toFilter (fun i ↦ (e i).comp (constantReduction (ZMod p) (U i)))
    {y | ∃ r : RingAut (Germ l.toFilter T), (∀ a, r (g a) = g a) ∧
      (∀ w, r w ∈ Set.range j ↔ w ∈ Set.range j) ∧ r z = y}.Finite →
      ∃ a : A, g a = z := by
  intro g j hz
  let E := Germ l.toFilter C
  let _ : Algebra C E := ((Germ.coeRingHom l.toFilter).comp (Pi.constRingHom I C)).toAlgebra
  have hc : IsAlgClosed C := IsAlgClosure.isAlgClosed (ZMod p)
  have he : IsAlgClosed E := Germ.isAlgClosed l
  have ht : IsAlgClosed (Germ l.toFilter T) := Germ.isAlgClosed l
  have hj (a : C) : g (algebraMap C A a) = j (algebraMap C E a) := by
    refine Germ.coe_eq.mpr (Eventually.of_forall fun i ↦ ?_)
    exact specialize_mem (U i) ((e i).comp (residue (U i)))
      (integral_constant (ZMod p) (U i) a)
  let b := Module.Free.chooseBasis C A
  exact range_of_finite_orbit g j hj b
    (linearIndependent_moving_germs e hl hg hd hx h b.linearIndependent) hz

end Nyll.NeukirchUchida.Positive
