/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.GraphSpecialization
public import Nyll.GaloisCohomology.FieldTheory.GermIndependence
public import Mathlib.Order.Filter.Curry

/-! # Algebraic independence over moving algebraic constants -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IsLocalRing
open Horizontal (GenericFamily germMap specialize)

variable {ι k A T : Type*} [Field k] [Field A] [Field T] [IsAlgClosed k]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k]
    [Algebra (ZMod p) A]

/-- Passing to germs along graphs of unbounded exponent recovers
the complete independent tuple, even with arbitrary varying
coefficients from the algebraic constants. -/
theorem independent_germ_graph {l : Ultrafilter ι} {U : ι → ValuationSubring A}
    (e : ∀ i, ResidueField (U i) →+* T) (j : ι → k →+* T)
    (hg : GenericFamily l U) {x : Fin (d + 1) → A} {t : A}
    {n : ι → ℕ} {c : ι → algebraicClosure (ZMod p) A} (hn : Tendsto n l atTop)
    (h : ∀ᶠ i in l, IndependentAt p (U i) x ∧ t - x 0 ^ n i - (c i : A) ∈ (U i).nonunits) :
    let _ := (Germ.familyMap l.toFilter j).toAlgebra
    AlgebraicIndependent (Germ l.toFilter k)
      (germMap l U (fun i ↦ (e i).comp (residue (U i))) hg ∘
        (Fin.cons t x : Fin (d + 2) → A)) := by
  let v : Fin (d + 2) → A := Fin.cons t x
  let y s i := specialize (U i) ((e i).comp (residue (U i))) (v s)
  apply Germ.algebraicIndependent_of_degree l.toFilter j y (Fin.succ 0)
  intro m
  filter_upwards [h, hn.eventually (eventually_gt_atTop m)] with i hi hmi
  exact fun f hf ↦ hi.1.graph_eval (e i) (j i) hi.2 f (hf.trans_lt hmi)

variable {K : Type*} [Field K] [Algebra K A]

local notation "I" => ℕ × algebraicClosure (ZMod p) A

/-- The algebraic independence criterion directly in terms of
the matched polynomial slices and the iterated cofinite filter. -/
theorem independent_moving_germs {l : Ultrafilter I} {U : I → ValuationSubring A}
    (e : ∀ i, ResidueField (U i) →+* T) (j : I → k →+* T)
    (hl : l.toFilter ≤ (atTop : Filter ℕ).curry cofinite)
    (hg : GenericFamily ((atTop : Filter ℕ).curry cofinite) U)
    {x : Fin (d + 1) → K} {t : K}
    (h : ∀ i : I, IndependentAt p (U i) (algebraMap K A ∘ x) ∧
      algebraMap K A (t - x 0 ^ i.1) - (i.2 : A) ∈ (U i).nonunits) :
    let _ := (Germ.familyMap l.toFilter j).toAlgebra
    AlgebraicIndependent (Germ l.toFilter k)
      (germMap l U (fun i ↦ (e i).comp (residue (U i))) (hg.mono hl) ∘
        (algebraMap K A ∘ (Fin.cons t x : Fin (d + 2) → K))) := by
  have hn : Tendsto (Prod.fst : I → ℕ) l.toFilter atTop := by
    intro s hs
    exact hl (eventually_curry_iff.mpr ((show ∀ᶠ a in atTop, a ∈ s from hs).mono
      (fun _ ha ↦ Eventually.of_forall fun _ ↦ ha)))
  rw [Fin.comp_cons]
  refine independent_germ_graph (l := l) e j (hg.mono hl) (c := Prod.snd) hn
    (Eventually.of_forall fun i ↦ ⟨(h i).1, ?_⟩)
  have he := (h i).2
  rw [map_sub, map_pow] at he
  exact he

end Nyll.NeukirchUchida.Positive
