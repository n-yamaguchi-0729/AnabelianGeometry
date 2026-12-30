/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.GraphRelation
public import Nyll.NeukirchUchida.Positive.Rank.ResidueConstants
public import Nyll.NeukirchUchida.Positive.Rank.IndependentAt
public import Nyll.ValuedFieldTheory.Valuation.Subring.NonunitFibre
public import Nyll.NeukirchUchida.Horizontal.GermField
public import Mathlib.Algebra.Algebra.ZMod

/-! # Bounded polynomial tests at one moving slice -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing IntermediateField MvPolynomial AlgebraicCurve
open Horizontal (specialize specialize_mem)

variable {A k T : Type*} [Field A] [Field k] [Field T]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k]
    {U : ValuationSubring A} (e : ResidueField U →+* T) (i : k →+* T)

local notation "ρ" => specialize U (e.comp (residue U))

/-- Independent reductions remain independent in any common
ambient field over any algebraic extension of the prime field. -/
theorem IndependentAt.specialize_independent {x : Fin d → A} (hx : IndependentAt p U x) :
    let _ := i.toAlgebra
    AlgebraicIndependent k (ρ ∘ x) := by
  obtain ⟨j, s, hs, hi⟩ := hx
  intro algKT
  let _ : Algebra (ZMod p) T := (i.comp (algebraMap (ZMod p) k)).toAlgebra
  have : IsScalarTower (ZMod p) k T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let g : ResidueField U →ₐ[ZMod p] T :=
    { toRingHom := e, commutes' := DFunLike.congr_fun
        (RingHom.ext_zmod (e.comp (algebraMap (ZMod p) (ResidueField U))) _) }
  have he : ρ ∘ x = g ∘ (fun j ↦ residue U (s j)) := by
    funext a
    change ρ (x a) = _
    rw [← hs a, specialize_mem _ _ (s a).property]
    rfl
  rw [he]
  exact (hi.map' (f := g) e.injective).extendScalars k

variable [Algebra (ZMod p) A]

omit [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k] in
/-- The graph equation at a place is still a graph over any
algebraically closed coefficient field in the common overfield. -/
theorem specialize_graph [IsAlgClosed k] {x t : A} {n : ℕ}
    {c : algebraicClosure (ZMod p) A} (hx : x ∈ U) (hc : t - x ^ n - (c : A) ∈ U.nonunits) :
    ∃ a : k, ρ t = ρ x ^ n + i a := by
  let _ := i.toAlgebra
  have ha := map_constant_mem (ZMod p) k (e.comp (constantReduction (ZMod p) U)) c
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k T)] at ha
  obtain ⟨a, he⟩ := mem_bot.mp ha
  change i a = e (constantReduction (ZMod p) U c) at he
  have h₁ := U.mem_of_sub_mem_nonunits hc (integral_constant (ZMod p) U c)
  have ht : t ∈ U := by
    have h := U.add_mem _ _ h₁ (U.pow_mem hx n)
    rw [sub_add_cancel] at h
    exact h
  let z : U := ⟨t, ht⟩ - (⟨x, hx⟩ : U) ^ n
  have hz := (constantReduction_eq_iff (ZMod p) U z c).mpr hc
  refine ⟨a, ?_⟩
  rw [specialize_mem _ _ ht, specialize_mem _ _ hx, he, hz]
  change e (residue U ⟨t, ht⟩) = e (residue U ⟨x, hx⟩) ^ n + e (residue U z)
  unfold z
  rw [map_sub, map_pow, map_sub, map_pow, add_comm, sub_add_cancel]

/-- The reductions of the moving basis satisfy no equations below
the specified degree, even over the full algebraic constant field. -/
theorem IndependentAt.graph_eval [IsAlgClosed k] {x : Fin (d + 1) → A} {t : A} {n : ℕ}
    {c : algebraicClosure (ZMod p) A} (hx : IndependentAt p U x)
    (hc : t - x 0 ^ n - (c : A) ∈ U.nonunits)
    (f : MvPolynomial (Fin (d + 2)) k) (hn : f.degreeOf (Fin.succ 0) < n) :
    eval₂Hom i (ρ ∘ (Fin.cons t x : Fin (d + 2) → A)) f = 0 → f = 0 := by
  let _ := i.toAlgebra
  have hi : AlgebraicIndependent k (ρ ∘ x) := hx.specialize_independent e i
  obtain ⟨_, s, hs, _⟩ := hx
  have h₀ : x 0 ∈ U := by
    rw [← hs 0]
    exact (s 0).property
  obtain ⟨a, he⟩ := specialize_graph e i h₀ hc
  rw [Fin.comp_cons, he]
  intro h
  by_contra hf
  exact aeval_graph_ne_zero hi a hf hn h

end Nyll.NeukirchUchida.Positive
