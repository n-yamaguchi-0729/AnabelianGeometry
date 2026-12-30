/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.FunctionFields.RelativeClosure
public import Nyll.GaloisCohomology.HilbertianFields.FunctionFields.SeparableDescent

/-!
# Preservation of Hilbert points over a rational function field

The same tuple of germs works over a simple transcendental extension.
First the rational root theorem places all algebraic germs in a rational
function field over the enlarged constants. Then separability descends
their coefficients to the original field of the tuple.
-/

@[expose] public section

namespace HilbertianFields

open Filter IntermediateField FunctionFields

universe u v w

/-- A Hilbert point over an infinite ground field stays a Hilbert point
under a simple transcendental extension. -/
theorem IsHilbertPoint.simple_transcendental
    {K : Type u} [Field K] [Infinite K] {L : Type v} [Field L] [Algebra K L]
    {t : L} (ht : Transcendental K t) (hL : adjoin K {t} = ⊤)
    {I : Type w} {ι : Type*} {D : Ultrafilter I} {x : ι → Germ D.toFilter K}
    (hx : IsHilbertPoint K x) :
    IsHilbertPoint L (germMap (K := K) (E := L) D ∘ x) := by
  let f := germMap (K := K) (E := L) D
  have ht' : Transcendental f.fieldRange (algebraMap L (Germ D.toFilter L) t) :=
    transcendental_constant D ht
  refine ⟨independent_simple_extension f hx.independent hL ht', ?_⟩
  intro b hb
  change IsSeparable ((adjoin L (Set.range (f ∘ x))).restrictScalars K) b at hb
  change b ∈ (adjoin L (Set.range (f ∘ x))).restrictScalars K
  rw [adjoin_simple_comm_of_top hL] at hb ⊢
  exact mem_adjoin_of_embedded_point f hx ht' (fun _ ↦ mem_adjoin_of_isAlgebraic ht hL) hb

end HilbertianFields
