/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Idempotents
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.Henselian
import StacksFrontier.RingTheory.Idempotents.Lifting

/-!
# Lifting complete orthogonal idempotents over Henselian quotients

A finite complete family of orthogonal idempotents lifts along a surjective
ring homomorphism whose kernel is a Henselian ideal.  Individual idempotents
lift by Hensel's lemma.  Their lifts are automatically orthogonal because an
idempotent in the Jacobson radical is zero; the same argument makes their sum
equal to one.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups

/-- A finite complete family of orthogonal idempotents lifts along a
surjective ring homomorphism whose kernel is a Henselian ideal. -/
theorem exists_completeOrthogonalIdempotents_lift_of_surjective_henselianRing_ker
    {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι]
    (f : R →+* S) (hf : Function.Surjective f)
    [HenselianRing R (RingHom.ker f)]
    (e : ι → S) (he : CompleteOrthogonalIdempotents e) :
    ∃ e' : ι → R, CompleteOrthogonalIdempotents e' ∧ f ∘ e' = e := by
  classical
  choose e' he'_idem he'_map using fun i ↦
    ValuationTheory.DiscreteValuationField.exists_idempotent_lift_of_surjective_henselianRing_ker
      f hf (e i) (he.idem i)
  have hjac : RingHom.ker f ≤ (⊥ : Ideal R).jacobson :=
    HenselianRing.jac.trans_eq Ideal.jacobson_bot.symm
  have he'_ortho : Pairwise (e' · * e' · = 0) := by
    intro i j hij
    apply ((he'_idem i).mul (he'_idem j)).eq_of_sub_mem_jacobson .zero
    apply hjac
    rw [sub_zero, RingHom.mem_ker, map_mul, he'_map i, he'_map j]
    exact he.ortho hij
  let horth : OrthogonalIdempotents e' := ⟨he'_idem, he'_ortho⟩
  refine ⟨e', ⟨horth, ?_⟩, funext he'_map⟩
  apply (horth.isIdempotentElem_sum (s := Finset.univ)).eq_of_sub_mem_jacobson .one
  apply hjac
  rw [RingHom.mem_ker, map_sub, map_sum, map_one]
  simp only [he'_map, he.complete, sub_self]

end EtaleFundamentalGroups
