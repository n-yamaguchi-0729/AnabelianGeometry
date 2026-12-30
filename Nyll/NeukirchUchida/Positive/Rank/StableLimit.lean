/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.StableLevels
public import Nyll.NeukirchUchida.Horizontal.Limit
public import Nyll.NeukirchUchida.Horizontal.ResidueKummer

/-! # Stabilizers of limits over finite Galois levels -/

public section

namespace Nyll.NeukirchUchida.Positive

open scoped Pointwise
open Filter Horizontal

variable {L B : Type*} [Field L] [Field B] [Algebra L B] [IsAlgClosure L B]

local notation "T" => separableClosure L B
local notation "I" => FiniteGaloisIntermediateField L T

/-- Functoriality of the embedding of a finite separable level. -/
theorem sepLevelMap_action (C : I) (g : Gal(B/L)) (a : C) :
    sepLevelMap C ((separableGalois L B g).restrictNormal C a) = g (sepLevelMap C a) := by
  let σ := (separableGalois L B g).restrictNormal C
  change ((σ a : T) : B) = g ((a : T) : B)
  rw [show (σ a : T) = separableGalois L B g a from
    AlgEquiv.restrictNormal_commutes _ C.toIntermediateField a, separableGalois_apply]

variable (p : ℕ) [hp : Fact p.Prime] [CharP L p]

/-- Every element of the algebraic closure has some Frobenius power
in every sufficiently large finite separable level. -/
theorem eventually_at_level (z : B) :
    ∀ᶠ C : I in atTop, ∃ n : ℕ, ∃ a : C, sepLevelMap C a = z ^ p ^ n := by
  have : CharP T p := charP_of_injective_ringHom (algebraMap L T).injective p
  have : IsPurelyInseparable T B := separableClosure.isPurelyInseparable L B
  obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem T p z
  filter_upwards [eventually_ge_atTop (FiniteGaloisIntermediateField.adjoin L ({a} : Set T))]
    with C hC
  exact ⟨n, ⟨a, FiniteGaloisIntermediateField.adjoin_simple_le_iff.mp hC⟩, ha⟩

include p in
/-- Stabilization passes to cofinal ultrafilter limits. The chosen
lifts of valuations to the algebraic closure need not themselves
be fixed by the given element. -/
theorem stable_limit_decomposition (V : I → ValuationSubring B)
    {u : Ultrafilter I} (hu : (u : Filter I) ≤ atTop) (g : Gal(B/L))
    (h : ∀ C, (separableGalois L B g).restrictNormal C ∈
      ((V C).comap (sepLevelMap C)).decompositionSubgroup L) :
    g ∈ (limitRing u V).decompositionSubgroup L := by
  apply ((limitRing u V).decompositionSubgroup L).inv_mem_iff.mp
  change g⁻¹ • limitRing u V = limitRing u V
  apply SetLike.ext
  intro z
  rw [ValuationSubring.mem_inv_pointwise_smul_iff]
  change (∀ᶠ C in u, g z ∈ V C) ↔ ∀ᶠ C in u, z ∈ V C
  apply eventually_congr
  filter_upwards [(eventually_at_level (L := L) p z).filter_mono hu] with C hC
  obtain ⟨n, a, ha⟩ := hC
  let σ := (separableGalois L B g).restrictNormal C
  let W := (V C).comap (sepLevelMap C)
  have he : σ • W = W := h C
  have hm : σ a ∈ W ↔ a ∈ W := by
    nth_rw 1 [← he]
    exact ValuationSubring.smul_mem_pointwise_smul_iff
  change sepLevelMap C (σ a) ∈ V C ↔ sepLevelMap C a ∈ V C at hm
  rw [sepLevelMap_action, ha, map_pow] at hm
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have hh (x : B) : x ∈ V C ↔ x ^ p ^ n ∈ V C :=
    ⟨fun hx ↦ (V C).pow_mem hx _, mem_of_pow_mem (V C)⟩
  exact (hh _).trans (hm.trans (hh _).symm)

end Nyll.NeukirchUchida.Positive
