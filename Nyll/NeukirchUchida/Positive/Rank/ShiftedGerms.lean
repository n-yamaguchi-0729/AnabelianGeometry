/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.MovingGerms
public import Nyll.NeukirchUchida.Positive.AperiodicResidue

/-! # Finite product constraints on varying residue fields -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IsLocalRing
open Horizontal (GenericFamily germMap specialize specialize_mem)

variable {ι J A T : Type*} [Field A] [Field T]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) A]
    {l : Ultrafilter ι} {U : ι → ValuationSubring A} (e : ∀ i, ResidueField (U i) →+* T)

local notation "C" => algebraicClosure (ZMod p) A

/-- Aperiodic values at almost all places cannot belong to the
image of the varying algebraic constants in the common ultrapower. -/
theorem outside_coefficient_germs {y : ∀ i, ResidueField (U i)}
    (h : ∀ᶠ i in l, Aperiodic p (y i)) :
    (Germ.ofFun (fun i ↦ e i (y i)) : Germ l.toFilter T) ∉
      Set.range (Germ.familyMap l.toFilter
        (fun i ↦ (e i).comp (constantReduction (ZMod p) (U i)))) := by
  rintro ⟨v, hv⟩
  revert hv
  refine Germ.inductionOn v fun u hu ↦ ?_
  have he : ∀ᶠ i in l, e i (constantReduction (ZMod p) (U i) (u i)) = e i (y i) :=
    Germ.coe_eq.mp hu
  obtain ⟨i, hi, hi'⟩ := (h.and he).exists
  let f := constantReduction (ZMod p) (U i)
  let _ : Algebra (ZMod p) (ResidueField (U i)) := (f.comp (algebraMap (ZMod p) C)).toAlgebra
  rw [← (e i).injective hi'] at hi
  exact hi.transcendental (ZMod p) (mem_algebraicClosure_iff.mp
    (map_constant_mem (ZMod p) (ZMod p) f (u i)))

/-- A product identity at almost all places yields a mixed product
in the common ultrapower. The scalar multiplying the specialized
function can vary arbitrarily from one place to the next. -/
theorem mixed_shift_germ (hg : GenericFamily l.toFilter U) (s : Finset J)
    (y : ∀ i, J → ResidueField (U i)) (b : C) (m : ℕ) (a : A)
    (h : ∀ᶠ i in l, ∃ ha : a ∈ U i, ∃ c : C,
      (∏ q ∈ s, (y i q - constantReduction (ZMod p) (U i) b)) ^ m =
        residue (U i) ⟨a, ha⟩ * constantReduction (ZMod p) (U i) c) :
    let g := germMap l U (fun i ↦ (e i).comp (residue (U i))) hg
    let j := Germ.familyMap l.toFilter (fun i ↦ (e i).comp (constantReduction (ZMod p) (U i)))
    ∃ u : Germ l.toFilter C, (∏ q ∈ s, ((Germ.ofFun (fun i ↦ e i (y i q)) : Germ l.toFilter T)
      - g (b : A))) ^ m = g a * j u := by
  classical
  let ρ (x : A) (i : ι) := specialize (U i) ((e i).comp (residue (U i))) x
  let z (q : J) (i : ι) := e i (y i q)
  let P := (∏ q ∈ s, (z q - ρ (b : A))) ^ m
  let Q (i : ι) (c : C) := P i = ρ a i * e i (constantReduction (ZMod p) (U i) c)
  have hu (i : ι) : ∃ u : C, (∃ c, Q i c) → Q i u := by
    by_cases h : ∃ c, Q i c
    · exact ⟨h.choose, fun _ ↦ h.choose_spec⟩
    exact ⟨0, fun h' ↦ (h h').elim⟩
  choose u hu using hu
  let π : (ι → T) →+* Germ l.toFilter T := Germ.coeRingHom _
  have he : π P = π (ρ a * fun i ↦ e i (constantReduction (ZMod p) (U i) (u i))) := by
    apply Germ.coe_eq.mpr
    filter_upwards [h] with i hi
    obtain ⟨ha, c, hc⟩ := hi
    refine hu i ⟨c, ?_⟩
    have hb : ρ (b : A) i = e i (constantReduction (ZMod p) (U i) b) :=
      specialize_mem _ _ (integral_constant (ZMod p) (U i) b)
    have ha' : ρ a i = e i (residue (U i) ⟨a, ha⟩) := specialize_mem _ _ ha
    unfold Q P
    simp only [Pi.pow_apply, Finset.prod_apply, Pi.sub_apply, hb, ha', z]
    simpa only [map_pow, map_prod, map_sub, map_mul] using congrArg (e i) hc
  unfold P at he
  rw [map_pow, map_prod, map_mul] at he
  simp_rw [map_sub] at he
  exact ⟨Germ.ofFun u, he⟩

end Nyll.NeukirchUchida.Positive
