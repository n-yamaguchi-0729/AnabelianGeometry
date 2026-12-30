/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.Topology.FrobeniusPowers
public import Nyll.NeukirchUchida.Cyclotomic.Transfer
public import Mathlib.Algebra.Algebra.ZMod

/-! # Frobenius powers at a finite coefficient level -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic FiniteField

variable {Ω : Type*} [Field Ω] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) Ω]
    [IsAlgClosure (ZMod p) Ω]

include p in
/-- A single automorphism of the algebraic constants acts as a nonnegative
power of Frobenius on any prescribed group of roots of unity. -/
theorem frobenius_power_on_roots (ρ : Ω ≃+* Ω) (n : ℕ) [NeZero n] :
    ∃ a : ℕ, ∀ x : Ω, x ^ n = 1 → ρ x = x ^ (p ^ a) := by
  let g : Gal(Ω/ZMod p) := AlgEquiv.ofCommutes ρ (fun x ↦
    DFunLike.congr_fun (RingHom.ext_zmod (ρ.toRingHom.comp (algebraMap (ZMod p) Ω))
      (algebraMap (ZMod p) Ω)) x)
  let H := rootStabilizer (ZMod p) Ω n
  let O := {s : Gal(Ω/ZMod p) | g⁻¹ * s ∈ H}
  have ho : IsOpen O := H.isOpen.preimage (continuous_const.mul continuous_id)
  have hg : g ∈ O := show g⁻¹ * g ∈ H by rw [inv_mul_cancel]; exact H.one_mem
  obtain ⟨a, ha⟩ := (GaloisCohomology.denseRange_frobenius_pow (ZMod p) Ω).exists_mem_open
    ho ⟨g, hg⟩
  refine ⟨a, fun x hx ↦ ?_⟩
  have h : g.symm ((frobeniusAlgEquivOfAlgebraic (ZMod p) Ω ^ a) x) = x :=
    mem_rootStabilizer.mp ha x hx
  have he := (g.symm_apply_eq.mp h).symm
  rw [AlgEquiv.coe_pow, coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card] at he
  exact he

end Nyll.NeukirchUchida.Positive
