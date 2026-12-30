/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Cyclotomic.Transfer
public import Mathlib.Topology.Instances.ZMod
public import Nyll.GaloisCohomology.Kummer.Concrete.PrimitiveRootCoordinates

/-! # A Kummer character in cyclic coordinates -/

public section

namespace Nyll.NeukirchUchida.Positive

open KummerTheory Nyll.NeukirchUchida.Cyclotomic

variable {K S : Type*} [Field K] [Field S] [Algebra K S] [Algebra.IsIntegral K S]
    {n : ℕ} [NeZero n] {ζ : Sˣ}

/-- A radical with fixed power gives an ordinary continuous additive
character when the acting group fixes the roots of unity. -/
theorem root_character (H : OpenSubgroup Gal(S/K)) (hζ : IsPrimitiveRoot ζ n)
    (hH : ∀ g ∈ H, Fixes g n) {u : S} (hu : u ≠ 0)
    (hf : ∀ g ∈ H, g (u ^ n) = u ^ n) :
    ∃ c : H → ZMod n, Continuous c ∧ (∀ g h, c (g * h) = c g + c h) ∧
      ∀ g : H, g.val u = (primitiveRootCoordinate hζ (c g) : S) * u := by
  have hroot (g : H) : (g.val u / u) ^ n = 1 := by
    rw [div_pow, ← map_pow, hf _ g.property, div_self (pow_ne_zero n hu)]
  have hex (g : H) : ∃ a : ZMod n, g.val u = (primitiveRootCoordinate hζ a : S) * u := by
    let t := rootsOfUnity.mkOfPowEq _ (hroot g)
    obtain ⟨a, ha⟩ := primitiveRootCoordinate_surjective_roots hζ t.val t.property
    refine ⟨a, ?_⟩
    rw [ha]
    exact (div_mul_cancel₀ _ hu).symm
  choose c hc using hex
  refine ⟨c, ?_, ?_, hc⟩
  · apply IsLocallyConstant.continuous
    apply (IsLocallyConstant.iff_exists_open c).mpr
    intro g
    have h := (stabilizer_isOpen_of_isIntegral (K := K) u).preimage
      (show Continuous (fun j : H ↦ g.val⁻¹ * j.val) from
        continuous_const.mul continuous_subtypeVal)
    refine ⟨_, h, ?_, fun j hj ↦ ?_⟩
    · change g.val⁻¹ * g.val ∈ MulAction.stabilizer Gal(S/K) u
      rw [inv_mul_cancel]
      exact Subgroup.one_mem _
    change g.val.symm (j.val u) = u at hj
    apply primitiveRootCoordinate_injective hζ
    apply Units.ext
    apply mul_right_cancel₀ hu
    rw [← hc, ← hc]
    exact g.val.symm_apply_eq.mp hj
  intro g h
  apply primitiveRootCoordinate_injective hζ
  apply Units.ext
  apply mul_right_cancel₀ hu
  rw [← hc, primitiveRootCoordinate_add, Units.val_mul]
  change g.val (h.val u) = _
  have hpow : (primitiveRootCoordinate hζ (c h) : S) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, primitiveRootCoordinate_pow_eq_one, Units.val_one]
  rw [hc h, map_mul, hH _ g.property _ hpow, hc g, mul_comm _ (primitiveRootCoordinate hζ (c h)
    : S), mul_assoc]

end Nyll.NeukirchUchida.Positive
