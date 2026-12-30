/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Flat.TorsionFree

/-! # Independence of the higher functions at the chosen valuation stage -/

public section

noncomputable section

open IsLocalRing

namespace AnabelianGeometry.WeightFiltration

/-- Independence after a scalar reduction with regular principal kernel lifts
along the given semilinear map. The relation module is finite, so reduction
of every coefficient and cancellation of the generator imply the claim. -/
theorem linearIndependent_of_semilinear_residue
    {A k M N I : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [Field k] [AddCommGroup M] [AddCommGroup N] [Module A M] [Module k N]
    [Finite I] (ρ : A →+* k) (f : M →ₛₗ[ρ] N) (v : I → M)
    (π : A) (hπ : π ∈ maximalIdeal A) (hReg : IsSMulRegular M π)
    (hKer : RingHom.ker ρ = Ideal.span {π})
    (hIndep : LinearIndependent k (f ∘ v)) : LinearIndependent A v := by
  let : Fintype I := Fintype.ofFinite I
  let R := LinearMap.ker (Fintype.linearCombination A v)
  have hRel : R ≤ Ideal.span {π} • R := by
    intro a ha
    have hSum : ∑ i, a i • v i = 0 := by
      simpa only [R, LinearMap.mem_ker, Fintype.linearCombination_apply] using ha
    have hRes : ∑ i, ρ (a i) • (f ∘ v) i = 0 := by
      have hApply := congrArg f hSum
      simpa only [map_sum, map_smulₛₗ, map_zero, Function.comp_apply] using hApply
    have hCoeff := Fintype.linearIndependent_iff.mp hIndep (ρ ∘ a) hRes
    have hDiv (i : I) : π ∣ a i := by
      apply Ideal.mem_span_singleton.mp
      rw [← hKer]
      exact hCoeff i
    choose b hb using hDiv
    have hab : a = π • b := funext fun i => hb i
    have hbRel : b ∈ R := by
      change Fintype.linearCombination A v b = 0
      apply hReg
      change π • Fintype.linearCombination A v b = π • (0 : M)
      rw [smul_zero, ← map_smul, ← hab, Fintype.linearCombination_apply]
      exact hSum
    rw [hab]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self π) hbRel
  have hJac : Ideal.span {π} ≤ Ring.jacobson A := by
    rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact (Ideal.span_singleton_le_iff_mem (I := maximalIdeal A)).mpr hπ
  have hR : R = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {π}) R
    (IsNoetherian.noetherian R) hRel hJac
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have hMem : a ∈ R := by
    simpa only [R, LinearMap.mem_ker, Fintype.linearCombination_apply] using ha
  rw [hR, Submodule.mem_bot] at hMem
  exact congrFun hMem i

open scoped nonZeroDivisors

/-- Over a discrete valuation ring, a normalized family which is independent
after the given residue reduction is independent in a flat module. -/
theorem linearIndependent_of_flatDVRResidue
    {A k M N I : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field k] [AddCommGroup M] [AddCommGroup N] [Module A M] [Module k N]
    [Module.Flat A M] [Finite I] (e : ResidueField A ≃+* k)
    (f : M →ₛₗ[e.toRingHom.comp (residue A)] N) (v : I → M)
    (hIndep : LinearIndependent k (f ∘ v)) : LinearIndependent A v := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hMax : maximalIdeal A = Ideal.span {π} := hπ.maximalIdeal_eq
  have hMem : π ∈ maximalIdeal A := hMax.symm ▸ Ideal.mem_span_singleton_self π
  have hRegular : IsSMulRegular M π := Module.Flat.isSMulRegular_of_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr hπ.ne_zero)
  have hKernel : RingHom.ker (e.toRingHom.comp (residue A)) = Ideal.span {π} := by
    rw [← hMax, ← ker_residue]
    ext r
    exact e.injective.eq_iff' (map_zero e)
  exact linearIndependent_of_semilinear_residue _ f v π hMem hRegular hKernel hIndep

end AnabelianGeometry.WeightFiltration
