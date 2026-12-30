module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.PlaceInertiaConstantRoots
public import Nyll.AnabelianGeometry.WeightFiltration.PlaceKummerTameValue

/-! # The common inertia parameter acting on an actual Kummer root -/

public section

noncomputable section

open AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia
open Polynomial

namespace AnabelianGeometry.WeightFiltration

private theorem exists_constant_of_pow_eq_one
    {K Ω : Type} [Field K] [IsAlgClosed K] [Field Ω] [Algebra K Ω]
    {c : Ω} {n : ℕ} (hn : 0 < n) (hc : c ^ n = 1) :
    ∃ a : K, algebraMap K Ω a = c := by
  have h : IsIntegral K c := by
    refine ⟨X ^ n - 1, monic_X_pow_sub_C 1 hn.ne', ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_one, hc, sub_self]
  exact minpoly.mem_range_of_degree_eq_one K c
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible h))

/-- The inertia automorphism with common roots parameter `t` multiplies an
actual Kummer root by the corresponding constant root to the signed order
of its radicand. The computation takes place in the original ambient field. -/
theorem placeInertiaConstantRootsEquiv_apply_root
    (K F Ω : Type) [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Field Ω]
    [Algebra K F] [Algebra F Ω] [Algebra K Ω] [IsScalarTower K F Ω] [IsSepClosure F Ω]
    (p : Place K F) [Algebra p.toValuationSubring Ω]
    [IsScalarTower p.toValuationSubring F Ω] [IsScalarTower K p.toValuationSubring Ω]
    (Q : Ideal (normalizationCommAlgCat p.toValuationSubring Ω)) [Q.IsMaximal]
    (t : (primeToRootsSystem K K).inverseLimit) (n : InvertibleExponent K)
    (f : F) (hf : f ≠ 0) (b : Ω) (hb : b ^ n.val = algebraMap F Ω f) :
    let s := actualNormalizationInertiaElement p.toValuationSubring F Ω Q
      (placeInertiaConstantRootsEquiv K F Ω p Q t)
    let r := (primeToRootsSystem K K).projection n t
    s b = algebraMap K Ω ((r.val : K) ^ p.ord f) * b := by
  intro s r
  have hn := InvertibleExponent.pos K n
  have hb0 : b ≠ 0 := by
    intro he
    rw [he, zero_pow hn.ne', eq_comm] at hb
    exact ((map_ne_zero (algebraMap F Ω)).mpr hf) hb
  have hpow : (s b / b) ^ n.val = 1 := by
    rw [div_pow, ← map_pow s, hb, s.commutes, div_self ((map_ne_zero (algebraMap F Ω)).mpr hf)]
  obtain ⟨c, hc⟩ := exists_constant_of_pow_eq_one (K := K) hn hpow
  have hv := placeKummerRatio_residue_eq_tameCoefficient_zpow K F Ω p Q
    (placeInertiaConstantRootsEquiv K F Ω p Q t) n.val hn f hf b hb0 hb c hc
  have hr := placeInertiaConstantRootsEquiv_tameCoefficient K F Ω p Q n t
  let R := (normalizationBaseResidue p.toValuationSubring Ω Q).comp
    (algebraMap K p.toValuationSubring)
  have hc' : c = (r.val : K) ^ p.ord f := by
    apply R.injective
    have hz := map_zpow₀ R (r.val : K) (p.ord f)
    exact hv.trans ((congrArg (fun z : Q.ResidueField => z ^ p.ord f) hr.symm).trans hz.symm)
  apply (div_eq_iff hb0).mp
  exact hc.symm.trans (congrArg (algebraMap K Ω) hc')

end AnabelianGeometry.WeightFiltration
