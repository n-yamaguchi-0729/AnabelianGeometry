/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantExtension
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.Restriction.NatCardSetOfComapEqEqDeg
public import Nyll.AlgebraicCurves.Places.ConstantExtension.RamificationIndexForgetConstantsEqOneAdjoinRangeEqTop
public import Nyll.AlgebraicCurves.Places.ConstantExtension.ForgetConstantsRestrictEq
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Mathlib.LinearAlgebra.Lagrange
public import Nyll.AlgebraicCurves.Places.Restriction.OrdEqSumDegEqDegComapEq

/-! # Descent by interpolation on a residue fibre -/

@[expose] public section

namespace AlgebraicCurve.Divisor

open Polynomial Place.ConstantExtensionValuationRing
open AlgebraicCurves.Places.Proofs
open Place_natCard_setOf_comap_eq_eq_deg_of_linearDisjoint.AlgebraicCurve.CFEFibre

/-- An equivariant function on conjugate nodes which vanishes at one node
vanishes everywhere, provided its interpolant descends to the ground field. -/
private theorem zero_on_nodes {k K I A : Type*} [Field k] [Field K] [Algebra k K]
    (S : Finset I) (x y : I → K) (inj : Set.InjOn x S)
    (change : A → K ≃+* K)
    (fixed : ∀ c : K, (∀ a, change a c = c) → c ∈ Set.range (algebraMap k K))
    (lift : ∀ a i, i ∈ S → ∃ j ∈ S, change a (x j) = x i ∧ change a (y j) = y i)
    (q : k[X]) (irr : Irreducible q) (mon : q.Monic)
    (roots : ∀ i ∈ S, (q.map (algebraMap k K)).IsRoot (x i))
    {i : I} (hi : i ∈ S) (zero : y i = 0) : ∀ j ∈ S, y j = 0 := by
  classical
  let P := Lagrange.interpolate S x y
  have values (j) (hj : j ∈ S) : P.eval (x j) = y j :=
    Lagrange.eval_interpolate_at_node y inj hj
  have descent : P ∈ Polynomial.lifts (algebraMap k K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    apply fixed
    intro a
    let σ := (change a).toRingHom
    have stable : P.map σ = P := by
      apply Lagrange.eq_interpolate_of_eval_eq y inj
        (lt_of_le_of_lt Polynomial.degree_map_le (Lagrange.degree_interpolate_lt y inj))
      intro j hj
      obtain ⟨m, hm, e, b⟩ := lift a j hj
      rw [← e]
      exact (Polynomial.eval_map_apply σ (x m)).trans
        ((congrArg σ (values m hm)).trans b)
    have h := congrArg (fun Q : K[X] => Q.coeff n) stable
    change (P.map σ).coeff n = P.coeff n at h
    rw [Polynomial.coeff_map] at h
    exact h
  obtain ⟨R, hR⟩ := (Polynomial.mem_lifts P).mp descent
  have vanishes : aeval (x i) R = 0 := by
    rw [← eval_map_algebraMap, hR, values i hi, zero]
  have root : aeval (x i) q = 0 := by
    rw [← eval_map_algebraMap]
    exact roots i hi
  have divides : q ∣ R := by
    rw [minpoly.eq_of_irreducible_of_monic irr root mon]
    exact minpoly.dvd k _ vanishes
  intro j hj
  rw [← values j hj, ← hR]
  exact (roots j hj).dvd (Polynomial.map_dvd _ divides)

private theorem transport {K F : Type*} [Field K] [Field F] [Algebra K F]
    (g : SemilinearAut K F) (w : Place K F) {z : F}
    (hz : z ∈ w.toValuationSubring.nonunits) :
    g • z ∈ (g • w).toValuationSubring.nonunits := by
  have h : w.VanishesAt z :=
    ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp hz
  apply ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mpr
  apply (g • w).vanishesAt_iff.mpr
  rcases w.vanishesAt_iff.mp h with rfl | pos
  · exact Or.inl (smul_zero g)
  · right
    rw [SemilinearAut.ord_smul]
    exact pos

theorem existsUnique_pullbackConstants_eq_of_forall_smul_eq
    {k K F₀ F : Type*} [Field k] [PerfectField k] [Field K] [IsAlgClosed K]
    [Field F₀] [Field F] [Algebra k F₀] [Algebra K F] [Algebra F₀ F]
    [Algebra k K] [Algebra k F] [IsScalarTower k K F] [IsScalarTower k F₀ F]
    [Algebra.IsAlgebraic k K] [Algebra.IsIntegral F₀ F]
    [AlgebraicCurve.IsCurveOver k F₀] [AlgebraicCurve.IsCurveOver K F]
    (hfg : ∃ s : Finset F₀, IntermediateField.adjoin k (s : Set F₀) = ⊤)
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
    (hLD : ∀ (n : ℕ) (f : Fin n → F₀) (c : Fin n → K), LinearIndependent k f →
      ∑ i, algebraMap K F (c i) * algebraMap F₀ F (f i) = 0 → ∀ i, c i = 0)
    (G : Subgroup (AlgebraicCurve.SemilinearAut K F))
    (hG₀ : ∀ g ∈ G, ∀ x : F₀, g • algebraMap F₀ F x = algebraMap F₀ F x)
    (hGK : ∀ a : K, (∀ g ∈ G, AlgebraicCurve.SemilinearAut.baseAut g a = a) →
      a ∈ Set.range (algebraMap k K))
    (D : AlgebraicCurve.Divisor K F) (hD : ∀ g ∈ G, g • D = D) :
    ∃! D₀ : AlgebraicCurve.Divisor k F₀,
      AlgebraicCurve.Divisor.pullbackConstants K F D₀ = D := by
  classical
  have := essFiniteType_of_gen hfg hgen
  obtain ⟨t, _, fin, sep⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  let r : Place K F → Place k F₀ := Place.restrictConstants F₀
  have fibre (v : Place k F₀) :
      (∃ w, r w = v) ∧
      (∀ w, r w = v → (↑((w.forgetConstants (K := k)).ramificationIndex F₀) : ℤ) = 1) ∧
      ∀ w u, r w = v → r u = v → D w = D u := by
    have := IsCurveOver.finiteResidue v
    have : Algebra.IsAlgebraic k v.ResidueField := Algebra.IsAlgebraic.of_finite k _
    have : Algebra.IsSeparable k v.ResidueField :=
      Algebra.IsAlgebraic.isSeparable_of_perfectField
    obtain ⟨_, ord, degree⟩ := Place.ord_eq_and_sum_deg_eq_deg_of_comap_eq_of_linearDisjoint
      ⟨t, fin, sep⟩ hgen hLD v
    let S := Place.fiberConstants K F v
    have mem (w) : w ∈ S ↔ Over v w :=
      Place.mem_fiberConstants.trans ⟨fun h => congrArg Place.toValuationSubring h,
        fun he => Place.ext he⟩
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨w, hw⟩ : S.Nonempty := by
        by_contra empty
        have z := degree S mem
        rw [Finset.not_nonempty_iff_eq_empty.mp empty, Finset.sum_empty] at z
        exact (Module.finrank_pos (R := k) (M := v.ResidueField)).ne z
      exact ⟨w, Place.mem_fiberConstants.mp hw⟩
    · intro w hw
      obtain ⟨a, ha⟩ := v.exists_ord_eq_one
      have eq := (ord w (congrArg Place.toValuationSubring hw)).1 a
      rw [Place.ord_restrictConstants (K := k), show w.restrictConstants F₀ (K := k) = v from hw,
        ha, mul_one] at eq
      exact eq
    intro w u hw hu
    obtain ⟨z, gen⟩ := Field.exists_primitive_element k v.ResidueField
    obtain ⟨θ, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨π, irr⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
    let b := IsLocalRing.residue v.toValuationSubring θ
    let node (p : Place K F) :=
      if h : Over v p then αv p (resBij_of_isAlgClosed p) h θ else 0
    have atNode (p) (hp : Over v p) :
        node p = αv p (resBij_of_isAlgClosed p) hp θ := dite_eq_left hp
    have inj : Set.InjOn node S := by
      intro a ha c hc eq
      have ha' := (mem a).mp ha
      have hc' := (mem c).mp hc
      rw [atNode a ha', atNode c hc'] at eq
      exact eq_of_alpha_eq hgen _ _ ha' hc' irr gen
        (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable k b)) eq
    have roots (p) (hp : p ∈ S) :
        ((minpoly k b).map (algebraMap k K)).IsRoot (node p) := by
      rw [atNode p ((mem p).mp hp)]
      exact isRoot_alpha _ _ irr
    let test (p : Place K F) : K := if D w = D p then 0 else 1
    suffices all : ∀ j ∈ S, test j = 0 by
      have val := all u (Place.mem_fiberConstants.mpr hu)
      by_contra ne
      simp only [test, ite_eq_right ne, one_ne_zero] at val
    refine zero_on_nodes S node test inj (fun g : G => SemilinearAut.baseAut g.val)
      (fun c hc => hGK c (fun g hg => hc ⟨g, hg⟩)) ?_
      (minpoly k b) (minpoly.irreducible (IsIntegral.of_finite k b))
      (minpoly.monic (IsIntegral.of_finite k b)) roots
      (i := w) (Place.mem_fiberConstants.mpr hw) (ite_eq_left rfl)
    rintro ⟨g, hg⟩ p hp
    obtain ⟨a, rfl⟩ : ∃ a : Place K F, g • a = p :=
      ⟨g⁻¹ • p, smul_inv_smul g p⟩
    have above := (mem _).mp hp
    have ha : Over v a := by
      unfold Over
      rw [← show (g • a).toValuationSubring.comap (algebraMap F₀ F) = v.toValuationSubring
        from above]
      ext x
      change algebraMap F₀ F x ∈ a.toValuationSubring ↔
        algebraMap F₀ F x ∈ (g • a).toValuationSubring
      have tmem := SemilinearAut.mem_translated_ring g a.toValuationSubring (algebraMap F₀ F x)
      rw [← SemilinearAut.smul_def, hG₀ g hg] at tmem
      exact tmem.symm
    refine ⟨a, (mem a).mpr ha, ?_, ?_⟩
    · rw [atNode a ha, atNode _ above]
      symm
      apply alpha_eq_of_mem_nonunits
      have h := transport g a (theta_sub_alpha_mem (resBij_of_isAlgClosed a) ha θ)
      rw [smul_sub, hG₀ g hg, SemilinearAut.smul_algebraMap] at h
      exact h
    · have eq := SemilinearAut.divisor_smul_apply_smul g D a
      rw [hD g hg] at eq
      unfold test
      rw [eq]
      split
      · exact map_zero _
      · exact map_one _
  choose sec hsec using fun v => (fibre v).1
  let E := Finsupp.comapDomain sec D (Function.LeftInverse.injective
    (show Function.LeftInverse r sec from hsec)).injOn
  have value (B : Divisor k F₀) (p : Place K F) :
      pullbackConstants K F B p = B (r p) := by
    exact (pullbackConstants_apply B p).trans
      ((congrArg (fun n : ℤ => n * B (r p)) ((fibre (r p)).2.1 p rfl)).trans (one_mul _))
  refine ⟨E, ?_, fun B eq => ?_⟩
  · ext p
    rw [value]
    exact (fibre (r p)).2.2 _ _ (hsec _) rfl
  · ext v
    change B v = D (sec v)
    rw [← eq, value, hsec]

end AlgebraicCurve.Divisor
