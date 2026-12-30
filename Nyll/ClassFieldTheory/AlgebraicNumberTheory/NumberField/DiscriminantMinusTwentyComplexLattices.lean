/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Group.Quotient
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.DiscriminantMinusTwenty

/-! # The two maps of complex lattice quotients of discriminant −20 -/

@[expose] public section

noncomputable section

namespace Zsqrtd

private abbrev R := ℤ√(-5)

/-- The complex realization taking the quadratic generator to `√5 I`. -/
def negFiveComplexEmbedding : ℤ√(-5) →+* ℂ :=
  Zsqrtd.lift ⟨(Real.sqrt 5 : ℂ) * Complex.I, by
    rw [← pow_two, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.I_sq]
    norm_num⟩

theorem negFiveComplexEmbedding_injective : Function.Injective negFiveComplexEmbedding := by
  unfold negFiveComplexEmbedding
  exact Zsqrtd.lift_injective _ fun n hn => by nlinarith [mul_self_nonneg n]

private def lattice (J : Ideal R) : AddSubgroup ℂ :=
  J.toAddSubgroup.map negFiveComplexEmbedding.toAddMonoidHom

private abbrev s : R := 1 + sqrtd
private abbrev twoIdeal : Ideal R := Ideal.span ({(2 : R), s} : Set R)
private abbrev threeIdeal : Ideal R := Ideal.span ({(3 : R), s} : Set R)

/-- The complex lattice obtained from the full quadratic order. -/
def negFiveFullComplexLattice : AddSubgroup ℂ :=
  (⊤ : AddSubgroup (ℤ√(-5))).map negFiveComplexEmbedding.toAddMonoidHom

/-- The complex lattice obtained from the ideal `(2, 1 + √(-5))`. -/
def negFiveIdealComplexLattice : AddSubgroup ℂ :=
  (Ideal.span ({(2 : ℤ√(-5)), 1 + sqrtd} : Set (ℤ√(-5)))).toAddSubgroup.map
    negFiveComplexEmbedding.toAddMonoidHom

/-- The complex scalar inducing the degree-three map of lattice quotients. -/
def negFiveDegreeThreeScalar : ℂ := negFiveComplexEmbedding (1 + sqrtd) / 2

private theorem degreeThreeScalar_ne_zero : negFiveDegreeThreeScalar ≠ 0 := by
  apply div_ne_zero (fun h => ?_) (by norm_num)
  have hs : s ≠ 0 := by decide
  exact hs (negFiveComplexEmbedding_injective (h.trans (map_zero negFiveComplexEmbedding).symm))

private theorem scale_two : negFiveDegreeThreeScalar * negFiveComplexEmbedding 2 =
    negFiveComplexEmbedding s := by
  rw [negFiveDegreeThreeScalar, map_ofNat]
  ring

private theorem scale_s : negFiveDegreeThreeScalar * negFiveComplexEmbedding s =
    negFiveComplexEmbedding (s - 3) := by
  have h : s * s = 2 * (s - 3) := by decide
  calc
    _ = negFiveComplexEmbedding (s * s) / 2 := by rw [negFiveDegreeThreeScalar, map_mul]; ring
    _ = negFiveComplexEmbedding (s - 3) := by rw [h, map_mul, map_ofNat]; ring

private theorem scale_combination (a b : R) :
    negFiveDegreeThreeScalar * negFiveComplexEmbedding (a * 2 + b * s) =
      negFiveComplexEmbedding ((a + b) * s - b * 3) := by
  calc
    _ = negFiveComplexEmbedding a * (negFiveDegreeThreeScalar * negFiveComplexEmbedding 2) +
        negFiveComplexEmbedding b * (negFiveDegreeThreeScalar * negFiveComplexEmbedding s) := by
      rw [map_add, map_mul, map_mul]
      ring
    _ = _ := by
      rw [scale_two, scale_s]
      simp only [map_sub, map_add, map_mul]
      ring

private theorem scale_ideal_lattice :
    negFiveIdealComplexLattice.map (AddMonoidHom.mulLeft negFiveDegreeThreeScalar) =
      lattice threeIdeal := by
  apply le_antisymm
  · rintro z ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hx
    have hy : (a + b) * s - b * 3 ∈ threeIdeal := by
      exact Ideal.mem_span_pair.mpr ⟨-b, a + b, by ring⟩
    refine ⟨_, hy, ?_⟩
    change negFiveComplexEmbedding ((a + b) * s - b * 3) =
      negFiveDegreeThreeScalar * negFiveComplexEmbedding x
    rw [← hab, scale_combination]
  · rintro z ⟨x, hx, rfl⟩
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hx
    let y := (a + b) * 2 + (-a) * s
    have hy : y ∈ twoIdeal := Ideal.mem_span_pair.mpr ⟨a + b, -a, rfl⟩
    refine ⟨negFiveComplexEmbedding y, ⟨y, hy, rfl⟩, ?_⟩
    change negFiveDegreeThreeScalar * negFiveComplexEmbedding y = negFiveComplexEmbedding x
    rw [show y = (a + b) * 2 + (-a) * s from rfl, scale_combination, ← hab]
    congr 1
    ring

private theorem lattice_relIndex (J : Ideal R) :
    (lattice J).relIndex negFiveFullComplexLattice = J.toAddSubgroup.index := by
  change (J.toAddSubgroup.map negFiveComplexEmbedding.toAddMonoidHom).relIndex
    ((⊤ : AddSubgroup R).map negFiveComplexEmbedding.toAddMonoidHom) = J.toAddSubgroup.index
  rw [AddSubgroup.relIndex_map_map_of_injective J.toAddSubgroup ⊤
    negFiveComplexEmbedding_injective, AddSubgroup.relIndex_top_right]

private theorem quotient_lattice_map {I J : AddSubgroup ℂ} (f : ℂ →+ ℂ)
    (hf : Function.Bijective f) (hc : Continuous f) (h : I.map f ≤ J) :
    ∃ g : (ℂ ⧸ I) →+ (ℂ ⧸ J), Continuous g ∧ Function.Surjective g ∧
      (∀ z, g (QuotientAddGroup.mk' I z) = QuotientAddGroup.mk' J (f z)) ∧
      Nat.card g.ker = (I.map f).relIndex J := by
  have hIJ : I ≤ J.comap f := AddSubgroup.map_le_iff_le_comap.mp h
  let g := QuotientAddGroup.map I J f hIJ
  have hg : Continuous g := by
    apply (QuotientAddGroup.isQuotientMap_mk I).continuous_iff.mpr
    exact QuotientAddGroup.continuous_mk.comp hc
  have hs := QuotientAddGroup.map_surjective_of_surjective I J f
    (QuotientAddGroup.mk_surjective.comp hf.surjective) hIJ
  refine ⟨g, hg, hs, fun z => QuotientAddGroup.map_mk' I J f hIJ z, ?_⟩
  calc
    Nat.card g.ker = I.relIndex (J.comap f) := by
      rw [show g.ker = (J.comap f).map (QuotientAddGroup.mk' I) from
        QuotientAddGroup.ker_map I J f hIJ, ← AddSubgroup.relIndex_ker, QuotientAddGroup.ker_mk']
    _ = (I.map f).relIndex J := by
      rw [← AddSubgroup.relIndex_map_map_of_injective I (J.comap f) hf.injective,
        AddSubgroup.map_comap_eq_self_of_surjective hf.surjective]

/-- The quotient map induced by the identity on `ℂ` is surjective with two
kernel elements. -/
theorem exists_negFiveComplexLattice_degreeTwo :
    ∃ f : (ℂ ⧸ negFiveIdealComplexLattice) →+ (ℂ ⧸ negFiveFullComplexLattice),
      Continuous f ∧ Function.Surjective f ∧
      (∀ z, f (QuotientAddGroup.mk' negFiveIdealComplexLattice z) =
        QuotientAddGroup.mk' negFiveFullComplexLattice z) ∧ Nat.card f.ker = 2 := by
  have h : negFiveIdealComplexLattice.map (AddMonoidHom.id ℂ) ≤ negFiveFullComplexLattice := by
    rw [AddSubgroup.map_id]
    exact AddSubgroup.map_mono (show twoIdeal.toAddSubgroup ≤ (⊤ : AddSubgroup R) from le_top)
  obtain ⟨f, hc, hs, hf, hn⟩ := quotient_lattice_map (AddMonoidHom.id ℂ)
    ⟨Function.injective_id, Function.surjective_id⟩ continuous_id h
  refine ⟨f, hc, hs, hf, hn.trans ?_⟩
  rw [AddSubgroup.map_id]
  change (lattice twoIdeal).relIndex negFiveFullComplexLattice = 2
  rw [lattice_relIndex]
  exact (negFive_ideal_lattice_indices).1

/-- Multiplication by `(1 + √(-5))/2` descends to the quotient map with
three kernel elements on the specified complex lattices. -/
theorem exists_negFiveComplexLattice_degreeThree :
    ∃ f : (ℂ ⧸ negFiveIdealComplexLattice) →+ (ℂ ⧸ negFiveFullComplexLattice),
      Continuous f ∧ Function.Surjective f ∧
      (∀ z, f (QuotientAddGroup.mk' negFiveIdealComplexLattice z) =
        QuotientAddGroup.mk' negFiveFullComplexLattice (negFiveDegreeThreeScalar * z)) ∧
      Nat.card f.ker = 3 := by
  let a := AddMonoidHom.mulLeft negFiveDegreeThreeScalar
  have ha : Function.Bijective a := ⟨mul_right_injective₀ degreeThreeScalar_ne_zero, fun z =>
    ⟨negFiveDegreeThreeScalar⁻¹ * z, by
      change negFiveDegreeThreeScalar * (negFiveDegreeThreeScalar⁻¹ * z) = z
      rw [← mul_assoc, mul_inv_cancel₀ degreeThreeScalar_ne_zero, one_mul]⟩⟩
  have h : negFiveIdealComplexLattice.map a ≤ negFiveFullComplexLattice := by
    rw [scale_ideal_lattice]
    exact AddSubgroup.map_mono (show threeIdeal.toAddSubgroup ≤ (⊤ : AddSubgroup R) from le_top)
  obtain ⟨f, hc, hs, hf, hn⟩ := quotient_lattice_map a ha
    (continuous_const.mul continuous_id) h
  refine ⟨f, hc, hs, hf, hn.trans ?_⟩
  rw [scale_ideal_lattice, lattice_relIndex]
  obtain ⟨e₀⟩ := negFive_span_quotient 3 (by decide)
  have e : (R ⧸ threeIdeal) ≃+* ZMod 3 := by
    simpa only [threeIdeal, s, Nat.cast_ofNat] using e₀
  change Nat.card (R ⧸ threeIdeal) = 3
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

end Zsqrtd
