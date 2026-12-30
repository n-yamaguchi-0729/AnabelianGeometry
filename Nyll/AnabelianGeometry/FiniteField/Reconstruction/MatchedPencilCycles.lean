/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.CyclicPencilTest
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilAnchors
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilMatchingOrders
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilScaledCoordinate
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ScaledCyclicRatio

/-!
# From cyclic products to matched pencils

Choose a coordinate with its pole at the first selected point, then
translate it so that its value at the second selected point is zero.
A third observation in another fiber fixes the remaining scale.
-/

public section

namespace AlgebraicCurve.Divisor

open Filter AnabelianGeometry.FunctionField AnabelianGeometry.FiniteField

variable {K F G : Type*} [Field K] [IsAlgClosed K]
  [Field F] [Algebra K F] [IsCurveOver K F]
  [Field G] [Algebra K G] [IsCurveOver K G]

omit [IsCurveOver K G] in
private theorem exists_cyclic_observations
    (e : Place K F ≃ Place K G) (A : Divisor K F) (hA : ell A = 2)
    (ht : ∃ᶠ Q in cofinite, ∀ᶠ P in cofinite, ∀ᶠ R in cofinite,
      PreservesPencilCyclesAt e A P Q R) :
    ∃ (P Q R : Place K F) (D : Divisor K F) (x : F) (m : K),
      D ∈ completeLinearSystem A ∧ x ∈ LSpace D ∧ P.HasValue x 0 ∧ Q.ord x < 0 ∧
        R.HasValue x m ∧ m ≠ 0 ∧ PreservesPencilCyclesAt e A P Q R := by
  obtain ⟨Q, hQ, B, -, D, hd, E, he, hq, hq', hb, hb'⟩ :=
    exists_pencil_anchors hA (frequently_cofinite_iff_infinite.mp ht)
  have : Infinite (Place K F) := IsCurveOver.infinite_places Q
  obtain ⟨u, hu, -, hqu, -⟩ := exists_coordinate_of_pencil_anchors hd he hq hq' hb hb'
  have hval := eventually_pencil_value hqu (eventually_cofinite_ne (0 : K))
  have hQ' : ∀ᶠ P in cofinite, ∀ᶠ R in cofinite, PreservesPencilCyclesAt e A P Q R := hQ
  obtain ⟨P, hP, t, hp, -⟩ := (hQ'.and hval).exists
  let x := u - algebraMap K F t
  have hx : x ∈ LSpace D :=
    (LSpace D).sub_mem hu ((lSpace_mono hd.1) (algebraMap_mem_lSpace_zero t))
  have hp' := hp.sub (P.hasValue_algebraMap t)
  rw [sub_self] at hp'
  have hqx : Q.ord x < 0 := (Place.ord_sub_scalar_of_pole hqu t).trans_lt hqu
  obtain ⟨R, hR, m, hr, hm⟩ :=
    (hP.and (eventually_pencil_value hqx (eventually_cofinite_ne (0 : K)))).exists
  exact ⟨P, Q, R, D, x, m, hd, hx, hp', hqx, hr, hm, hR⟩

/-- Cyclic products in one complete pencil recover a field automorphism
and matched values of complete pencil coordinates in any characteristic. -/
theorem exists_matched_pencils_of_cycles
    (e : Place K F ≃ Place K G)
    (he : ∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal)
    (A : Divisor K F) (hA : ell A = 2)
    (ht : ∃ᶠ Q in cofinite, ∀ᶠ P in cofinite, ∀ᶠ R in cofinite,
      PreservesPencilCyclesAt e A P Q R) :
    ∃ (D : Divisor K F) (E : Divisor K G) (x : F) (y : G) (σ : K ≃+* K),
      0 ≤ D ∧ ell D = 2 ∧ x ∈ LSpace D ∧ Transcendental K x ∧
      0 ≤ E ∧ ell E = 2 ∧ y ∈ LSpace E ∧ Transcendental K y ∧
      CofiniteValueCorrespondence σ.toRingHom e x y := by
  obtain ⟨P, Q, R, D, x, m, hd, hx, hp, hq, hr, hm, ht'⟩ :=
    exists_cyclic_observations e A hA ht
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, Place.ord_zero] at hq
    exact lt_irrefl _ hq
  obtain ⟨y, hy, ho⟩ := DoublePencil.exists_matching_orders he hx0
  have hmin := minimal_of_pencil_pole hq hd.1 ((ell_eq_of_isPrincipal_sub hd.2).trans hA) hx
  obtain ⟨f, hv⟩ := exists_coordinate_equiv_of_minimal e he hq hmin ho
  have hf := (hv P 0 hp).unique (DoublePencil.hasValue_zero_of_orders hx0 hp (ho P))
  have hcyc := cyclic_relation_of_preservesPencilCyclesAt e he hp hq hr hm hmin ho
    f hf hv hd hx ht'
  obtain ⟨σ, c, hc, hs⟩ := exists_fieldEquiv_of_scaled_cyclic_ratio f hm
    ((f.injective.ne hm).trans_eq hf) hcyc
  exact exists_matched_pencils_of_scaled_coordinate e he hq hmin hy ho f hv σ c hc hs

end AlgebraicCurve.Divisor
