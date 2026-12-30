/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexMulInertiaDegAlong
public import Nyll.AlgebraicCurves.Places.Residue.FiniteResidueFieldFiniteDimensional
public import Nyll.AlgebraicCurves.Divisors.Maps.MapComposition

/-! # Intersection fibres and the support of a correspondence -/

@[expose] public section

namespace AlgebraicCurve.Divisor

theorem correspondence_congr {K F F₁ : Type*} [Field K] [Field F]
  [Field F₁] [Algebra K F] [Algebra K F₁] [HasPrincipalDivisors K F₁] {φ ψ φ' ψ' : F →ₐ[K] F₁}
  (hφeq : φ = φ') (hψeq : ψ = ψ') (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral) (hφ'
  : φ'.toRingHom.IsIntegral) (hψ' : ψ'.toRingHom.IsIntegral) (D : Divisor K F) :
  Divisor.correspondence φ ψ hφ hψ D = Divisor.correspondence φ' ψ' hφ' hψ' D := by
  cases hφeq
  cases hψeq
  rfl

theorem correspondence_single {K F F' : Type*} [Field K] [Field F]
  [Field F'] [Algebra K F] [Algebra K F'] [HasPrincipalDivisors K F'] (φ ψ : F →ₐ[K] F') (hφ :
  φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral) (v : Place K F) (n : ℤ) :
  Divisor.correspondence φ ψ hφ hψ (Finsupp.single v n) = ∑ w ∈ Place.fiberAlong φ hφ v,
  Finsupp.single (w.restrictAlong ψ hψ) (n * (w.ramificationIndexAlong φ : ℤ) * (w.inertiaDegAlong
  ψ hψ : ℤ)) := by
  simp only [correspondence_apply, pullbackAlong_single, map_sum, pushforwardAlong_single]

theorem correspondence_single_of_forall_restrictAlong_eq {K F F' :
  Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [HasPrincipalDivisors K F'] (φ
  ψ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral) (v : Place K F)
  (hcoll : ∀ w ∈ Place.fiberAlong φ hφ v, w.restrictAlong ψ hψ = v) (n : ℤ) :
  Divisor.correspondence φ ψ hφ hψ (Finsupp.single v n) = Finsupp.single v (n * ∑ w ∈
  Place.fiberAlong φ hφ v, (w.ramificationIndexAlong φ : ℤ) * (w.inertiaDegAlong ψ hψ : ℤ)) := by
  ext u
  classical
  rw [correspondence_single, sum_apply, Finsupp.single_apply]
  by_cases eq : v = u
  · rw [ite_eq_left eq.symm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp => by
      rw [hcoll p hp, Finsupp.single_apply, ite_eq_left eq.symm, mul_assoc]
  · rw [ite_eq_right (Ne.symm eq)]
    exact Finset.sum_eq_zero fun p hp => Finsupp.single_eq_of_ne' (by rw [hcoll p hp]; exact eq)

theorem correspondence_single_eq_finrankAlong_smul {K F F' : Type*}
  [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [HasPrincipalDivisors K F'] (φ ψ : F
  →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral) (hfin : FiniteAlong K φ)
  (hsep : SeparableAlong K φ) (v : Place K F) (hcoll : ∀ w ∈ Place.fiberAlong φ hφ v,
  w.restrictAlong ψ hψ = v) (hfψ : ∀ w ∈ Place.fiberAlong φ hφ v, w.inertiaDegAlong ψ hψ = 1) (hfφ
  : ∀ w ∈ Place.fiberAlong φ hφ v, w.inertiaDegAlong φ hφ = 1) (n : ℤ) : Divisor.correspondence φ ψ
  hφ hψ (Finsupp.single v n) = (finrankAlong K φ : ℤ) • Finsupp.single v n := by
  refine Eq.trans ?_
    (pushforwardAlong_pullbackAlong_of_finite_separable φ hφ hfin hsep (Finsupp.single v n))
  change _ = correspondence φ φ hφ hφ (Finsupp.single v n)
  rw [correspondence_single, correspondence_single]
  exact Finset.sum_congr rfl fun w hw => by
    rw [hcoll w hw, Place.mem_fiberAlong.mp hw, hfψ w hw, hfφ w hw]

open Classical in
theorem correspondence_single_one_apply_eq_sum_and_eq_finsum
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [HasPrincipalDivisors K F']
    (φ ψ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral) (x y : Place K
      F) :
    (Divisor.correspondence φ ψ hφ hψ (Finsupp.single x 1) y =
      ∑ W ∈ Place.fiberAlong φ hφ x,
        if W.restrictAlong ψ hψ = y then (W.ramificationIndexAlong φ : ℤ) * (W.inertiaDegAlong ψ hψ
          : ℤ) else 0) ∧
    (Divisor.correspondence φ ψ hφ hψ (Finsupp.single x 1) y =
      ∑ᶠ W : Place K F',
        if W.restrictAlong φ hφ = x ∧ W.restrictAlong ψ hψ = y then
          (W.ramificationIndexAlong φ : ℤ) * (W.inertiaDegAlong ψ hψ : ℤ) else 0) := by
  let T := Place.fiberAlong φ hφ x
  have formula : correspondence φ ψ hφ hψ (Finsupp.single x 1) y =
      ∑ p ∈ T, if p.restrictAlong ψ hψ = y then
        (p.ramificationIndexAlong φ : ℤ) * (p.inertiaDegAlong ψ hψ : ℤ) else 0 := by
    rw [correspondence_single, sum_apply]
    simp only [T, Finsupp.single_apply, one_mul, eq_comm (a := y)]
  refine ⟨formula, formula.trans ?_⟩
  let both (w : Place K F') := w.restrictAlong φ hφ = x ∧ w.restrictAlong ψ hψ = y
  have membership (w : Place K F') :
      w ∈ T.filter (fun z => z.restrictAlong ψ hψ = y) ↔ both w := by
    simp only [T, both, Finset.mem_filter, Place.mem_fiberAlong]
  rw [← Finset.sum_filter]
  symm
  refine (finsum_eq_sum_of_support_subset _ (s := T.filter (fun z =>
    z.restrictAlong ψ hψ = y)) ?_).trans ?_
  · intro p hp
    apply (membership p).mpr
    exact of_not_not fun h => hp (ite_eq_right h)
  · exact Finset.sum_congr rfl fun p hp => ite_eq_left ((membership p).mp hp)

private theorem support_iff {K F E : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] [HasPrincipalDivisors K E]
    (a b : F →ₐ[K] E) (ha : a.toRingHom.IsIntegral) (hb : b.toRingHom.IsIntegral)
    (fin : FiniteAlong K b) (x y : Place K F) :
    y ∈ (correspondence a b ha hb (Finsupp.single x 1)).support ↔
      ∃ p : Place K E, p.restrictAlong a ha = x ∧ p.restrictAlong b hb = y := by
  classical
  let T := (Place.fiberAlong a ha x).filter (fun p => p.restrictAlong b hb = y)
  have realises :
      T.Nonempty ↔ ∃ p : Place K E, p.restrictAlong a ha = x ∧ p.restrictAlong b hb = y := by
    simp only [T, Finset.Nonempty, Finset.mem_filter, Place.mem_fiberAlong]
  rw [← realises, Finsupp.mem_support_iff,
    (correspondence_single_one_apply_eq_sum_and_eq_finsum a b ha hb x y).1,
    ← Finset.sum_filter]
  constructor
  · intro nonzero
    by_contra empty
    exact nonzero (by
      have eq := Finset.not_nonempty_iff_eq_empty.mp empty
      unfold T at eq
      erw [eq, Finset.sum_empty])
  · intro h
    apply ne_of_gt
    refine Finset.sum_pos (fun p _ => ?_) h
    have positive : 0 < p.inertiaDegAlong b hb := by
      let : Algebra F E := algebraAlong b
      have : IsScalarTower K F E := isScalarTower_along b
      have : Module.Finite F E := fin
      exact Place.inertiaDeg_pos_of_finiteDimensional p
    exact mul_pos (Int.natCast_pos.mpr (Place.one_le_ramificationIndexAlong a ha p))
      (Int.natCast_pos.mpr positive)

theorem mem_support_correspondence_single_iff_exists_and_iff_mem_support_correspondence_single
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
      [HasPrincipalDivisors K F']
    (φ ψ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hfφ : FiniteAlong K φ) (hfψ : FiniteAlong K ψ) (P Q : Place K F) :
    (Q ∈ (Divisor.correspondence φ ψ hφ hψ (Finsupp.single P 1)).support ↔
        ∃ R : Place K F', R.restrictAlong φ hφ = P ∧ R.restrictAlong ψ hψ = Q) ∧
    (Q ∈ (Divisor.correspondence φ ψ hφ hψ (Finsupp.single P 1)).support ↔
        P ∈ (Divisor.correspondence ψ φ hψ hφ (Finsupp.single Q 1)).support) := by
  have direct := support_iff φ ψ hφ hψ hfψ P Q
  refine ⟨direct, direct.trans (Iff.trans ?_ (support_iff ψ φ hψ hφ hfφ Q P).symm)⟩
  exact exists_congr fun _ => and_comm

end AlgebraicCurve.Divisor
