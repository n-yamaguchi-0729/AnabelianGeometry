/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
public import Mathlib.RingTheory.Invariant.Galois
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.FieldTheory.KummerExtension
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.Differentials.Local.Uniformizer
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Rational.InstIsCurveOverRatFunc
public import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.FunctionFieldRiemannRochAlgClosedCurve
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseAlgClosed
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.StichtenothGenusExists
public import Nyll.AlgebraicCurves.Cohomology.WeilDualityAdelicFunctionFieldRiemannRoch
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusEqGenusFF
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.DegreeCanonicalDivisorEq
public import Nyll.AlgebraicCurves.Differentials.Logarithmic.LocalUnitDerivativeRegular
public import Nyll.AlgebraicCurves.Geometry.MapNeZeroTame
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.TwoMulGenusSubTwoEqDegreeCanonical
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.SeparatingTranscendental
public import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexEqFinrank
public import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexEqRamificationIdxFiberCenter
public import Nyll.AlgebraicCurves.Differentials.Maps.OrdDifferentialMapEq
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.TwoMulGenusFFSubTwoEqSeparable
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusFFEqAlgEquiv
public import Nyll.AlgebraicCurves.Places.Ramification.CardFiberOverMulRamificationIndexMulInertiaDeg
public import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexEqDivGcdNatAbsOrd

/-! # Kummer ramification counted on the base

Every place in a given fibre has the same index. The fibre therefore has
gcd(n, ord c) points and contributes n minus that number to Riemann–Hurwitz.
-/

public section

open AlgebraicCurve Polynomial

namespace AlgebraicCurves.Cohomology.RiemannRoch.Proofs.TwoMulGenusFFSubOneGeSplittingX.KummerRHPort

theorem ramificationIndex_dvd_finrank_of_isGalois
    {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [FiniteDimensional F F'] [IsGalois F F'] (w : Place K F') :
    w.ramificationIndex F ∣ Module.finrank F F' := by
  rw [← Place.card_fiberOver_mul_ramificationIndex_mul_inertiaDeg (w.restrict F) w rfl]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

end AlgebraicCurves.Cohomology.RiemannRoch.Proofs.TwoMulGenusFFSubOneGeSplittingX.KummerRHPort

namespace AlgebraicCurve

theorem kummer_genus_on_support
    {L F : Type*} [Field L] [IsAlgClosed L] [Field F] [Algebra L F]
    (hF : ∃ x : F, Transcendental L x ∧
      FiniteDimensional (IntermediateField.adjoin L ({x} : Set F)) F)
    (n : ℕ) (hn : (n : L) ≠ 0) (c : F) (hc : c ≠ 0)
    (F' : Type*) [Field F'] [Algebra F F'] [Algebra L F'] [IsScalarTower L F F']
    [IsSplittingField F F' (X ^ n - C c)] (hdeg : Module.finrank F F' = n)
    (S : Finset (Place L F)) (outside : ∀ v ∉ S, (n : ℤ) ∣ v.ord c) :
    (n : ℤ) * (2 * ((genusFF L F : ℤ) - 1)) +
      ∑ v ∈ S, ((n : ℤ) - (Nat.gcd n (v.ord c).natAbs : ℤ)) =
        2 * ((genusFF L F' : ℤ) - 1) := by
  classical
  have pos : 0 < n := Nat.pos_of_ne_zero (fun h => hn (by rw [h, Nat.cast_zero]))
  have : FiniteDimensional F F' := IsSplittingField.finiteDimensional F' (X ^ n - C c)
  have : Algebra.IsIntegral F F' := Algebra.IsIntegral.of_finite _ _
  have nn : (n : F) ≠ 0 := by
    rw [← map_natCast (algebraMap L F)]
    exact (map_ne_zero_iff _ (algebraMap L F).injective).mpr hn
  have : IsGalois F F' := IsGalois.of_separable_splitting_field (separable_X_pow_sub_C c nn hc)
  obtain ⟨x, tr, finite⟩ := hF
  obtain ⟨curve, _⟩ := curveDataOfPresentation tr finite
  obtain ⟨curve', _⟩ := curveDataOfPresentation
    ((transcendental_algebraMap_iff (algebraMap F F').injective).mpr tr)
    (finiteDimensional_adjoin_algebraMap x finite)
  let g (v : Place L F) := Nat.gcd n (v.ord c).natAbs
  let d (w : Place L F') := (w.ramificationIndex F : ℤ) - 1
  have index (w : Place L F') : w.ramificationIndex F = n / g (w.restrict F) :=
    Place.ramificationIndex_eq_div_gcd_natAbs_ord_of_isSplittingField_X_pow_sub_C
      n hn c hc hdeg w
  have tame (w : Place L F') : (w.ramificationIndex F : L) ≠ 0 := by
    intro zero
    rw [index] at zero
    have product : g (w.restrict F) * (n / g (w.restrict F)) = n :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    apply hn
    conv_lhs => rw [← product]
    rw [Nat.cast_mul, zero, mul_zero]
  have count (v : Place L F) : ∑ w ∈ v.fiber F', d w = (n : ℤ) - g v := by
    have total := Place.sum_ramificationIndex_eq_finrank (F' := F') v
      (v.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed v))
      (fun w _ => w.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed w))
    rw [hdeg] at total
    have uniform : (v.fiber F').card * (n / g v) = n := by
      have sum : (∑ _w ∈ v.fiber F', ((n / g v : ℕ) : ℤ)) = n := by
        refine Eq.trans (Finset.sum_congr rfl fun w hw => ?_) total
        rw [index, Place.mem_fiber.mp hw]
      rw [Finset.sum_const, nsmul_eq_mul] at sum
      exact_mod_cast sum
    have gp : 0 < g v := Nat.gcd_pos_of_pos_left _ pos
    have card : (v.fiber F').card = g v := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.div_pos
        (Nat.le_of_dvd pos (show g v ∣ n from Nat.gcd_dvd_left _ _)) gp)
      exact uniform.trans (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    unfold d
    rw [Finset.sum_sub_distrib, total, Finset.sum_const, card, nsmul_eq_mul, mul_one]
  have split : (∑ᶠ w, d w) = ∑ v ∈ S, ((n : ℤ) - g v) := by
    rw [finsum_eq_sum_of_support_subset _ (s := S.biUnion fun v => v.fiber F') ?_]
    · rw [Finset.sum_biUnion]
      · exact Finset.sum_congr rfl fun v _ => count v
      intro u _ v _ ne
      exact Finset.disjoint_left.mpr fun w a b =>
        ne ((Place.mem_fiber.mp a).symm.trans (Place.mem_fiber.mp b))
    · intro w hw
      refine Finset.mem_biUnion.mpr ⟨w.restrict F, ?_, Place.restrict_mem_fiber w⟩
      by_contra absent
      have eq : g (w.restrict F) = n :=
        Nat.gcd_eq_left (Int.natCast_dvd.mp (outside _ absent))
      apply hw
      unfold d
      rw [index, eq, Nat.div_self pos, Nat.cast_one, sub_self]
  have rh := two_mul_genusFF_sub_two_eq_of_isSeparable_of_tame ⟨x, tr, finite⟩ tame
  rw [hdeg] at rh
  change _ = _ + ∑ᶠ w, d w at rh
  rw [split] at rh
  change _ + (∑ v ∈ S, ((n : ℤ) - g v)) = _
  simp only [mul_sub, mul_one] at rh ⊢
  exact rh.symm

theorem two_mul_genusFF_sub_one_ge_of_isSplittingField_X_pow_sub_C
    {L : Type*} [Field L] [IsAlgClosed L]
    {F : Type*} [Field F] [Algebra L F]
    (hF : ∃ x : F, Transcendental L x ∧
      FiniteDimensional (IntermediateField.adjoin L ({x} : Set F)) F)
    (n : ℕ) (hn : (n : L) ≠ 0) (c : F)
    (F' : Type*) [Field F'] [Algebra F F'] [Algebra L F'] [IsScalarTower L F F']
    [IsSplittingField F F' (X ^ n - C c)] (hdeg : Module.finrank F F' = n)
    (S : Finset (Place L F)) :
    (n : ℤ) * (2 * ((genusFF L F : ℤ) - 1)) + ∑ P ∈ S, ((n : ℤ) - (Nat.gcd n (P.ord c).natAbs :
      ℤ)) ≤
      2 * ((genusFF L F' : ℤ) - 1) := by
  classical
  by_cases zero : c = 0
  · subst c
    have nz : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
    have generate := Polynomial.IsSplittingField.adjoin_rootSet F' (X ^ n - C (0 : F))
    rw [map_zero, sub_zero, Polynomial.rootSet_X_pow nz] at generate
    have onto : Function.Surjective (algebraMap F F') := by
      intro y
      apply Algebra.mem_bot.mp
      exact (Algebra.adjoin_le (Set.singleton_subset_iff.mpr
        (show (0 : F') ∈ (⊥ : Subalgebra F F') from zero_mem _)))
        (show y ∈ Algebra.adjoin F ({0} : Set F') by rw [generate]; exact Algebra.mem_top)
    have one : n = 1 := hdeg.symm.trans (Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
      ⟨(algebraMap F F').injective, onto⟩)
    let e := AlgEquiv.ofBijective (IsScalarTower.toAlgHom L F F')
      ⟨(algebraMap F F').injective, onto⟩
    rw [genusFF_eq_of_algEquiv e]
    simp only [Place.ord_zero, Int.natAbs_zero, Nat.gcd_zero_right, sub_self,
      Finset.sum_const_zero, add_zero, one, Nat.cast_one, one_mul, le_refl]
  obtain ⟨x, tr, finite⟩ := hF
  have := (curveDataOfPresentation tr finite).1
  let T := (HasPrincipalDivisors.finite_setOf_ord_ne_zero (K := L) c).toFinset
  have eq := kummer_genus_on_support ⟨x, tr, finite⟩ n hn c zero F' hdeg (S ∪ T) (by
    intro v hv
    have absent : v ∉ T := fun h => hv (Finset.mem_union_right _ h)
    have val : v.ord c = 0 := not_ne_iff.mp fun h => absent ((Set.Finite.mem_toFinset _).mpr h)
    rw [val]
    exact dvd_zero _)
  refine le_trans (add_le_add le_rfl ?_) eq.le
  refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun v _ _ => ?_
  exact sub_nonneg.mpr (by exact_mod_cast Nat.gcd_le_left _ (Nat.pos_of_ne_zero
    (show n ≠ 0 from fun h => hn (by rw [h, Nat.cast_zero]))))

end AlgebraicCurve
