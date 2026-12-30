/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealDivisorRangeInvModuleEqLSpaceOn
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.EqMulEqAddOrdPresentations
public import Nyll.AlgebraicCurves.Geometry.Schemes.LocalGeometry.HomOrdEqKerPowIdealEqSpan
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow

/-! # Opposite classes of the two modules of a marked point power -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory AlgebraicCurve

namespace AlgebraicGeometry.Scheme.Modules

private theorem nonzeroFrame {X : Scheme.{u}} [IsIntegral X] {M : X.Modules}
    (h : IsInvertible M) : ∃ (U : X.Opens) (m : Γ(M, U)), m ≠ 0 := by
  obtain ⟨U, m, mem, frame⟩ := h.exists_frameSection (genericPoint X)
  have : Nonempty U := ⟨⟨_, mem⟩⟩
  exact ⟨U, m, frameSection_ne_zero frame⟩

theorem isPrincipal_sub_single_of_presentation_ker_pow
    {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsProper x] [SmoothOfRelativeDimension 1 x]
    (P : Spec (CommRingCat.of K) ⟶ X) (hP : P ≫ x = 𝟙 _) (n : ℕ)
    (v : let _ := (AlgebraicCurve.baseToFunctionField x).toAlgebra
      AlgebraicCurve.Place K X.functionField)
    (hv : let _ := (AlgebraicCurve.baseToFunctionField x).toAlgebra
      (algebraMap (X.presheaf.stalk (P.base (IsLocalRing.closedPoint K))) X.functionField).range =
        v.toValuationSubring.toSubring)
    (D D' : let _ := (AlgebraicCurve.baseToFunctionField x).toAlgebra
      AlgebraicCurve.Divisor K X.functionField)
    (φ : ∀ U : X.Opens, Γ((P.ker ^ n).invModule, U) →+ (X.functionField : Type u))
    (hnat : ∀ (U V : X.Opens) (h : V ≤ U), Nonempty V →
      ∀ m : Γ((P.ker ^ n).invModule, U), φ V (((P.ker ^ n).invModule).presheaf.map (homOfLE h).op
        m) = φ U m)
    (hsmul : ∀ (U : X.Opens) [Nonempty U] (a : Γ(X, U)) (m : Γ((P.ker ^ n).invModule, U)),
      φ U (a • m) = algebraMap Γ(X, U) X.functionField a * φ U m)
    (hinj : ∀ U : X.Opens, Nonempty U → Function.Injective (φ U))
    (hrange : let _ := (AlgebraicCurve.baseToFunctionField x).toAlgebra
      ∀ U : X.Opens, IsAffineOpen U → Nonempty U →
        Set.range (φ U) = (AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf x U) D : Set
          X.functionField))
    (φ' : ∀ U : X.Opens, Γ((P.ker ^ n).module, U) →+ (X.functionField : Type u))
    (hnat' : ∀ (U V : X.Opens) (h : V ≤ U), Nonempty V →
      ∀ m : Γ((P.ker ^ n).module, U), φ' V (((P.ker ^ n).module).presheaf.map (homOfLE h).op m) =
        φ' U m)
    (hsmul' : ∀ (U : X.Opens) [Nonempty U] (a : Γ(X, U)) (m : Γ((P.ker ^ n).module, U)),
      φ' U (a • m) = algebraMap Γ(X, U) X.functionField a * φ' U m)
    (hinj' : ∀ U : X.Opens, Nonempty U → Function.Injective (φ' U))
    (hrange' : let _ := (AlgebraicCurve.baseToFunctionField x).toAlgebra
      ∀ U : X.Opens, IsAffineOpen U → Nonempty U →
        Set.range (φ' U) = (AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf x U) D' : Set
          X.functionField)) :
    let _ := (AlgebraicCurve.baseToFunctionField x).toAlgebra
    AlgebraicCurve.Divisor.IsPrincipal (D - n • Finsupp.single v 1) ∧
      AlgebraicCurve.Divisor.IsPrincipal (D' + n • Finsupp.single v 1) :=
  by
    intro alg
    have line := (Scheme.Hom.isInvertible_ker_of_comp_eq_id P hP).pow n
    obtain ⟨A, F, ⟨resF, linF, injF, rangeF, _⟩, nz, pos⟩ :=
      line.exists_divisor_range_invModule_eq_lSpaceOn x
    obtain ⟨B, G, ⟨resG, linG, injG, rangeG, _⟩, b, nb, _, neg⟩ :=
      line.exists_divisor_range_module_eq_lSpaceOn x
    obtain ⟨_, _, _, _, changeA⟩ := exists_eq_mul_and_eq_add_ord_of_presentations
      x _ D A φ F hnat resF hsmul linF hinj injF hrange rangeF
        (nonzeroFrame line.isInvertible_invModule)
    obtain ⟨_, _, _, _, changeB⟩ := exists_eq_mul_and_eq_add_ord_of_presentations
      x _ D' B φ' G hnat' resG hsmul' linG hinj' injG hrange' rangeG
        (nonzeroFrame line.isInvertible_module)
    let T : Divisor K X.functionField := n • Finsupp.single v 1
    let a := F ⊤ ((P.ker ^ n).invModuleSection.app ⊤ (toUnitSection ⊤ 1))
    have evaluate (w : Place K X.functionField) :
        (T - A) w = w.ord a ∧ (-T - B) w = w.ord b := by
      obtain ⟨y, closed, hw⟩ := exists_closedPoint_range_stalk_eq x w
      obtain ⟨_, r, mem, g, _, span⟩ := line y
      let U := X.affineBasicOpen r
      have : Nonempty U.val := ⟨⟨_, mem⟩⟩
      let l := w.ord (algebraMap Γ(X, U) X.functionField g)
      have ep : A w + w.ord a = l := pos U U.property g y mem closed span w hw
      have en : B w + w.ord b + l = 0 := neg U U.property g y mem closed span w hw
      have single : T w = l := by
        have e := Scheme.Hom.ord_eq_of_ker_pow_ideal_eq_span x P hP n U U.property g span y mem
          closed w hw
        change n • Finsupp.single v (1 : ℤ) w = l
        by_cases eq : v = w
        · subst w
          rw [Finsupp.single_eq_same, nsmul_eq_mul, mul_one]
          exact (e.1 (eq_of_range_stalk_eq x _ _ (hv.trans hw.symm))).symm
        rw [Finsupp.single_eq_of_ne (Ne.symm eq), smul_zero]
        apply Eq.symm
        apply e.2
        intro h
        apply eq
        apply Place.ext
        apply ValuationSubring.toSubring_injective
        rw [← hv, ← hw, h]
      rw [sub_apply, sub_apply, neg_apply, single]
      omega
    have ha : T - A ∈ Divisor.principal (K := K) (F := X.functionField) :=
      ⟨a, nz, fun w => (evaluate w).1⟩
    have hb : -T - B ∈ Divisor.principal (K := K) (F := X.functionField) :=
      ⟨b, nb, fun w => (evaluate w).2⟩
    change D - T ∈ Divisor.principal (K := K) (F := X.functionField) ∧
      D' + T ∈ Divisor.principal (K := K) (F := X.functionField)
    rw [show D - T = (D - A) - (T - A) by abel, show D' + T = (D' - B) - (-T - B) by abel]
    exact ⟨sub_mem (Divisor.mem_principal.mpr changeA) ha,
      sub_mem (Divisor.mem_principal.mpr changeB) hb⟩

end AlgebraicGeometry.Scheme.Modules
