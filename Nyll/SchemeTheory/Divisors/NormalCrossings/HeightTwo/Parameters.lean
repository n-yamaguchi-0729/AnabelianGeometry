/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Nyll.SchemeTheory.LocalGeometry.HeightTwo.RegularParameters
public import Nyll.SchemeTheory.LocalGeometry.RegularLocal.SystemDomain
public import Nyll.SchemeTheory.Divisors.NormalCrossings.Basic

/-!
# Strict-normal-crossings parameters at height two

A branch of a strict normal crossings divisor stays a regular parameter after
localization at every height-two point on that branch.  The key input is the
scheme-level regularity of the branch quotient.  Quotienting after localizing
is identified with localizing the branch quotient. Stacks then extends
the branch equation to a minimal system of parameters.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups

open IsLocalRing
open RingTheory.Sequence

universe u

private def quotientPrimeOfLe
    {R : Type u} [CommRing R] {I P : Ideal R} [P.IsPrime] (hIP : I ≤ P) :
    PrimeSpectrum (R ⧸ I) :=
  ⟨P.map (Ideal.Quotient.mk I),
    Ideal.isPrime_map_quotientMk_of_isPrime hIP⟩

private theorem primeCompl_map_quotient_eq
    {R : Type u} [CommRing R] {I P : Ideal R} [P.IsPrime] (hIP : I ≤ P) :
    P.primeCompl.map (Ideal.Quotient.mk I) =
      (quotientPrimeOfLe hIP).asIdeal.primeCompl := by
  apply Submonoid.ext
  intro y
  constructor
  · rintro ⟨x, hx, rfl⟩ hy
    rcases (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk I)
        Ideal.Quotient.mk_surjective).mp hy with ⟨z, hzP, hzx⟩
    have hxz : x - z ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      rw [map_sub, hzx, sub_self]
    exact hx (by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
        P.add_mem (hIP hxz) hzP)
  · intro hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hxP : x ∉ P := by
      intro hx
      exact hy (Ideal.mem_map_of_mem (Ideal.Quotient.mk I) hx)
    exact ⟨x, hxP, rfl⟩

private noncomputable def quotientLocalizationEquiv
    {R : Type u} [CommRing R] {I P : Ideal R} [P.IsPrime] (hIP : I ≤ P) :
    let Q := quotientPrimeOfLe hIP
    let Rₚ := Localization.AtPrime P
    let J := I.map (algebraMap R Rₚ)
    let : Algebra (R ⧸ I) (Rₚ ⧸ J) :=
      Ideal.Quotient.algebraQuotientOfLEComap (R := R) (A := Rₚ)
        (p := I) (P := J)
        (by
          intro x hx
          exact Ideal.mem_comap.mpr
            (Ideal.mem_map_of_mem (algebraMap R Rₚ) hx))
    Localization.AtPrime Q.asIdeal ≃ₐ[R ⧸ I] (Rₚ ⧸ J) := by
  intro Q Rₚ J quotientAlgebra
  have hloc :
      IsLocalization (P.primeCompl.map (Ideal.Quotient.mk I)) (Rₚ ⧸ J) := by
    refine IsLocalization.of_surjective
      (M := P.primeCompl) (S := Rₚ)
      (f := Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
      (g := Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective ?_ ?_
    · ext x
      rfl
    · simp only [Ideal.mk_ker, Std.le_refl, J]
  haveI : IsLocalization Q.asIdeal.primeCompl (Rₚ ⧸ J) := by
    simpa [Q, primeCompl_map_quotient_eq hIP] using hloc
  exact IsLocalization.algEquiv Q.asIdeal.primeCompl
    (Localization.AtPrime Q.asIdeal) (Rₚ ⧸ J)

/-- A parameter with regular branch quotient extends to a regular pair
at every height-two prime containing it. -/
theorem exists_regular_pair_of_regular_branch_at_height_two
    {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A]
    [IsRegularRing A] {d : ℕ} (t : Fin d → A)
    (hreg : IsRegular A (List.ofFn t))
    (hgen : Ideal.ofList (List.ofFn t) = maximalIdeal A)
    (i : Fin d) (hBranch : IsRegularRing (A ⧸ Ideal.span {t i}))
    (P : Ideal A) [P.IsPrime] (hP : P.height = 2) (htiP : t i ∈ P) :
    ∃ y : Localization.AtPrime P,
      IsRegular (Localization.AtPrime P)
        [algebraMap A (Localization.AtPrime P) (t i), y] ∧
      Ideal.ofList [algebraMap A (Localization.AtPrime P) (t i), y] =
        maximalIdeal (Localization.AtPrime P) := by
  let R := Localization.AtPrime P
  let x : R := algebraMap A R (t i)
  let I : Ideal R := Ideal.span {x}
  let B := A ⧸ Ideal.span {t i}
  let Q := quotientPrimeOfLe (P.span_singleton_le_iff_mem.mpr htiP)
  let S := R ⧸ I
  let : IsRegularRing B := hBranch
  have hxPrime : Prime (t i) :=
    Kummer.prime_of_mem_regularSystem hreg hgen
      (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hxMem : x ∈ maximalIdeal R :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R P (t i)).mpr htiP
  have hxNe : x ≠ 0 := by
    intro hx
    exact hxPrime.ne_zero
      ((IsLocalization.injective R P.primeCompl_le_nonZeroDivisors)
        (by simpa only [map_zero] using hx))
  have hI : (Ideal.span {t i}).map (algebraMap A R) = I := by
    simp only [I, x, Ideal.map_span, Set.image_singleton]
  let e₀ := quotientLocalizationEquiv
    (R := A) (I := Ideal.span {t i}) (P := P)
    (P.span_singleton_le_iff_mem.mpr htiP)
  let e : Localization.AtPrime Q.asIdeal ≃+* S :=
    e₀.toRingEquiv.trans
      (Ideal.quotientEquivAlgOfEq R hI).toRingEquiv
  have hregularS : IsRegularLocalRing S :=
    IsRegularLocalRing.of_ringEquiv e
  let : IsRegularLocalRing S := hregularS
  have hdimR : ringKrullDim R = ((2 : ℕ∞) : WithBot ℕ∞) := by
    calc
      ringKrullDim R = (P.height : WithBot ℕ∞) :=
        IsLocalization.AtPrime.ringKrullDim_eq_height P R
      _ = ((2 : ℕ∞) : WithBot ℕ∞) :=
        congrArg (fun n : ℕ∞ ↦ (n : WithBot ℕ∞)) hP
  have hxRegular : IsSMulRegular R x := by
    apply IsSMulRegular.of_right_eq_zero_of_smul
    intro a ha
    have hxa : x * a = 0 := by
      simpa only [smul_eq_mul] using ha
    exact (mul_eq_zero.mp hxa).resolve_left hxNe
  have hdimSsucc : ringKrullDim S + 1 = ringKrullDim R := by
    simpa only [S, I] using
      ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hxRegular hxMem
  exact exists_regular_pair_of_regular_hypersurface
    (x := x) hregularS hdimSsucc hdimR

/-- At a height-two point of a strict normal crossings chart, a selected
branch equation extends to a regular pair generating the localized maximal
ideal. -/
theorem exists_regular_pair_localizationAtPrime_of_splitStrictNormalCrossings
    {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A]
    [IsRegularRing A] {d r : ℕ} {f : A} {t : Fin d → A}
    (hNC : IsSplitStrictNormalCrossingsAt f t r)
    (i : Fin d) (hi : i.val < r)
    (P : Ideal A) [P.IsPrime] (hP : P.height = 2) (htiP : t i ∈ P) :
    ∃ y : Localization.AtPrime P,
      IsRegular (Localization.AtPrime P)
        [algebraMap A (Localization.AtPrime P) (t i), y] ∧
      Ideal.ofList [algebraMap A (Localization.AtPrime P) (t i), y] =
        maximalIdeal (Localization.AtPrime P) := by
  exact exists_regular_pair_of_regular_branch_at_height_two
    t hNC.2.2.1.1 hNC.2.2.1.2 i (hNC.2.2.2.2.2 i hi) P hP htiP

end EtaleFundamentalGroups

end
