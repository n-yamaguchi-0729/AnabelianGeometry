/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaGenericTuple
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelExceptionalCoordinate

/-! # The loss of one free coordinate under a nontrivial theta translation -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

open Filter Constructible

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]
  {n : ℕ} {D : Divisor K F}

/-- A nonprincipal degree-zero translate of a general effective divisor
of degree g minus one lies outside theta. -/
theorem eventually_not_onTheta_translated_tuple (p : Place K F)
    (hn : n + 1 = genusFF K F) (hd : D.degree = 0) (hne : ¬ IsPrincipal D) :
    ∀ᶠ t in tupleCofinite n, ¬ OnTheta (tupleDivisor t + D) := by
  obtain ⟨W, hw⟩ := exists_isCanonicalClass p
  have hz : ¬ 0 < ell D := fun h => hne (mem_principal.mp (principal_of_section hd h))
  have h := hw.riemannRoch p D
  rw [hd] at h
  have hW : ell (W - D) = n := by omega
  filter_upwards [eventually_ell_sub_tuple p (W - D) n hW.ge] with t ht
  intro hc
  have hr := hw.riemannRoch p (tupleDivisor t + D)
  rw [add_comm (tupleDivisor t), ← sub_sub, ht, hW, Nat.sub_self, map_add, hd,
    show degree (tupleDivisor t) = n from degree_sum_geometric_points t] at hr
  have hp := hc.2
  rw [add_comm] at hp
  omega

/-- A competing theta class determines one of the listed points up to
finitely many choices, conditional on the other points and the translate. -/
theorem finite_translated_tuple_completion (p : Place K F)
    (hn : n + 2 = genusFF K F) (hd : D.degree = 0) (hne : ¬ IsPrincipal D)
    (i : Fin (n + 1)) (s : Fin n → Place K F) :
    {t | ExceptionalCoordinate (fun z => OnTheta (tupleDivisor z + D)) t i ∧
      t ∘ i.succAbove = s}.Finite :=
  finite_succAbove_exceptionalCoordinate
    (eventually_not_onTheta_translated_tuple p hn hd hne) i s

/-- Every tuple permitting the nontrivial translation admits such a
choice of omitted coordinate. -/
theorem exists_translated_tuple_omission (p : Place K F) (hn : n + 1 = genusFF K F)
    (hd : D.degree = 0) (hne : ¬ IsPrincipal D) {t : Fin n → Place K F}
    (ht : OnTheta (tupleDivisor t + D)) :
    ∃ i, ExceptionalCoordinate (fun z => OnTheta (tupleDivisor z + D)) t i :=
  exists_exceptionalCoordinate (eventually_not_onTheta_translated_tuple p hn hd hne) ht

end AlgebraicCurve.Divisor.ThetaCycle
