/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivSum
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.SupportedInIEqMul
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.SupportedInOfPoint

/-! # Finite sums of divisors supported on the smooth locus -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

private theorem productOnOpen {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsSeparated f]
    {T : Scheme.{u}} {g : T ⟶ S} (U : 𝒞.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ f)]
    {ι : Type*} (P : ι → RelEffCartierDiv f 1 g) (hP : ∀ i, (P i).SupportedIn U)
    (s : Finset ι) :
    ∃ D : RelEffCartierDiv f s.card g, D.I = ∏ i ∈ s, (P i).I ∧ D.SupportedIn U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, Finset.prod_empty, Scheme.IdealSheafData.one_eq_top]
    refine ⟨empty f g, empty_I f g, ?_⟩
    unfold SupportedIn
    rw [empty_I, Scheme.IdealSheafData.support_top]
    exact Set.empty_subset _
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi]
    obtain ⟨D, eq, inside⟩ := ih
    obtain ⟨E, prod, loc⟩ := exists_supportedIn_I_eq_mul_of_supportedIn U D (P i) inside (hP i)
    exact ⟨E, prod.trans (by rw [eq, mul_comm]), loc⟩

theorem exists_I_eq_prodKerGraph_and_supportedIn
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsSeparated f] (U : 𝒞.Opens) [SmoothOfRelativeDimension 1 (U.ι
      ≫ f)]
    {e : ℕ} {T : Scheme.{u}} {g : T ⟶ S} (a : Fin e → (T ⟶ 𝒞)) (ha : ∀ i, a i ≫ f = g)
    (haU : ∀ i, Set.range (a i).base ⊆ (U : Set 𝒞)) :
    ∃ D : RelEffCartierDiv f e g, D.I = prodKerGraph f a ha ∧ D.SupportedIn U := by
  let P (i : Fin e) := ofPoint f (a i) (ha i)
  have loc (i : Fin e) : (P i).SupportedIn U :=
    supportedIn_ofPoint (a i) (ha i) U (fun t => haU i ⟨t, rfl⟩)
  have h := productOnOpen U P loc Finset.univ
  rw [show (Finset.univ : Finset (Fin e)).card = e from Finset.card_fin e] at h
  simpa only [P, ofPoint_I, prodKerGraph_eq_prod] using h

end AlgebraicGeometry.RelEffCartierDiv
