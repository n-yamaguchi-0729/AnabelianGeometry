/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.FiniteTypeIntegralPlacesUnits
public import Mathlib.RingTheory.Localization.Away.Basic

/-! # Choosing one arithmetic place for finitely many localized parameter families -/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain

namespace AlgebraicNumberTheory.PrimeSelection

/-- One degree-one integral place respects the further principal opens in
every member of a finite family of localized parameter algebras. The maps
on the different localizations restrict to the same arithmetic coefficient map. -/
theorem exists_degreeOne_integral_place_on_localized_opens
    (K : Type) [Field K] [NumberField K] (T : Subalgebra ℤ K) (hT : T.FG)
    {J : Type} [Finite J] (r : J → T) (hr : ∀ i, r i ≠ 0)
    (d : ∀ i, Localization.Away (r i)) (hd : ∀ i, d i ≠ 0)
    (S : Finset T) (hS : ∀ t ∈ S, t ≠ 0) (bad : Finset ℕ) :
    ∃ q : ℕ, q.Prime ∧ q ∉ bad ∧
      ∃ v : HeightOneSpectrum (𝓞 K),
        v.asIdeal.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) ∧
        v.asIdeal.inertiaDeg ℤ = 1 ∧ Algebra.IsUnramifiedAt ℤ v.asIdeal ∧
        ∃ f : T →+* v.adicCompletionIntegers K,
          (∀ t : T, (f t : v.adicCompletion K) =
            algebraMap K (v.adicCompletion K) (t : K)) ∧
          (∀ t ∈ S, IsUnit (f t)) ∧
          ∀ i, ∃ f' : Localization.Away (r i) →+* v.adicCompletionIntegers K,
            f'.comp (algebraMap T (Localization.Away (r i))) = f ∧ IsUnit (f' (d i)) := by
  classical
  let : Fintype J := Fintype.ofFinite J
  choose n a ha using fun i ↦ IsLocalization.Away.surj (r i) (d i)
  have hne (i : J) : a i ≠ 0 := by
    intro h
    let R := Localization.Away (r i)
    have hu : IsUnit (algebraMap T R (r i)) := IsLocalization.Away.algebraMap_isUnit (r i)
    have hz := ha i
    rw [h, map_zero, (hu.pow (n i)).mul_left_eq_zero] at hz
    exact hd i hz
  let S' := S ∪ (Finset.univ.image r ∪ Finset.univ.image a)
  have hS' (t : T) (ht : t ∈ S') : t ≠ 0 := by
    rcases Finset.mem_union.mp ht with h | h
    · exact hS t h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        exact hr i
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        exact hne i
  obtain ⟨q, hq, hBad, v, hv, hDeg, hUnram, f, hf, hUnits⟩ :=
    exists_degreeOne_integral_place_inverting K T hT S' hS' bad
  refine ⟨q, hq, hBad, v, hv, hDeg, hUnram, f, hf,
    fun t ht ↦ hUnits t (Finset.mem_union_left _ ht), fun i ↦ ?_⟩
  have hri := hUnits (r i) (Finset.mem_union_right S
    (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i))))
  have hai := hUnits (a i) (Finset.mem_union_right S
    (Finset.mem_union_right _ (Finset.mem_image_of_mem a (Finset.mem_univ i))))
  let f' : Localization.Away (r i) →+* v.adicCompletionIntegers K :=
    IsLocalization.Away.lift (r i) hri
  have hf' (t : T) : f' (algebraMap T (Localization.Away (r i)) t) = f t :=
    IsLocalization.Away.lift_eq (r i) hri t
  refine ⟨f', RingHom.ext hf', ?_⟩
  have hMap := congrArg f' (ha i)
  rw [map_mul, map_pow, hf', hf'] at hMap
  exact isUnit_of_mul_isUnit_left (hMap.symm ▸ hai)

end AlgebraicNumberTheory.PrimeSelection
