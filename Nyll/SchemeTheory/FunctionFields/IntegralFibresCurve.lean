/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.Dimension.IdealNeZeroIsMaximalRadicalMapIsPrime
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import StacksFrontier.RingTheory.GeometricallyIntegral.SpreadOut

/-! # Prime divisors in fibres over a curve -/

public section

universe u v

open PrimeSpectrum

namespace Ideal

variable {R : Type u} {C : Type v} [CommRing R] [IsDomain R] [CommRing C] [IsDomain C]
    [Algebra R C] [FaithfulSMul R C]

/-- A nonempty irreducible fibre over a closed point on an affine integral curve
has generic point of height one. No flatness hypothesis is needed. -/
theorem height_one_radical_map_of_curve [IsNoetherianRing C] (hd : ringKrullDim R = 1)
    (I : Ideal R) (hi : I.IsMaximal) (hp : (I.map (algebraMap R C)).radical.IsPrime) :
    (I.map (algebraMap R C)).radical.height = 1 := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by rw [hd, Nat.cast_one])
  have hn : I ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hi
    (fun h ↦ zero_ne_one ((ringKrullDim_eq_zero_of_isField h).symm.trans hd))
  obtain ⟨a, ha, ha'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let f := algebraMap R C
  let P := (I.map f).radical
  have hpa : f a ∈ P := Ideal.le_radical (Ideal.mem_map_of_mem f ha)
  have hP : P.comap f = I := (hi.eq_of_le (hp.comap f).ne_top
    (Ideal.map_le_iff_le_comap.mp Ideal.le_radical)).symm
  refine le_antisymm ?_ ?_
  · let J := Ideal.span {f a}
    have hj : J ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hpa
    obtain ⟨Q, hQ, hle⟩ := Ideal.exists_minimalPrimes_le hj
    have hq : Q.IsPrime := hQ.1.1
    have hqa : a ∈ Q.comap f := hQ.1.2 (Ideal.subset_span rfl)
    have hq' : (Q.comap f).IsMaximal :=
      (hq.comap f).isMaximal_of_ne_bot (fun e ↦ ha' (Ideal.mem_bot.mp (e ▸ hqa)))
    have he : Q.comap f = I := hq'.eq_of_le hi.ne_top
      ((Ideal.comap_mono hle).trans hP.le)
    have he' : P = Q := le_antisymm
      (hq.radical_le_iff.mpr (Ideal.map_le_iff_le_comap.mpr he.ge)) hle
    change P.height ≤ 1
    rw [he']
    exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes J Q hQ
  · apply Order.one_le_iff_ne_zero.mpr
    intro hzero
    rw [Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot,
      Set.mem_singleton_iff] at hzero
    change P = ⊥ at hzero
    exact ha' ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R C)).mp
      (Ideal.mem_bot.mp (show f a ∈ (⊥ : Ideal C) from hzero ▸ hpa)))

/-- A dominant finite-type affine morphism has nonempty fibres meeting
the indicated basic open over some nonempty basic open of the base. -/
theorem exists_nonzero_forall_map_avoids [IsNoetherianRing R] [Algebra.FiniteType R C]
    {c : C} (hc : c ≠ 0) :
    ∃ r : R, r ≠ 0 ∧ ∀ I : Ideal R, I.IsPrime → r ∉ I →
      c ∉ (I.map (algebraMap R C)).radical := by
  let f := algebraMap R C
  have hf : f.FinitePresentation := RingHom.finitePresentation_algebraMap.mpr
    (Algebra.FinitePresentation.of_finiteType.mp inferInstance)
  have hbot : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈
      PrimeSpectrum.comap f '' (basicOpen c : Set (PrimeSpectrum C)) :=
    ⟨⟨⊥, Ideal.isPrime_bot⟩, hc, PrimeSpectrum.ext_iff.mpr
      (Ideal.comap_bot_of_injective f (FaithfulSMul.algebraMap_injective R C))⟩
  obtain ⟨r, hr, h⟩ := exists_ne_zero_basicOpen_subset_of_isConstructible
    (isConstructible_comap_image hf isConstructible_basicOpen) hbot
  refine ⟨r, hr, fun I hi hi' ↦ ?_⟩
  obtain ⟨Q, hQ, he⟩ := h ((mem_basicOpen r ⟨I, hi⟩).mpr hi')
  have hle : I.map f ≤ Q.asIdeal :=
    Ideal.map_le_iff_le_comap.mpr (PrimeSpectrum.ext_iff.mp he).ge
  exact fun hmem ↦ hQ (Q.isPrime.radical_le_iff.mpr hle hmem)

end Ideal
