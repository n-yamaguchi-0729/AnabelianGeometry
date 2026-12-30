/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Unramified.Field
public import StacksFrontier.RingTheory.Flat.ReducedFibres
public import StacksFrontier.RingTheory.Smooth.Reduced
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! # Reduced closed subschemes under an étale change of charts -/

public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

universe u

/-- Étale extension of a Noetherian ring carries the radical of the
boundary ideal to the radical of the extended ideal. -/
theorem map_radical_of_etale_noetherian
    {N W : Type u} [CommRing N] [IsNoetherianRing N] [CommRing W]
    [Algebra N W] [Algebra.Etale N W] (J : Ideal N) :
    J.radical.map (algebraMap N W) = (J.map (algebraMap N W)).radical := by
  let K := J.radical.map (algebraMap N W)
  let S := N ⧸ J.radical
  let T := W ⧸ K
  let : IsReduced S := (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical J)
  let : Algebra.Etale S T :=
    Algebra.Etale.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor W J.radical).symm
  let : IsReduced T := Algebra.isReduced_of_smooth S T
  have hK : K.IsRadical := (Ideal.isRadical_iff_quotient_reduced K).mpr inferInstance
  exact le_antisymm (Ideal.map_radical_le _)
    (hK.radical_le_iff.mpr (Ideal.map_mono Ideal.le_radical))

/-- A flat algebra covering every point of a closed subscheme has
faithfully flat base change to that closed subscheme. -/
theorem faithfullyFlat_quotient_of_prime_cover
    {N W : Type u} [CommRing N] [CommRing W] [Algebra N W] [Module.Flat N W]
    (J : Ideal N)
    (cover : ∀ p : PrimeSpectrum N, J ≤ p.asIdeal →
      ∃ P : PrimeSpectrum W, PrimeSpectrum.comap (algebraMap N W) P = p) :
    let K := J.map (algebraMap N W)
    Module.FaithfullyFlat (N ⧸ J) (W ⧸ K) := by
  intro K
  let q := Ideal.Quotient.mk J
  let q' := Ideal.Quotient.mk K
  let f := algebraMap N W
  let g := algebraMap (N ⧸ J) (W ⧸ K)
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor W J
  let : Module.Flat (N ⧸ J) (W ⧸ K) := Module.Flat.of_linearEquiv e.toLinearEquiv
  apply Module.FaithfullyFlat.of_comap_surjective
  intro p
  let p₀ := PrimeSpectrum.comap q p
  have hp₀ : J ≤ p₀.asIdeal := by
    change J ≤ p.asIdeal.comap q
    intro n hn
    change q n ∈ p.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hn]
    exact p.asIdeal.zero_mem
  obtain ⟨P, hP⟩ := cover p₀ hp₀
  have hPc : P.asIdeal.comap f = p.asIdeal.comap q := congrArg PrimeSpectrum.asIdeal hP
  have hK : K ≤ P.asIdeal := Ideal.map_le_iff_le_comap.mpr (hPc.symm ▸ hp₀)
  let Q := P.asIdeal.map q'
  have hQ : Q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by simpa only [Ideal.mk_ker] using hK)
  refine ⟨⟨Q, hQ⟩, PrimeSpectrum.ext_iff.mpr ?_⟩
  change Q.comap g = p.asIdeal
  apply Ideal.comap_injective_of_surjective q Ideal.Quotient.mk_surjective
  have hcomp : g.comp q = q'.comp f := by ext n; rfl
  rw [Ideal.comap_comap, hcomp, ← Ideal.comap_comap]
  change ((P.asIdeal.map q').comap q').comap f = p.asIdeal.comap q
  rw [Ideal.comap_map_of_surjective q' Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker,
    sup_eq_left.mpr hK]
  exact hPc

end EtaleFundamentalGroups.Kummer
