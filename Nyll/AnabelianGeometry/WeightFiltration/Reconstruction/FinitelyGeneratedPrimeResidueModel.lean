/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NumberFieldPrimeResidueModel
public import Mathlib.RingTheory.Jacobson.Ring

/-! # Prime residue fields of finitely generated integral models

Pass through a closed point of the rational generic fibre and then choose a
degree-one prime of its number field, avoiding the prescribed characteristics.
-/

public section

namespace AnabelianGeometry.WeightFiltration

/-- A characteristic-zero integral ring of finite type over the integers has
a prime-field quotient outside any prescribed finite set of characteristics. -/
theorem exists_primeResidue_of_finiteType_int
    (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
    (bad : Finset ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ∉ bad ∧ ∃ f : A →+* ZMod p, Function.Surjective f := by
  let K := FractionRing A
  let : Algebra ℤ K := Ring.toIntAlgebra K
  let : IsScalarTower ℤ ℚ K := IsScalarTower.of_algebraMap_eq fun n => by
    change (n : K) = algebraMap ℚ K (n : ℚ)
    rw [map_intCast]
  let i : A →ₐ[ℤ] K := (algebraMap A K).toIntAlgHom
  have hi : i.range.FG := by
    rw [← Algebra.map_top]
    exact Subalgebra.FG.map i (Algebra.FiniteType.out (R := ℤ) (A := A))
  obtain ⟨s, hs⟩ := hi
  let B := Algebra.adjoin ℚ (s : Set K)
  have hB : i.range ≤ B.restrictScalars ℤ := by
    rw [← hs]
    exact Algebra.adjoin_le fun _ hx => Algebra.subset_adjoin hx
  let j : A →ₐ[ℤ] B := (Subalgebra.inclusion hB).comp i.rangeRestrict
  have : Algebra.FiniteType ℚ B := (Subalgebra.fg_iff_finiteType B).mp
    (Subalgebra.fg_adjoin_finset s)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  let E := B ⧸ m
  let : Field E := Ideal.Quotient.field m
  let : Algebra ℚ E := Ideal.Quotient.algebra ℚ
  let : Module.Finite ℚ E := finite_of_finite_type_of_isJacobsonRing ℚ E
  let : NumberField E := NumberField.of_module_finite ℚ E
  let g : A →ₐ[ℤ] E := ((Ideal.Quotient.mk m).comp j.toRingHom).toIntAlgHom
  have hg : g.range.FG := by
    rw [← Algebra.map_top]
    exact Subalgebra.FG.map g (Algebra.FiniteType.out (R := ℤ) (A := A))
  obtain ⟨p, hp, hbad, v, hover, hdeg, _, f, hf⟩ :=
    AlgebraicNumberTheory.PrimeSelection.exists_degreeOne_integral_place E g.range hg bad
  obtain ⟨t, _, _⟩ :=
    AlgebraicNumberTheory.PrimeSelection.exists_integralCoefficients_in_originalValuationRing
      v g.range.val.toRingHom f hf
  obtain ⟨e⟩ := residueField_originalValuation_equiv_zmod E p hp v hover hdeg
  let ρ := e.toRingHom.comp ((IsLocalRing.residue _).comp (t.comp g.rangeRestrict.toRingHom))
  refine ⟨p, hp, hbad, ρ, fun z => ?_⟩
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
  exact ⟨(n : A), map_intCast ρ n⟩


/-- The prime-field quotient gives a closed point of the integral model. -/
theorem exists_maximalIdeal_primeResidue_of_finiteType_int
    (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
    (bad : Finset ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ∉ bad ∧
      ∃ m : Ideal A, m.IsMaximal ∧ Nonempty (A ⧸ m ≃+* ZMod p) := by
  obtain ⟨p, hp, hbad, f, hf⟩ := exists_primeResidue_of_finiteType_int A bad
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨p, hp, hbad, RingHom.ker f, RingHom.ker_isMaximal_of_surjective f hf,
    ⟨RingHom.quotientKerEquivOfSurjective hf⟩⟩

end AnabelianGeometry.WeightFiltration
