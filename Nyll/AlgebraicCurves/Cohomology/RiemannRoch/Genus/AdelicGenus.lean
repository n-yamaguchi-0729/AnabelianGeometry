/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.SubmoduleLayers
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Divisors.Degree.DegreeArithmetic
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SectionBounds
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Ring.RingNF

/-! # Bounded families modulo global functions

The dimension of an interval of bounded families is its degree, computed one
residue field at a time. Two applications of the second isomorphism theorem
account for global sections. Once the resulting dimension difference is zero
on a cofinal system of bounds, the corresponding sum fills the adelic space.
-/

@[expose] public section

open Module AlgebraicCurve
open AlgebraicCurves.Cohomology.SubmoduleLayers

namespace AlgebraicCurves.Cohomology.RiemannRoch.Proofs.IndexOfSpecialty_eq_of_genusReached

variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X]

namespace AlgebraicCurve

open _root_.AlgebraicCurve

variable {F : Type*} [Field F] [Algebra K F]

theorem one_le_deg [IsCurveOver K F] (P : Place K F) : 1 ≤ P.deg := by
  have : Module.Finite K P.ResidueField := IsCurveOver.finiteResidue P
  exact Module.finrank_pos

/-- Transport sections under a principal shift of the divisor. -/
noncomputable def lSpaceShiftEquiv (D : Divisor K F) {g : F} (hg : g ≠ 0)
    {Dg : Divisor K F} (hDg : ∀ v, Dg v = v.ord g) :
    LSpace D ≃ₗ[K] LSpace (D + Dg) := by
  have test (y : F) : y * g ∈ LSpace D ↔ y ∈ LSpace (D + Dg) := by
    by_cases zero : y = 0
    · rw [zero, zero_mul]
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    rw [mem_lSpace_iff_ord, mem_lSpace_iff_ord, or_iff_right (mul_ne_zero zero hg),
      or_iff_right zero]
    exact forall_congr' fun v => by rw [v.ord_mul zero hg, add_apply, hDg]; omega
  let m := ((LinearMap.mulRight K g).comp (LSpace (D + Dg)).subtype).codRestrict
    (LSpace D) (fun y => (test _).mpr y.property)
  refine (LinearEquiv.ofBijective m ⟨?_, ?_⟩).symm
  · exact fun _ _ eq => Subtype.ext (mul_right_cancel₀ hg (congrArg Subtype.val eq))
  · intro y
    have back : y.val / g * g = y.val := div_mul_cancel₀ _ hg
    exact ⟨⟨y.val / g, (test _).mp (by rw [back]; exact y.property)⟩, Subtype.ext back⟩

theorem finrank_adeleBdd_quotient [IsCurveOver K F] {D₁ D₂ : Divisor K F} (hD : D₁ ≤ D₂) :
    Module.Finite K (Layer (adeleBdd D₁) (adeleBdd D₂)) ∧
      (finrank K (Layer (adeleBdd D₁) (adeleBdd D₂)) : ℤ) = D₂.degree - D₁.degree := by
  refine Divisor.interval_induction hD (fun E =>
    Module.Finite K (Layer (adeleBdd D₁) (adeleBdd E)) ∧
      (finrank K (Layer (adeleBdd D₁) (adeleBdd E)) : ℤ) = E.degree - D₁.degree) ?_ ?_
  · have : Subsingleton (Layer (adeleBdd D₁) (adeleBdd D₁)) :=
      Submodule.Quotient.subsingleton_iff.mpr (by rw [Submodule.comap_subtype_self])
    exact ⟨Module.Finite.of_finite, by rw [finrank_zero_of_subsingleton, Nat.cast_zero, sub_self]⟩
  · intro E v lower ih
    let A := E - Finsupp.single v 1
    have inc : A ≤ E := sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one)
    obtain ⟨r, onto, kernel⟩ := adele_residue_exact E v
    let e : Layer (adeleBdd A) (adeleBdd E) ≃ₗ[K] v.ResidueField :=
      (Submodule.quotEquivOfEq _ _ kernel.symm).trans (r.quotKerEquivOfSurjective onto)
    have : Module.Finite K v.ResidueField := IsCurveOver.finiteResidue v
    have : Module.Finite K (Layer (adeleBdd A) (adeleBdd E)) := Module.Finite.equiv e.symm
    have := ih.1
    obtain ⟨finite, dim⟩ := finrank_quotient_chain
      (adeleBdd_mono lower) (adeleBdd_mono inc)
    refine ⟨finite, ?_⟩
    have rank : finrank K (Layer (adeleBdd A) (adeleBdd E)) = v.deg := e.finrank_eq
    have prev := ih.2
    rw [map_sub, Divisor.degree_single, one_mul] at prev
    rw [dim, rank]
    omega

theorem finrank_adeleBddSup_quotient [IsCurveOver K F] [Nonempty (Place K F)]
    {D₁ D₂ : Divisor K F} (hD : D₁ ≤ D₂) [FiniteDimensional K (LSpace D₂)] :
    Module.Finite K (Layer (adeleBdd D₁ ⊔ globalSub K F) (adeleBdd D₂ ⊔ globalSub K F)) ∧
      (finrank K (Layer (adeleBdd D₁ ⊔ globalSub K F) (adeleBdd D₂ ⊔ globalSub K F)) : ℤ)
        = (D₂.degree - ell D₂) - (D₁.degree - ell D₁) := by
  obtain ⟨finite, dim⟩ := finrank_adeleBdd_quotient hD
  have : Module.Finite K ↥(adeleBdd D₂ ⊓ globalSub K F) :=
    Module.Finite.equiv (lSpaceEquivAdeleBddInfGlobal D₂)
  obtain ⟨small, sum⟩ := layer_sup (adeleBdd_mono hD) (globalSub K F)
  rw [finrank_adeleBdd_inf_global_eq_ell, finrank_adeleBdd_inf_global_eq_ell] at sum
  exact ⟨small, by omega⟩

theorem adeleBdd_sup_globalSub_le_adeleSpace [HasPrincipalDivisors K F] (D : Divisor K F) :
    adeleBdd D ⊔ globalSub K F ≤ adeleSpace K F := by
  refine sup_le adeleBdd_le_adeleSpace ?_
  rintro _ ⟨f, rfl⟩
  exact diagonal_mem_adeleSpace f

theorem adeleBddPrincipal_eq_comap [HasPrincipalDivisors K F] (D : Divisor K F) :
    adeleBddPrincipal K F D = (adeleBdd D ⊔ globalSub K F).comap (adeleSpace K F).subtype := by
  refine le_antisymm (sup_le (Submodule.comap_mono le_sup_left)
    (Submodule.comap_mono le_sup_right)) ?_
  intro a ha
  obtain ⟨x, hx, y, hy, eq⟩ := Submodule.mem_sup.mp
    (show a.val ∈ adeleBdd D ⊔ globalSub K F from ha)
  have inside := adeleBdd_sup_globalSub_le_adeleSpace D
  exact Submodule.mem_sup.mpr ⟨⟨x, inside (Submodule.mem_sup_left hx)⟩, hx,
    ⟨y, inside (Submodule.mem_sup_right hy)⟩, hy, Subtype.ext eq⟩

theorem gate_riemannInequality_of_genusReached
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀) (D : Divisor K F) :
    Divisor.degree D + 1 - γ ≤ (ell D : ℤ) := by
  have := h.isMax D
  omega

end AlgebraicCurve
end AlgebraicCurves.Cohomology.RiemannRoch.Proofs.IndexOfSpecialty_eq_of_genusReached

namespace AlgebraicCurve

open AlgebraicCurves.Cohomology.RiemannRoch.Proofs
open IndexOfSpecialty_eq_of_genusReached
open IndexOfSpecialty_eq_of_genusReached.AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem finiteDimensional_lSpace [IsCurveOver K F]
    [hL0 : FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    (D : Divisor K F) : FiniteDimensional K ↥(LSpace D) := by
  have growing : Module.Finite K (LSpace (D ⊔ 0)) := by
    refine Divisor.interval_induction (le_sup_right : 0 ≤ D ⊔ 0)
      (fun E => Module.Finite K ↥(LSpace E)) hL0 ?_
    intro E v _ prev
    obtain ⟨r, ker⟩ := section_residue_kernel E v
    have : Module.Finite K v.ResidueField := IsCurveOver.finiteResidue v
    have : Module.Finite K (LSpace E ⧸ LinearMap.ker r) :=
      Module.Finite.equiv r.quotKerEquivRange.symm
    have sub : LSpace (E - Finsupp.single v 1) ≤ LSpace E :=
      lSpace_mono (sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one))
    have : Module.Finite K (LinearMap.ker r) := by
      rw [ker]
      exact Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe sub).symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker r)
  exact Submodule.finiteDimensional_of_le (lSpace_mono (le_sup_left : D ≤ D ⊔ 0))

theorem ell_sub_ell_le_degree_sub_degree [IsCurveOver K F] {D₁ D₂ : Divisor K F}
    (hD : D₁ ≤ D₂) [FiniteDimensional K ↥(LSpace D₂)] :
    (ell D₂ : ℤ) - (ell D₁ : ℤ) ≤ D₂.degree - D₁.degree := by
  refine Divisor.interval_induction hD
    (fun E => (ell E : ℤ) - ell D₁ ≤ E.degree - D₁.degree) ?_ ?_
  · rw [sub_self, sub_self]
  · intro E v _ ih
    rw [map_sub, Divisor.degree_single, one_mul] at ih
    have := ell_le_ell_sub_single_add_deg E v
    omega

theorem exists_riemannGenusReachedAt_of_bounded [IsCurveOver K F]
    [FiniteDimensional K ↥(LSpace (0 : Divisor K F))] (hbdd : RiemannGenusBounded K F) :
    ∃ (γ : ℤ) (D₀ : Divisor K F), RiemannGenusReachedAt γ D₀ := by
  classical
  obtain ⟨bound, le⟩ := hbdd
  let gap (D : Divisor K F) := (bound - (D.degree - ell D)).toNat
  have start : ∃ n, ∃ D : Divisor K F, gap D = n := ⟨_, 0, rfl⟩
  obtain ⟨D, attained⟩ := Nat.find_spec start
  refine ⟨D.degree - ell D + 1, D, finiteDimensional_lSpace D, by omega, ?_⟩
  intro E
  have minimal : Nat.find start ≤ gap E := Nat.find_min' start ⟨E, rfl⟩
  have lowerD := le D
  have lowerE := le E
  unfold gap at attained minimal
  omega

section

variable [IsCurveOver K F] [Nonempty (Place K F)]
    [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F}

private theorem cofinal_bounds (h : RiemannGenusReachedAt γ D₀)
    {E : Divisor K F} (above : D₀ ≤ E) :
    E.degree - ell E = γ - 1 ∧
      adeleBdd E ⊔ globalSub K F = adeleBdd D₀ ⊔ globalSub K F := by
  have := finiteDimensional_lSpace E
  obtain ⟨finite, eq⟩ := finrank_adeleBddSup_quotient above
  have lower := h.eq
  have upper := h.isMax E
  refine ⟨by omega, le_antisymm ?_ (sup_le_sup_right (adeleBdd_mono above) _)⟩
  let A := adeleBdd D₀ ⊔ globalSub K F
  let B := adeleBdd E ⊔ globalSub K F
  have trivial : Subsingleton (Layer A B) := (finrank_zero_iff (R := K)).mp (by unfold A B; omega)
  have all : A.comap B.subtype = ⊤ := Submodule.Quotient.subsingleton_iff.mp trivial
  intro x hx
  exact (show (⟨x, hx⟩ : B) ∈ A.comap B.subtype by rw [all]; exact Submodule.mem_top)

theorem adeleSpace_eq_of_genusReached (h : RiemannGenusReachedAt γ D₀) :
    adeleSpace K F = adeleBdd D₀ ⊔ globalSub K F := by
  refine le_antisymm ?_ (adeleBdd_sup_globalSub_le_adeleSpace D₀)
  intro a ha
  obtain ⟨D, bound⟩ := mem_adeleSpace_iff.mp ha
  rw [← (cofinal_bounds h (le_sup_right : D₀ ≤ D ⊔ D₀)).2]
  exact Submodule.mem_sup_left (adeleBdd_mono le_sup_left bound)

theorem indexOfSpecialty_eq_of_genusReached (h : RiemannGenusReachedAt γ D₀)
    (D : Divisor K F) :
    Module.Finite K (↥(adeleSpace K F) ⧸ adeleBddPrincipal K F D) ∧
      (indexOfSpecialty D : ℤ) = (ell D : ℤ) - (D.degree + 1 - γ) := by
  have := finiteDimensional_lSpace (D ⊔ D₀)
  obtain ⟨degree, stabilized⟩ := cofinal_bounds h (le_sup_right : D₀ ≤ D ⊔ D₀)
  have full := stabilized.trans (adeleSpace_eq_of_genusReached h).symm
  have piece := finrank_adeleBddSup_quotient (le_sup_left : D ≤ D ⊔ D₀)
  rw [full] at piece
  rw [indexOfSpecialty_eq, adeleBddPrincipal_eq_comap]
  refine ⟨piece.1, ?_⟩
  change (finrank K (Layer (adeleBdd D ⊔ globalSub K F) (adeleSpace K F)) : ℤ) = _
  rw [piece.2]
  omega

theorem indexOfSpecialty_eq_zero_of_genusReached (h : RiemannGenusReachedAt γ D₀) :
    indexOfSpecialty D₀ = 0 := by
  have := (indexOfSpecialty_eq_of_genusReached h D₀).2
  have reached := h.eq
  omega

theorem omegaSpace_finite_of_genusReached (h : RiemannGenusReachedAt γ D₀) (D : Divisor K F) :
    Module.Finite K ↥(omegaSpace D) := by
  have finite := (indexOfSpecialty_eq_of_genusReached h D).1
  exact Module.Finite.of_injective (omegaSpaceEquivIndexDual D).toLinearMap
    (omegaSpaceEquivIndexDual D).injective

end

theorem exists_genus_riemannIndex_of_stichtenothGenusExists [IsCurveOver K F]
    (h : StichtenothGenusExists K F) :
    ∃ γ : ℤ, ∀ D : Divisor K F,
      Module.Finite K (↥(adeleSpace K F) ⧸ adeleBddPrincipal K F D) ∧
        (indexOfSpecialty D : ℤ) = (ell D : ℤ) - (D.degree + 1 - γ) := by
  rcases h with ⟨places, finite, γ, D, attained⟩
  exact ⟨γ, indexOfSpecialty_eq_of_genusReached attained⟩

theorem riemannIndexFormula_of_genusReached
    (hg : ∀ [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)],
      RiemannGenusReached K F (genus K F)) :
    RiemannIndexFormula K F := by
  intro curve canonical D
  rcases hg with ⟨places, finite, base, attained⟩
  exact (indexOfSpecialty_eq_of_genusReached attained D).2

end AlgebraicCurve
