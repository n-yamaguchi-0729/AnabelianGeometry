/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkTensorLocal
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkFlat
public import Mathlib.RingTheory.TensorProduct.Quotient

/-! # Strictly Henselian closed sections of an actual geometric stalk -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace EtaleFundamentalGroups.StrictHenselian

universe u

/-- The quotient of the actual geometric stalk along a strictly Henselian
closed subscheme is the original closed subscheme. The equivalence intertwines
its specified quotient map and the original germ map. -/
theorem geometricStalk_quotientEquiv_of_surjective
    {R T Ω : Type u} [CommRing R] [CommRing T] [Field Ω]
    [HenselianLocalRing T] [IsSepClosed (IsLocalRing.ResidueField T)]
    (q : R →+* T) (hq : Function.Surjective q) (ψ : T →+* Ω) [IsLocalHom ψ] :
    let φ := ψ.comp q
    let H := geometricStalk (Spec.map (CommRingCat.ofHom φ))
    let : Algebra R H := (geometricStalkStructureMap φ).toAlgebra
    let J := (RingHom.ker q).map (algebraMap R H)
    ∃ e : T ≃+* (H ⧸ J), ∀ r, e (q r) = Ideal.Quotient.mk J (algebraMap R H r) := by
  intro φ H hRH J
  let I := RingHom.ker q
  let Q := H ⧸ J
  let : Algebra R T := q.toAlgebra
  let B := T ⊗[R] H
  let qeval := (geometricStalkEvaluation (Spec.map (CommRingCat.ofHom φ))).hom
  have hJ : J ≤ RingHom.ker qeval := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change qeval (algebraMap R H r) = 0
    have hr' : φ r = 0 := by
      change ψ (q r) = 0
      rw [show q r = 0 from hr, map_zero]
    exact (geometricStalkStructureMap_evaluation_apply φ r).trans hr'
  let eval : Q →+* Ω := Ideal.Quotient.lift J qeval hJ
  let : Nontrivial Q := eval.domain_nontrivial
  let : IsLocalRing Q :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  let qEquiv : (R ⧸ I) ≃ₐ[R] T :=
    { q.quotientKerEquivOfSurjective hq with commutes' := fun _ ↦ rfl }
  let e : Q ≃+* B := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor H I).toRingEquiv.trans
    (Algebra.TensorProduct.congr qEquiv AlgEquiv.refl).toRingEquiv
  have e_apply (r : R) : e (Ideal.Quotient.mk J (algebraMap R H r)) = algebraMap T B (q r) := by
    change (Algebra.TensorProduct.congr qEquiv AlgEquiv.refl)
      ((1 : R ⧸ I) ⊗ₜ[R] algebraMap R H r) = q r ⊗ₜ[R] (1 : H)
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one]
    change (1 : T) ⊗ₜ[R] algebraMap R H r = algebraMap R T r ⊗ₜ[R] (1 : H)
    exact (Algebra.TensorProduct.tmul_one_eq_one_tmul r).symm
  let : IsLocalRing B := e.isLocalRing
  let g := eval.comp e.symm.toRingHom
  have g_comp : g.comp (algebraMap T B) = ψ := by
    apply RingHom.ext
    intro t
    obtain ⟨r, rfl⟩ := hq t
    change eval (e.symm (algebraMap T B (q r))) = _
    rw [← e_apply, e.symm_apply_apply]
    exact geometricStalkStructureMap_evaluation_apply φ r
  let : IsLocalHom (g.comp (algebraMap T B)) := g_comp ▸ inferInstanceAs (IsLocalHom ψ)
  let : IsLocalHom (algebraMap T B) := isLocalHom_of_comp _ g
  let P := IsLocalRing.maximalIdeal B
  let : P.LiesOver (IsLocalRing.maximalIdeal T) :=
    ⟨(IsLocalRing.maximalIdeal_comap (algebraMap T B)).symm⟩
  let : IsLocalization P.primeCompl B := IsLocalization.of_le_isUnit fun b hb ↦ by
    change b ∉ IsLocalRing.maximalIdeal B at hb
    change IsUnit b
    simpa only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] using hb
  have hLoc : Function.Bijective (algebraMap B (Localization.AtPrime P)) :=
    IsLocalization.bijective P.primeCompl (algebraMap B _) (by
      rw [Algebra.algebraMap_self, RingHom.comp_id])
  have hTensor : Function.Bijective (algebraMap T B) := (hLoc.of_comp_iff' (algebraMap T B)).mp (by
    change Function.Bijective ((algebraMap B (Localization.AtPrime P)).comp (algebraMap T B))
    rw [← IsScalarTower.algebraMap_eq T B (Localization.AtPrime P)]
    exact geometricStalk_tensor_localizationAtPrime_bijective (T := T) φ P)
  refine ⟨(RingEquiv.ofBijective (algebraMap T B) hTensor).trans e.symm, fun r ↦ ?_⟩
  change e.symm (algebraMap T B (q r)) = Ideal.Quotient.mk J (algebraMap R H r)
  rw [← e_apply, e.symm_apply_apply]

/-- A prime coordinate cutting out the original closed section remains prime
and vanishes at the geometric point after taking the actual stalk. -/
theorem geometricStalk_prime_coordinate_of_surjective
    {R T Ω : Type u} [CommRing R] [IsDomain R] [CommRing T] [IsDomain T] [Field Ω]
    [HenselianLocalRing T] [IsSepClosed (IsLocalRing.ResidueField T)]
    (q : R →+* T) (hq : Function.Surjective q) (ψ : T →+* Ω) [IsLocalHom ψ]
    (a : R) (ha : Prime a) (hI : RingHom.ker q = Ideal.span {a}) :
    let φ := ψ.comp q
    let H := geometricStalk (Spec.map (CommRingCat.ofHom φ))
    let : Algebra R H := (geometricStalkStructureMap φ).toAlgebra
    Prime (algebraMap R H a) ∧ algebraMap R H a ∈ IsLocalRing.maximalIdeal H := by
  intro φ H hRH
  let J := (RingHom.ker q).map (algebraMap R H)
  have hJ : J = Ideal.span {algebraMap R H a} := by
    rw [show J = (RingHom.ker q).map (algebraMap R H) from rfl,
      hI, Ideal.map_span, Set.image_singleton]
  obtain ⟨e, _⟩ := geometricStalk_quotientEquiv_of_surjective q hq ψ
  let : IsDomain (H ⧸ J) := e.symm.toMulEquiv.isDomain T
  have hPrime : J.IsPrime := (Ideal.Quotient.isDomain_iff_prime J).mp inferInstance
  have hNonzero : algebraMap R H a ≠ 0 := by
    change geometricStalkStructureMap φ a ≠ 0
    simpa only [map_zero] using (geometricStalkStructureMap_injective_of_isDomain φ).ne ha.ne_zero
  refine ⟨(Ideal.span_singleton_prime hNonzero).mp (hJ ▸ hPrime), ?_⟩
  apply (geometricStalk_mem_maximalIdeal_iff (Spec.map (CommRingCat.ofHom φ)) _).mpr
  have haI : a ∈ RingHom.ker q := hI ▸ Ideal.subset_span (Set.mem_singleton a)
  have hZero : φ a = 0 := by
    change ψ (q a) = 0
    rw [show q a = 0 from haI, map_zero]
  exact (geometricStalkStructureMap_evaluation_apply φ a).trans hZero

end EtaleFundamentalGroups.StrictHenselian
