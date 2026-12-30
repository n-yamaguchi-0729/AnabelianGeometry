/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index

public import Nyll.AlgebraicCurves.Places.RingEquiv

/-!
# Riemann spaces under an algebra equivalence

Use the field transport API on places. The order inequalities identify the
image submodule, so the ambient equivalence restricts to the Riemann spaces.
-/

@[expose] public section

namespace AlgebraicCurves.Places.Proofs.Exists_placeEquiv_ord_eq_and_ell_mapDomain_eq

universe u v w
noncomputable section

open AlgebraicCurve

namespace AlgebraicCurve.PlaceTransportGlue

variable {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F] {F' : Type w} [Field F']
  [Algebra K F']


/-- Transport of valuation data. -/
abbrev vsMap (σ : F ≃ₐ[K] F') (A : ValuationSubring F) : ValuationSubring F' :=
  A.comap σ.toRingEquiv.symm.toRingHom

theorem mem_vsMap_iff (σ : F ≃ₐ[K] F') (A : ValuationSubring F) (y : F') :
    y ∈ vsMap σ A ↔ σ.symm y ∈ A := Iff.rfl

/-- Equivalence of valuation data. -/
def vsEquiv (σ : F ≃ₐ[K] F') (A : ValuationSubring F) : A ≃+* vsMap σ A :=
  Place.comapSymmRingEquiv σ.toRingEquiv A

@[scoped simp] theorem coe_vsEquiv_apply (σ : F ≃ₐ[K] F') (A : ValuationSubring F) (x : A) :
    ((vsEquiv σ A x : vsMap σ A) : F') = σ x := rfl

/-- Transport of places. -/
def placeMap (σ : F ≃ₐ[K] F') (v : Place K F) : Place K F' :=
  Place.congrRingEquiv σ.toRingEquiv σ.commutes v

@[scoped simp] theorem placeMap_toValuationSubring (σ : F ≃ₐ[K] F') (v : Place K F) :
    (placeMap σ v).toValuationSubring = vsMap σ v.toValuationSubring := rfl

theorem mem_placeMap_iff (σ : F ≃ₐ[K] F') (v : Place K F) (y : F') :
    y ∈ (placeMap σ v).toValuationSubring ↔ σ.symm y ∈ v.toValuationSubring :=
  mem_vsMap_iff σ _ y

theorem placeMap_symm_placeMap (σ : F ≃ₐ[K] F') (v : Place K F) : placeMap σ.symm
  (placeMap σ v) = v :=
  Place.congr_round_trip σ.toRingEquiv σ.commutes v

/-- The induced equivalence of places. -/
def placeEquiv (σ : F ≃ₐ[K] F') : Place K F ≃ Place K F' :=
  Place.congrEquiv σ.toRingEquiv σ.commutes

@[scoped simp] theorem placeEquiv_apply (σ : F ≃ₐ[K] F') (v : Place K F) : placeEquiv σ v =
  placeMap σ v := rfl
@[scoped simp] theorem placeEquiv_symm_apply (σ : F ≃ₐ[K] F') (w : Place K F') :
    (placeEquiv σ).symm w = placeMap σ.symm w := rfl

theorem coe_placeMap (σ : F ≃ₐ[K] F') (v : Place K F) :
    ((placeMap σ v).toValuationSubring : Set F') = σ '' (v.toValuationSubring : Set F) := by
  apply Set.ext
  intro y
  exact (Set.mem_image_iff_of_inverse (f := σ) (g := σ.symm)
    σ.symm_apply_apply σ.apply_symm_apply).symm

theorem ord_placeMap (σ : F ≃ₐ[K] F') (v : Place K F) (f : F) : (placeMap σ v).ord (σ f) =
  v.ord f :=
  Place.ord_congrRingEquiv σ.toRingEquiv σ.commutes v f

/-- The induced equivalence of residue fields. -/
def residueAlgEquiv (σ : F ≃ₐ[K] F') (v : Place K F) : v.ResidueField ≃ₐ[K]
  (placeMap σ v).ResidueField :=
  Place.congrResidueAlgEquiv σ.toRingEquiv σ.commutes v

theorem deg_placeMap (σ : F ≃ₐ[K] F') (v : Place K F) : (placeMap σ v).deg = v.deg :=
  Place.deg_congrRingEquiv σ.toRingEquiv σ.commutes v

theorem mapDomain_placeEquiv_apply (σ : F ≃ₐ[K] F') (D : Divisor K F) (w : Place K F') :
    (Finsupp.mapDomain (placeEquiv σ) D) w = D ((placeEquiv σ).symm w) :=
  Finsupp.mapDomain_equiv_apply (f := placeEquiv σ) D w

/-- The induced equivalence of Riemann–Roch spaces. -/
def lSpaceEquiv (σ : F ≃ₐ[K] F') (D : Divisor K F) :
    LSpace D ≃ₗ[K] LSpace (Finsupp.mapDomain (placeEquiv σ) D) := by
  refine σ.toLinearEquiv.ofSubmodules _ _ ?_
  apply Submodule.ext
  intro y
  obtain ⟨x, rfl⟩ := σ.surjective y
  have image : σ x ∈ Submodule.map σ.toLinearEquiv.toLinearMap (LSpace D) ↔ x ∈ LSpace D := by
    refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
    rintro ⟨z, hz, eq⟩
    exact σ.injective eq ▸ hz
  rw [image, mem_riemannRochSpace_iff, mem_riemannRochSpace_iff, (placeEquiv σ).surjective.forall]
  apply forall_congr'
  intro v
  rw [map_eq_zero σ, Finsupp.mapDomain_apply_of_injective (placeEquiv σ).injective,
    placeEquiv_apply, ord_placeMap]

theorem ell_mapDomain (σ : F ≃ₐ[K] F') (D : Divisor K F) : ell (Finsupp.mapDomain
  (placeEquiv σ) D) = ell D :=
  (lSpaceEquiv σ D).symm.finrank_eq

theorem degree_mapDomain (σ : F ≃ₐ[K] F') (D : Divisor K F) :
    Divisor.degree (Finsupp.mapDomain (placeEquiv σ) D) = Divisor.degree D := by
  let transport : Divisor K F →+ Divisor K F' := Finsupp.mapDomain.addMonoidHom (placeEquiv σ)
  have natural : Divisor.degree.comp transport = Divisor.degree := by
    apply Finsupp.addHom_ext
    intro v n
    change Divisor.degree (Finsupp.mapDomain (placeEquiv σ) (Finsupp.single v n)) = _
    rw [Finsupp.mapDomain_single, Divisor.degree_single, Divisor.degree_single, placeEquiv_apply,
      deg_placeMap]
  exact DFunLike.congr_fun natural D

theorem isPrincipal_mapDomain_iff (σ : F ≃ₐ[K] F') (D : Divisor K F) :
    Divisor.IsPrincipal (Finsupp.mapDomain (placeEquiv σ) D) ↔ Divisor.IsPrincipal D := by
  unfold Divisor.IsPrincipal
  rw [σ.surjective.exists]
  apply exists_congr
  intro x
  rw [ne_eq, map_eq_zero σ, (placeEquiv σ).surjective.forall]
  refine and_congr Iff.rfl (forall_congr' fun v => ?_)
  rw [Finsupp.mapDomain_apply_of_injective (placeEquiv σ).injective,
    placeEquiv_apply, ord_placeMap]

end AlgebraicCurve.PlaceTransportGlue

open AlgebraicCurve.PlaceTransportGlue in
theorem _root_.AlgebraicCurve.exists_placeEquiv_ord_eq_and_ell_mapDomain_eq
    {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F] {F' : Type w} [Field F']
      [Algebra K F']
    (σ : F ≃ₐ[K] F') :
    ∃ π : Place K F ≃ Place K F',
      (∀ v : Place K F, ((π v).toValuationSubring : Set F') = σ '' (v.toValuationSubring : Set F)) ∧
      (∀ (v : Place K F) (f : F), (π v).ord (σ f) = v.ord f) ∧
      (∀ v : Place K F, (π v).deg = v.deg) ∧
      (∀ D : Divisor K F, ell (Finsupp.mapDomain π D) = ell D) ∧
      (∀ D : Divisor K F, Divisor.degree (Finsupp.mapDomain π D) = Divisor.degree D) ∧
      (∀ D : Divisor K F, Divisor.IsPrincipal (Finsupp.mapDomain π D) ↔ Divisor.IsPrincipal D) :=
  ⟨placeEquiv σ, coe_placeMap σ, ord_placeMap σ, deg_placeMap σ,
    ell_mapDomain σ, degree_mapDomain σ, isPrincipal_mapDomain_iff σ⟩

end
end AlgebraicCurves.Places.Proofs.Exists_placeEquiv_ord_eq_and_ell_mapDomain_eq
