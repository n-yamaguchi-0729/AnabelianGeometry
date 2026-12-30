module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.SchemeTheory.RingTheory.Ramification.FiniteLevelInertiaImage
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PlaceInertiaParameterRamification

/-!
# The common roots parameter under a linear equivalence of ambient fields

The coefficient-preserving equivalence transports the normalization prime
and conjugates the corresponding inertia action. The order of a transported
uniformizer is one, so the common roots parameter is preserved.
-/

public section

noncomputable section

open AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] normalizationCommAlgGaloisAction

private def normalizationRingEquiv_of_ambient
    {A B Ω Λ : Type} [CommRing A] [CommRing B] [Field Ω] [Field Λ]
    [Algebra A Ω] [Algebra B Λ]
    (r : A ≃+* B) (a : Ω ≃+* Λ)
    (ha : ∀ x : A, a (algebraMap A Ω x) = algebraMap B Λ (r x)) :
    normalizationCommAlgCat A Ω ≃+* normalizationCommAlgCat B Λ := by
  have h : (algebraMap B Λ).comp r.toRingHom = a.toRingHom.comp (algebraMap A Ω) :=
    RingHom.ext fun x => (ha x).symm
  have hinv : (algebraMap A Ω).comp r.symm.toRingHom =
      a.symm.toRingHom.comp (algebraMap B Λ) := by
    apply RingHom.ext
    intro x
    apply a.injective
    change a (algebraMap A Ω (r.symm x)) = a (a.symm (algebraMap B Λ x))
    rw [ha, r.apply_symm_apply, a.apply_symm_apply]
  refine
    { toFun := fun x =>
        ⟨a x.val, IsIntegral.map_of_comp_eq r.toRingHom a.toRingHom h x.property⟩
      invFun := fun x =>
        ⟨a.symm x.val, IsIntegral.map_of_comp_eq r.symm.toRingHom a.symm.toRingHom hinv x.property⟩
      left_inv := fun x => Subtype.ext (a.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (a.apply_symm_apply x.val)
      map_mul' := fun x y => Subtype.ext (a.map_mul x.val y.val)
      map_add' := fun x y => Subtype.ext (a.map_add x.val y.val) }

private theorem normalizationRingEquiv_apply_smul
    {A B F L Ω Λ : Type} [CommRing A] [CommRing B]
    [Field F] [Field L] [Field Ω] [Field Λ]
    [Algebra A F] [Algebra B L] [IsFractionRing A F] [IsFractionRing B L]
    [Algebra F Ω] [Algebra L Λ] [Algebra A Ω] [Algebra B Λ]
    [IsScalarTower A F Ω] [IsScalarTower B L Λ]
    [Algebra.IsAlgebraic F Ω] [Algebra.IsAlgebraic L Λ]
    (r : A ≃+* B) (a : Ω ≃+* Λ)
    (ha : ∀ x : A, a (algebraMap A Ω x) = algebraMap B Λ (r x))
    (σ : Gal(Ω/F)) (τ : Gal(Λ/L)) (h : ∀ z, a (σ z) = τ (a z))
    (z : normalizationCommAlgCat A Ω) :
    let e := normalizationRingEquiv_of_ambient r a ha
    e (σ • z) = τ • e z := by
  intro e
  apply Subtype.ext
  have hA := DFunLike.congr_fun (normalizationCommAlg_action_comp_inclusion A F Ω σ) z
  have hB := DFunLike.congr_fun (normalizationCommAlg_action_comp_inclusion B L Λ τ) (e z)
  change σ z.val = (σ • z).val at hA
  change τ (e z).val = (τ • e z).val at hB
  change a (σ • z).val = (τ • e z).val
  rw [← hA, ← hB]
  exact h z.val

/-- Transporting a chosen prime backwards along a linear isomorphism of
ambient fields preserves the original inertia automorphisms at the same
common roots parameter, evaluated before any group quotient. -/
theorem exists_linearAmbient_inertia_parameter
    (K F L Ω Λ : Type) [Field K] [CharZero K] [IsAlgClosed K]
    [Field F] [Field L] [Field Ω] [Field Λ]
    [Algebra K F] [Algebra K L] [Algebra K Ω] [Algebra K Λ]
    [Algebra F Ω] [Algebra L Λ] [IsScalarTower K F Ω] [IsScalarTower K L Λ]
    [IsSepClosure F Ω] [IsSepClosure L Λ]
    (p : Place K F) (w : Place K L)
    [Algebra p.toValuationSubring Ω] [IsScalarTower p.toValuationSubring F Ω]
    [IsScalarTower K p.toValuationSubring Ω]
    [Algebra w.toValuationSubring Λ] [IsScalarTower w.toValuationSubring L Λ]
    [IsScalarTower K w.toValuationSubring Λ]
    (φ : F ≃ₐ[K] L) (a : Ω ≃ₐ[K] Λ)
    (ha : ∀ x : F, a (algebraMap F Ω x) = algebraMap L Λ (φ x))
    (hw : Place.congrRingEquiv φ.toRingEquiv φ.commutes p = w)
    (Q : Ideal (normalizationCommAlgCat w.toValuationSubring Λ)) [Q.IsMaximal] :
    ∃ (R : Ideal (normalizationCommAlgCat p.toValuationSubring Ω)) (hR : R.IsMaximal),
      let : R.IsMaximal := hR
      ∀ (t : (primeToRootsSystem K K).inverseLimit) (z : Ω),
        a (actualNormalizationInertiaElement p.toValuationSubring F Ω R
          (placeInertiaConstantRootsEquiv K F Ω p R t) z) =
        actualNormalizationInertiaElement w.toValuationSubring L Λ Q
          (placeInertiaConstantRootsEquiv K L Λ w Q t) (a z) := by
  subst w
  let w := Place.congrRingEquiv φ.toRingEquiv φ.commutes p
  let r := Place.congrValuationSubringEquiv φ.toRingEquiv φ.commutes p
  have hr (x : p.toValuationSubring) :
      a (algebraMap p.toValuationSubring Ω x) = algebraMap w.toValuationSubring Λ (r x) := by
    calc
      a (algebraMap p.toValuationSubring Ω x) = a (algebraMap F Ω (x : F)) :=
        congrArg a (IsScalarTower.algebraMap_apply p.toValuationSubring F Ω x)
      _ = algebraMap L Λ (φ x) := ha x
      _ = algebraMap w.toValuationSubring Λ (r x) :=
        (IsScalarTower.algebraMap_apply w.toValuationSubring L Λ (r x)).symm
  let e := normalizationRingEquiv_of_ambient r a.toRingEquiv hr
  let R := Q.comap e.toRingHom
  have hR : R.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective e.toRingHom e.surjective (K := Q) (H := inferInstance)
  refine ⟨R, hR, ?_⟩
  intro maxR t z
  let τ := actualNormalizationInertiaElement w.toValuationSubring L Λ Q
    (placeInertiaConstantRootsEquiv K L Λ w Q t)
  let σ : Gal(Ω/F) :=
    AlgEquiv.ofCommutes ((a.toRingEquiv.trans τ.toRingEquiv).trans a.symm.toRingEquiv)
      fun x => by
        apply a.injective
        change a (a.symm (τ (a (algebraMap F Ω x)))) = a (algebraMap F Ω x)
        rw [a.apply_symm_apply, ha, τ.commutes]
  have hconj (u : Ω) : a (σ u) = τ (a u) := a.apply_symm_apply _
  have hτ : τ ∈ Q.inertia Gal(Λ/L) := (placeInertiaConstantRootsEquiv K L Λ w Q t).property
  have hσ : σ ∈ R.inertia Gal(Ω/F) := by
    apply Ideal.mem_inertia.mpr
    intro u
    change e (σ • u - u) ∈ Q
    have hu : e (σ • u) = τ • e u :=
      normalizationRingEquiv_apply_smul r a.toRingEquiv hr σ τ hconj u
    rw [map_sub, hu]
    exact (Ideal.mem_inertia.mp hτ) (e u)
  let E := placeInertiaConstantRootsEquiv K F Ω p R
  let S : (actualNormalizationInertiaGroup p.toValuationSubring F Ω R).carrier := ⟨σ, hσ⟩
  let b := E.symm S
  have hS : actualNormalizationInertiaElement p.toValuationSubring F Ω R (E b) = σ :=
    congrArg (actualNormalizationInertiaElement p.toValuationSubring F Ω R) (E.apply_symm_apply S)
  have hords (x : F) : w.ord (φ x) = (1 : ℤ) * p.ord x :=
    (Place.ord_congrRingEquiv φ.toRingEquiv φ.commutes p x).trans (one_mul _).symm
  have hb : b = t := by
    simpa only [pow_one] using
      placeInertiaConstantRootsEquiv_compare_parameter K F L Ω Λ p w R Q φ.toAlgHom a.toAlgHom
        ha 1 hords b t (fun u => (congrArg (fun v : Gal(Ω/F) => a (v u)) hS).trans (hconj u))
  have helem : actualNormalizationInertiaElement p.toValuationSubring F Ω R (E t) = σ :=
    (congrArg (fun x => actualNormalizationInertiaElement p.toValuationSubring F Ω R (E x))
      hb.symm).trans hS
  exact (congrArg (fun v : Gal(Ω/F) => a (v z)) helem).trans (hconj z)

end AnabelianGeometry.WeightFiltration
