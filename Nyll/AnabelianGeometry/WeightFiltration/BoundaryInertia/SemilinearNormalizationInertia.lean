/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Kummer.Concrete.SemilinearConjugation
public import Nyll.SchemeTheory.RingTheory.Ramification.FiniteLevelInertiaImage
public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteNormalizationPrime

/-!
# Transport of actual normalization inertia by a semilinear lift

The lift restricts to the normalization rings as it preserves the monic
relations over their valuation rings. Conjugation is tested on the same
elements modulo the transported maximal prime.
-/

public section

noncomputable section

open SchemeTheory KummerTheory EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] normalizationCommAlgGaloisAction

private def normalizationEquiv
    {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra A Ω] [Algebra B Ω]
    (r : A ≃+* B) (a : Ω ≃+* Ω)
    (ha : ∀ x : A, a (algebraMap A Ω x) = algebraMap B Ω (r x)) :
    normalizationCommAlgCat A Ω ≃+* normalizationCommAlgCat B Ω := by
  have h : (algebraMap B Ω).comp r.toRingHom = a.toRingHom.comp (algebraMap A Ω) :=
    RingHom.ext fun x => (ha x).symm
  have hinv : (algebraMap A Ω).comp r.symm.toRingHom =
      a.symm.toRingHom.comp (algebraMap B Ω) := by
    apply RingHom.ext
    intro x
    apply a.injective
    change a (algebraMap A Ω (r.symm x)) = a (a.symm (algebraMap B Ω x))
    rw [ha, r.apply_symm_apply, a.apply_symm_apply]
  refine
    { toFun := fun x => ⟨a x.val, IsIntegral.map_of_comp_eq r.toRingHom a.toRingHom h x.property⟩
      invFun := fun x =>
        ⟨a.symm x.val, IsIntegral.map_of_comp_eq r.symm.toRingHom a.symm.toRingHom hinv x.property⟩
      left_inv := fun x => Subtype.ext (a.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (a.apply_symm_apply x.val)
      map_mul' := fun x y => Subtype.ext (a.map_mul x.val y.val)
      map_add' := fun x y => Subtype.ext (a.map_add x.val y.val) }

/-- A specified normalization ring isomorphism carries the exact
stabilizer on the inertia residue quotient. -/
theorem normalizationInertia_map_of_semilinear_comap
    {A B F Ω : Type} [CommRing A] [CommRing B] [Field F] [Field Ω]
    [Algebra A F] [Algebra B F] [IsFractionRing A F] [IsFractionRing B F]
    [Algebra F Ω] [Algebra A Ω] [Algebra B Ω]
    [IsScalarTower A F Ω] [IsScalarTower B F Ω] [Algebra.IsAlgebraic F Ω]
    (φ : F ≃+* F) (a : Ω ≃+* Ω)
    (ha : ∀ x : F, a (algebraMap F Ω x) = algebraMap F Ω (φ x))
    (e : normalizationCommAlgCat A Ω ≃+* normalizationCommAlgCat B Ω)
    (he : ∀ z : normalizationCommAlgCat A Ω, (e z).val = a z.val)
    (Q : Ideal (normalizationCommAlgCat B Ω)) :
    ((Q.comap e.toRingHom).inertia Gal(Ω/F)).map
      (semilinearGaloisConjugateEquiv φ a ha).toMonoidHom = Q.inertia Gal(Ω/F) := by
  let R := Q.comap e.toRingHom
  let s := semilinearGaloisConjugateEquiv φ a ha
  have hcompat (σ : Gal(Ω/F)) (z : normalizationCommAlgCat A Ω) :
      e (σ • z) = s σ • e z := by
    apply Subtype.ext
    have hA := DFunLike.congr_fun (normalizationCommAlg_action_comp_inclusion A F Ω σ) z
    have hB := DFunLike.congr_fun (normalizationCommAlg_action_comp_inclusion B F Ω (s σ)) (e z)
    change σ z.val = (σ • z).val at hA
    change s σ (e z).val = (s σ • e z).val at hB
    change (e (σ • z)).val = (s σ • e z).val
    rw [he, ← hA, ← hB, he]
    rw [show s σ (a z.val) = a (σ (a.symm (a z.val))) from rfl, a.symm_apply_apply]
  have hmem (σ : Gal(Ω/F)) : σ ∈ R.inertia Gal(Ω/F) ↔ s σ ∈ Q.inertia Gal(Ω/F) := by
    rw [Ideal.mem_inertia, Ideal.mem_inertia]
    constructor
    · intro h z
      obtain ⟨w, rfl⟩ := e.surjective z
      have hw : e (σ • w - w) ∈ Q := h w
      rwa [map_sub, hcompat] at hw
    · intro h z
      change e (σ • z - z) ∈ Q
      rw [map_sub, hcompat]
      exact h (e z)
  apply Subgroup.ext
  intro σ
  obtain ⟨σ, rfl⟩ := s.surjective σ
  constructor
  · rintro ⟨τ, hτ, h⟩
    have hs : τ = σ := s.injective h
    exact (hmem σ).mp (hs ▸ hτ)
  · intro h
    exact ⟨σ, (hmem σ).mpr h, rfl⟩

/-- The same semilinear lift transports the chosen prime and its actual
inertia in the relative Galois group. -/
theorem exists_inertia_eq_of_semilinear_lift
    {A B F Ω : Type} [CommRing A] [CommRing B] [Field F] [Field Ω]
    [Algebra A F] [Algebra B F] [IsFractionRing A F] [IsFractionRing B F]
    [Algebra F Ω] [Algebra A Ω] [Algebra B Ω]
    [IsScalarTower A F Ω] [IsScalarTower B F Ω] [Algebra.IsAlgebraic F Ω]
    (r : A ≃+* B) (φ : F ≃+* F) (a : Ω ≃+* Ω)
    (ha : ∀ x : F, a (algebraMap F Ω x) = algebraMap F Ω (φ x))
    (hr : ∀ x : A, φ (algebraMap A F x) = algebraMap B F (r x))
    (Q : Ideal (normalizationCommAlgCat B Ω)) [Q.IsMaximal] :
    ∃ R : Ideal (normalizationCommAlgCat A Ω), R.IsMaximal ∧
      (R.inertia Gal(Ω/F)).map
          (semilinearGaloisConjugateEquiv φ a ha).toMonoidHom = Q.inertia Gal(Ω/F) := by
  have ha' (x : A) : a (algebraMap A Ω x) = algebraMap B Ω (r x) := by
    rw [IsScalarTower.algebraMap_apply A F Ω, ha, hr, ← IsScalarTower.algebraMap_apply B F Ω]
  let e := normalizationEquiv r a ha'
  let R := Q.comap e.toRingHom
  have hR : R.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective e.toRingHom e.surjective (K := Q) (H := inferInstance)
  refine ⟨R, hR, ?_⟩
  exact normalizationInertia_map_of_semilinear_comap φ a ha e (fun _ => rfl) Q

/-- Contraction to the finite normalization commutes with the semilinear
change of valuation ring, through the same two ambient automorphisms. -/
theorem exists_normalizationContraction_semilinear
    {A B L Ω : Type} [CommRing A] [CommRing B] [Field L] [Field Ω]
    [Algebra A L] [Algebra B L] [Algebra L Ω] [Algebra A Ω] [Algebra B Ω]
    [IsScalarTower A L Ω] [IsScalarTower B L Ω]
    (r : A ≃+* B) (f : L ≃+* L) (g : Ω ≃+* Ω)
    (hf : ∀ a : A, f (algebraMap A L a) = algebraMap B L (r a))
    (hg : ∀ x : L, g (algebraMap L Ω x) = algebraMap L Ω (f x)) :
    ∃ (eL : integralClosure A L ≃+* integralClosure B L)
      (eΩ : integralClosure A Ω ≃+* integralClosure B Ω),
      (∀ x, (eL x : L) = f (x : L)) ∧ (∀ x, (eΩ x : Ω) = g (x : Ω)) ∧
      ∀ Q : Ideal (integralClosure B Ω),
        absoluteNormalizationPrimeContraction (A := A) (L := L) (Omega := Ω)
            (Q.comap eΩ.toRingHom) =
          (absoluteNormalizationPrimeContraction (A := B) (L := L) (Omega := Ω) Q).comap
            eL.toRingHom := by
  have hA (a : A) : g (algebraMap A Ω a) = algebraMap B Ω (r a) := by
    rw [IsScalarTower.algebraMap_apply A L Ω, hg, hf,
      ← IsScalarTower.algebraMap_apply B L Ω]
  let eL : integralClosure A L ≃+* integralClosure B L := normalizationEquiv r f hf
  let eΩ : integralClosure A Ω ≃+* integralClosure B Ω := normalizationEquiv r g hA
  refine ⟨eL, eΩ, fun _ => rfl, fun _ => rfl, ?_⟩
  intro Q
  let F := finiteNormalizationToAbsoluteNormalization (A := A) (L := L) (Omega := Ω)
  let G := finiteNormalizationToAbsoluteNormalization (A := B) (L := L) (Omega := Ω)
  apply Ideal.ext
  intro x
  change eΩ (F x) ∈ Q ↔ G (eL x) ∈ Q
  exact Iff.of_eq (congrArg (fun z : integralClosure B Ω => z ∈ Q)
    (Subtype.ext (hg (x : L))))

end AnabelianGeometry.WeightFiltration
