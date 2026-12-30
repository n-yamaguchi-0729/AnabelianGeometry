/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelBoundaryRatios
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTorusCorrespondence

/-! # Recovering the boundary and the field for curves of genus at most one -/

public section

universe u

namespace AlgebraicCurve.Modulus

open Divisor

variable {K F G : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] [Algebra.EssFiniteType K F]

/-- For a curve of genus zero every degree-zero divisor is principal. -/
theorem principal_iff_degree_of_genus_zero (hg : genusFF K F = 0) (B : Divisor K F) :
    B.IsPrincipal ↔ B.degree = 0 := by
  refine ⟨degree_eq_zero_of_isPrincipal, fun h => ?_⟩
  obtain ⟨W, hw⟩ := exists_canonicalDivisor_genusFF_riemannRoch K F
  have hr := hw B
  rw [hg, h] at hr
  exact mem_principal.mp (principal_of_section h (by omega))

variable [Field G] [Algebra K G] [IsCurveOver K G] [Algebra.EssFiniteType K G]
  {r : ℕ} {A : Type*} [CommGroup A] {q p : (Fin r → Kˣ) →* A}
  {S : Finset (Place K F)} {T : Finset (Place K G)}
  {e : Place K F ≃ Place K G} {α : Fin r ≃ ↥S} {β : Fin r ≃ ↥T}

/-- The recovered permutation extends the given open correspondence.
The resulting semilinear equivalence matches every order, even at the
formerly unlabelled boundary points. -/
theorem BoundaryTransport.exists_semilinear
    (ht : BoundaryTransport e (fun i => (α i).val) (fun i => (β i).val) q p)
    (hpr : ∀ B : Divisor K F, IsPrincipal (Finsupp.domCongr e B) ↔ B.IsPrincipal)
    (hs : ∀ v, e v ∈ T ↔ v ∈ S) (hβ : ∀ i, (β i).val = e (α i).val)
    (hg : genusFF K F ≤ 1) (hr : 3 ≤ r)
    (hq : ∀ z, q z = 1 ↔ ∃ c : Kˣ, ∀ i, z i = c)
    (hp : ∀ z, p z = 1 ↔ ∃ c : Kˣ, ∀ i, z i = c)
    (hu : Function.Surjective q) (hv : Function.Surjective p) :
    ∃ (e' : Place K F ≃ Place K G) (σ : K ≃+* K) (ψ : F ≃+* G),
      (∀ v, v ∉ S → e' v = e v) ∧
      (∀ a, ψ (algebraMap K F a) = algebraMap K G (σ a)) ∧
      ∀ v f, (e' v).ord (ψ f) = v.ord f := by
  classical
  have hi : Function.Injective (fun i => (α i).val) := Subtype.val_injective.comp α.injective
  obtain ⟨τ, ρ, hτ, hρ⟩ :=
    BoundaryTransport.exists_scalar hq hp ht hpr hβ hr hi hg hu hv
  let e' := (τ.extendDomain α).trans e
  have ho (v) (h : v ∉ S) : e' v = e v :=
    congrArg e (τ.extendDomain_apply_not_subtype α h)
  have hb (i) : e' (α i).val = (β (τ i)).val :=
    (congrArg e (τ.extendDomain_apply_image α i)).trans (hβ _).symm
  have hs' (v) : e' v ∈ T ↔ v ∈ S := by
    by_cases h : v ∈ S
    · obtain ⟨i, hi⟩ := α.surjective ⟨v, h⟩
      have hb' := hb i
      rw [hi] at hb'
      exact iff_of_true (hb'.symm ▸ (β (τ i)).property) h
    rw [ho v h, hs]
  have hr' : 3 ≤ S.card := by
    have hc := Fintype.card_congr α
    rw [Fintype.card_fin, Fintype.card_coe] at hc
    exact hr.trans_eq hc
  have hpr' (B : Divisor K F) : IsPrincipal (Finsupp.domCongr e' B) ↔ B.IsPrincipal := by
    by_cases h : genusFF K F = 1
    · have he' : e' = e := by
        apply Equiv.ext
        intro v
        change e (τ.extendDomain α v) = e v
        rw [hτ h, Equiv.Perm.extendDomain_refl, Equiv.refl_apply]
      rw [he', hpr]
    have h₀ : genusFF K F = 0 := by omega
    have h₀' := (genusFF_eq_of_principal e hpr (α ⟨0, by omega⟩).val).symm.trans h₀
    rw [principal_iff_degree_of_genus_zero h₀', degree_domCongr,
      principal_iff_degree_of_genus_zero h₀]
  obtain ⟨σ, ψ, hc, hd⟩ :=
    (ht.ratios hs τ ρ hρ e' ho hb).exists_semilinear hpr' hs' hr'
  exact ⟨e', σ, ψ, ho, hc, hd⟩

end AlgebraicCurve.Modulus
