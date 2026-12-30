/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSemilocalNormalization

/-! # A multiplicative correspondence from one boundary normalization -/

public section

namespace AlgebraicCurve.Modulus

open Divisor

variable {K F G : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] [Field G] [Algebra K G] [IsCurveOver K G]
  {S : Set (Place K F)} {T : Set (Place K G)} {e : Place K F ≃ Place K G}
  {P : Place K F}

/-- Recover the groups of semilocal units by fixing one residual scalar.
Multiplication and bijectivity follow from uniqueness with fixed orders. -/
theorem exists_normalized_semilocal_equiv
    (hpr : ∀ B : Divisor K F, IsPrincipal (Finsupp.domCongr e B) ↔ B.IsPrincipal)
    (hs : ∀ v, e v ∈ T ↔ v ∈ S) (hp : P ∈ S) (ρ : K ≃* K) :
    ∃ φ : semilocalUnits S ≃* semilocalUnits T,
      (∀ v f, (e v).ord ((φ f).val : G) = v.ord (f.val : F)) ∧
      ∀ f a, P.HasValue (f.val : F) a → (e P).HasValue ((φ f).val : G) (ρ a) := by
  have hpr' (B : Divisor K G) : IsPrincipal (Finsupp.domCongr e.symm B) ↔ B.IsPrincipal := by
    obtain ⟨C, rfl⟩ := (Finsupp.domCongr e).surjective B
    rw [← Finsupp.domCongr_symm, AddEquiv.symm_apply_apply, hpr]
  have hs' (v) : e.symm v ∈ S ↔ v ∈ T := by rw [← hs, e.apply_symm_apply]
  have hp' := (hs P).mpr hp
  obtain ⟨φ, ho, hv⟩ := exists_normalized_semilocal_map hpr hs hp ρ
  obtain ⟨ψ, ho', hv'⟩ := exists_normalized_semilocal_map hpr' hs' hp' ρ.symm
  have hleft (f) : ψ (φ f) = f := by
    obtain ⟨a, ha, hn⟩ := exists_semilocal_value hp f
    have h := hv' _ _ (hv _ _ ha)
    rw [e.symm_apply_apply, ρ.symm_apply_apply] at h
    apply semilocal_eq_of_normalization hn h ha
    intro v
    have ho₁ := ho' (e v) (φ f)
    rw [e.symm_apply_apply, ho] at ho₁
    exact ho₁
  have hright (g) : φ (ψ g) = g := by
    obtain ⟨b, hb, hn⟩ := exists_semilocal_value hp' g
    have h := hv' _ _ hb
    rw [e.symm_apply_apply] at h
    have h' := hv _ _ h
    rw [ρ.apply_symm_apply] at h'
    apply semilocal_eq_of_normalization hn h' hb
    intro w
    obtain ⟨v, rfl⟩ := e.surjective w
    have ho₁ := ho' (e v) g
    rw [e.symm_apply_apply] at ho₁
    exact (ho v _).trans ho₁
  have hmul (f g) : φ (f * g) = φ f * φ g := by
    obtain ⟨a, ha, hna⟩ := exists_semilocal_value hp f
    obtain ⟨b, hb, hnb⟩ := exists_semilocal_value hp g
    have hv₁ := hv (f * g) _ (ha.mul hb)
    rw [map_mul] at hv₁
    apply semilocal_eq_of_normalization
      (mul_ne_zero ((map_ne_zero ρ).mpr hna) ((map_ne_zero ρ).mpr hnb))
      hv₁ ((hv _ _ ha).mul (hv _ _ hb))
    intro w
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [ho, Subgroup.coe_mul, Units.val_mul, Place.ord_mul _ f.val.ne_zero g.val.ne_zero,
      Subgroup.coe_mul, Units.val_mul, Place.ord_mul _ (φ f).val.ne_zero (φ g).val.ne_zero,
      ho, ho]
  exact ⟨⟨⟨φ, ψ, hleft, hright⟩, hmul⟩, ho, hv⟩

end AlgebraicCurve.Modulus
