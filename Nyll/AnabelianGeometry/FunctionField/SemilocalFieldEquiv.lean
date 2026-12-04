/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FunctionField.SemilocalFieldMap
public import Nyll.AlgebraicCurves.FunctionFields.Constants.SemilocalInverseComparison

/-!
# The inverse map on the original function fields

Weak approximation recovers the original boundary correspondence from all
orders on the actual unit groups. Forward principal-unit preservation then
gives the inverse comparison, whose constant map is the inverse of the original
one. Applying the already proved field-map construction in both directions
and reversing cofinite values proves the inverse identities. This supplies an
actual field equivalence before identification of its full place action.
-/

public section

open AlgebraicCurve

namespace AnabelianGeometry.FunctionField

variable {K F K₂ F₂ : Type*} [Field K] [Field F] [Algebra K F]
  [Field K₂] [Field F₂] [Algebra K₂ F₂]
  [IsCurveOver K F] [IsCurveOver K₂ F₂] [IsAlgClosed K] [IsAlgClosed K₂]
  [Algebra.EssFiniteType K F] [Algebra.EssFiniteType K₂ F₂]

/-- The same original semilocal comparison determines an actual equivalence
of the original function fields. Both inverse maps and the boundary
correspondence are proved internally; equality with the original comparison
is asserted here on separating minimal semilocal units. -/
theorem existsUnique_fieldEquiv_of_semilocalMinimalValues
    (hC : ConstantsAreBase K F) (hC₂ : ConstantsAreBase K₂ F₂)
    (S : Finset (Place K F)) (S₂ : Finset (Place K₂ F₂))
    (hS : 3 ≤ S.card) (hS₂ : S₂.Nonempty)
    (e : semilocalUnits (S : Set (Place K F)) ≃*
      semilocalUnits (S₂ : Set (Place K₂ F₂)))
    (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F))
    (hunit : ∀ P ∈ S, ∀ u : semilocalUnits (S : Set (Place K F)),
      P.HasValue (u.val : F) 1 → (v P).HasValue ((e u).val : F₂) 1) :
    ∃! Φ : F ≃+* F₂,
      (∀ a : K, Φ (algebraMap K F a) =
        algebraMap K₂ F₂ (semilocalConstantRingEquiv hC hC₂ S S₂ hS hS₂ e v hord hunit a)) ∧
      (∀ u : semilocalUnits (S : Set (Place K F)),
        (u.val : F) ∈ semilocalMinimalGenerators (S : Set (Place K F)) →
          Φ (u.val : F) = ((e u).val : F₂)) ∧
      ∀ f, CofiniteValueCorrespondence
        (semilocalConstantRingEquiv hC hC₂ S S₂ hS hS₂ e v hord hunit).toRingHom v f (Φ f) := by
  classical
  have hSnonempty : S.Nonempty := Finset.card_pos.mp (by omega : 0 < S.card)
  have hS₂card : 3 ≤ S₂.card := by
    rw [← boundary_card_eq_of_semilocalUnits_order S S₂ e v hord]
    exact hS
  have hordInv := semilocalUnits_order_symm
    (S : Set (Place K F)) (S₂ : Set (Place K₂ F₂)) e v hord
  have hunitInv (Q : Place K₂ F₂) (hQ : Q ∈ S₂)
      (u : semilocalUnits (S₂ : Set (Place K₂ F₂)))
      (hu : Q.HasValue (u.val : F₂) 1) :
      (v.symm Q).HasValue ((e.symm u).val : F) 1 := by
    have hP : v.symm Q ∈ S := by
      apply (mem_boundary_iff_mem_of_semilocalUnits_order S S₂ e v hord (v.symm Q)).mpr
      simpa only [Equiv.apply_symm_apply] using hQ
    have hRat : (v.symm Q).IsRational :=
      (v.symm Q).isRational_iff_deg_eq_one.mpr
        (IsCurveOver.deg_eq_one_of_isAlgClosed (v.symm Q))
    apply (hasValue_one_semilocalUnits_map_iff hC hC₂
      (S : Set (Place K F)) (S₂ : Set (Place K₂ F₂)) e v hord
      (v.symm Q) hP hRat (hunit (v.symm Q) hP) (e.symm u)).mpr
    simpa only [Equiv.apply_symm_apply, MulEquiv.apply_symm_apply] using hu
  let σ := semilocalConstantRingEquiv hC hC₂ S S₂ hS hS₂ e v hord hunit
  let τ := semilocalConstantRingEquiv hC₂ hC S₂ S hS₂card hSnonempty
    e.symm v.symm hordInv hunitInv
  have hτ : τ.toRingHom = σ.symm.toRingHom := by
    apply RingHom.ext
    intro a
    exact congrArg (fun μ : K₂ ≃* K => μ a)
      (semilocalConstantWithZeroEquiv_symm hC hC₂
        (S : Set (Place K F)) (S₂ : Set (Place K₂ F₂)) e v hord)
  obtain ⟨φ, hφ, -⟩ := existsUnique_fieldHom_of_semilocalMinimalValues
    hC hC₂ S S₂ hS hS₂ e v hord hunit
  obtain ⟨ψ, hψ, -⟩ := existsUnique_fieldHom_of_semilocalMinimalValues
    hC₂ hC S₂ S hS₂card hSnonempty e.symm v.symm hordInv hunitInv
  obtain ⟨t, ht, hfd, _⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  obtain ⟨M⟩ := CurveModel.nonempty_of_perfectField K F ⟨t, ht, hfd⟩
  have : Infinite (Place K F) := CurveModel.infinite_place M
  have : Infinite (Place K₂ F₂) := Infinite.of_injective v v.injective
  have hψvalues (g : F₂) :
      CofiniteValueCorrespondence σ.symm.toRingHom v.symm g (ψ g) := by
    have h : CofiniteValueCorrespondence τ.toRingHom v.symm g (ψ g) := hψ.2.2 g
    rw [hτ] at h
    exact h
  have hleft (f : F) : ψ (φ f) = f :=
    (hψvalues (φ f)).unique_right v.symm.injective
      (CofiniteValueCorrespondence.symm σ v (hφ.2.2 f))
  have hright (g : F₂) : φ (ψ g) = g := by
    have hreverse : CofiniteValueCorrespondence σ.toRingHom v (ψ g) g := by
      simpa only [RingEquiv.symm_symm, Equiv.symm_symm] using
        CofiniteValueCorrespondence.symm σ.symm v.symm (hψvalues g)
    exact (hφ.2.2 (ψ g)).unique_right v.injective hreverse
  let Φ : F ≃+* F₂ := RingEquiv.ofRingHom φ ψ (RingHom.ext hright) (RingHom.ext hleft)
  refine ⟨Φ, hφ, ?_⟩
  intro Ψ hΨ
  apply RingEquiv.ext
  intro f
  exact (hΨ.2.2 f).unique_right v.injective (hφ.2.2 f)

end AnabelianGeometry.FunctionField
