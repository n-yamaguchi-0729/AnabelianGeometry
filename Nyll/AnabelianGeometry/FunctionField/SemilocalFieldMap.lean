/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FunctionField.SemilocalGeneratorValues
public import Nyll.AnabelianGeometry.FunctionField.SemilocalMinimalGeneration

/-!
# An original function-field map from semilocal minimal values

The actual semilocal comparison supplies cofinite values for every separating
minimal unit. These units generate the original function field. The shared
cofinite-value extension theorem constructs a ring homomorphism agreeing with
the original unit comparison on this family and with the derived constant
ring equivalence. Agreement on all semilocal units and surjectivity are not
claimed by this intermediate result.
-/

public section

open AlgebraicCurve

namespace AnabelianGeometry.FunctionField

variable {K F K₂ F₂ : Type*} [Field K] [Field F] [Algebra K F]
  [Field K₂] [Field F₂] [Algebra K₂ F₂]
  [IsCurveOver K F] [IsCurveOver K₂ F₂] [IsAlgClosed K] [IsAlgClosed K₂]
  [Algebra.EssFiniteType K F] [Algebra.EssFiniteType K₂ F₂]

/-- The original unit comparison gives a uniquely determined function-field
homomorphism preserving the derived constants and every separating minimal
semilocal unit, with cofinite value compatibility on the whole original field. -/
theorem existsUnique_fieldHom_of_semilocalMinimalValues
    (hC : ConstantsAreBase K F) (hC₂ : ConstantsAreBase K₂ F₂)
    (S : Finset (Place K F)) (S₂ : Finset (Place K₂ F₂))
    (hS : 3 ≤ S.card) (hS₂ : S₂.Nonempty)
    (e : semilocalUnits (S : Set (Place K F)) ≃*
      semilocalUnits (S₂ : Set (Place K₂ F₂)))
    (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F))
    (hunit : ∀ P ∈ S, ∀ u : semilocalUnits (S : Set (Place K F)),
      P.HasValue (u.val : F) 1 → (v P).HasValue ((e u).val : F₂) 1) :
    ∃! φ : F →+* F₂,
      (∀ a : K, φ (algebraMap K F a) =
        algebraMap K₂ F₂ (semilocalConstantRingEquiv hC hC₂ S S₂ hS hS₂ e v hord hunit a)) ∧
      (∀ u : semilocalUnits (S : Set (Place K F)),
        (u.val : F) ∈ semilocalMinimalGenerators (S : Set (Place K F)) →
          φ (u.val : F) = ((e u).val : F₂)) ∧
      ∀ f, CofiniteValueCorrespondence
        (semilocalConstantRingEquiv hC hC₂ S S₂ hS hS₂ e v hord hunit).toRingHom v f (φ f) := by
  classical
  obtain ⟨t, ht, hfd, _⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  obtain ⟨M⟩ := CurveModel.nonempty_of_perfectField K F ⟨t, ht, hfd⟩
  have : Infinite (Place K F) := CurveModel.infinite_place M
  let σ : K ≃+* K₂ := semilocalConstantRingEquiv hC hC₂ S S₂ hS hS₂ e v hord hunit
  have hvalues (f : F)
      (hf : f ∈ semilocalMinimalGenerators (S : Set (Place K F))) :
      ∃ g : F₂, CofiniteValueCorrespondence σ.toRingHom v f g := by
    obtain ⟨u, rfl, hminimal, P, hP, Q, hQ, a, b, hPu, hQu, hab⟩ := hf
    exact ⟨((e u).val : F₂), cofiniteValueCorrespondence_semilocalMinimalUnit
      hC hC₂ S S₂ hS hS₂ e v hord hunit u hminimal P Q hP hQ a b hab hPu hQu⟩
  obtain ⟨φ, hφ, hφunique⟩ := existsUnique_ringHom_of_adjoin_eq_top_of_cofinite_values
    σ.toRingHom v v.injective (semilocalMinimalGenerators (S : Set (Place K F)))
    (adjoin_semilocalMinimalGenerators_eq_top S (by omega)) hvalues
  refine ⟨φ, ⟨?_, ?_, hφ⟩, ?_⟩
  · intro a
    exact (hφ (algebraMap K F a)).unique_right v.injective
      (CofiniteValueCorrespondence.constant σ.toRingHom v a)
  · intro u hu
    obtain ⟨w, hw, hminimal, P, hP, Q, hQ, a, b, hPw, hQw, hab⟩ := hu
    have huw : u = w := Subtype.ext (Units.ext hw)
    subst w
    exact (hφ (u.val : F)).unique_right v.injective
      (cofiniteValueCorrespondence_semilocalMinimalUnit hC hC₂ S S₂ hS hS₂
        e v hord hunit u hminimal P Q hP hQ a b hab hPw hQw)
  · intro ψ hψ
    exact hφunique ψ hψ.2.2

end AnabelianGeometry.FunctionField
