/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelGraphPersistence
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.CompletePencilSeparable
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.SemilinearGraphReconstruction

/-! # A single matched complete pencil on curves of genus at least two -/

public section

universe u

open AlgebraicCurve AlgebraicCurve.Divisor AnabelianGeometry.FunctionField

namespace AnabelianGeometry.FiniteField

variable {K F G : Type u} [Field K] [IsAlgClosed K]
  [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
  [Field G] [Algebra K G] [IsCurveOver K G] [Algebra.EssFiniteType K G]

/-- A principal-divisor comparison and cofinite matching of two complete pencils
recover a semilinear isomorphism preserving the orders at every prescribed place. -/
theorem exists_ringEquiv_of_matched_complete_pencils
    (hg : 2 ≤ genusFF K F) (e : Place K F ≃ Place K G)
    (he : ∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal)
    (σ : K ≃+* K) {D : Divisor K F} {E : Divisor K G} {x : F} {y : G}
    (hD : 0 ≤ D) (hℓ : ell D = 2) (hxD : x ∈ LSpace D) (hx : Transcendental K x)
    (hE : 0 ≤ E) (hℓ' : ell E = 2) (hyE : y ∈ LSpace E) (hy : Transcendental K y)
    (hv : CofiniteValueCorrespondence σ.toRingHom e x y) :
    ∃ ψ : F ≃+* G, (∀ a, ψ (algebraMap K F a) = algebraMap K G (σ a)) ∧
      ψ x = y ∧ ∀ P z, (e P).ord (ψ z) = P.ord z := by
  have hxf := IsCurveOver.finiteDimensional_adjoin_simple_of_transcendental_of_essFiniteType hx
  have hyf := IsCurveOver.finiteDimensional_adjoin_simple_of_transcendental_of_essFiniteType hy
  have hxs := isSeparable_of_complete_pencil hD hℓ hxD hx
  have hys := isSeparable_of_complete_pencil hE hℓ' hyE hy
  obtain ⟨M⟩ := nonempty_model_of_curve K F
  obtain ⟨p⟩ := M.nonempty_place
  have hg' := hg.trans (genusFF_eq_of_principal e he p).le
  exact exists_ringEquiv_of_graphPersistence e he hg'
    (fun _ _ _ _ _ v hgen hpr => graphPersistence_of_principal hgen v hpr)
    σ hx hxf hxs hy hyf hys hv

end AnabelianGeometry.FiniteField
