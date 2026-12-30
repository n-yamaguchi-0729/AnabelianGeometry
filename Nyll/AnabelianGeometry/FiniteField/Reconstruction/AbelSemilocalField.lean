/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSemilocalEquiv
public import Nyll.AnabelianGeometry.FunctionField.SemilocalFieldCompatibility

/-! # Semilinear reconstruction from boundary ratios -/

@[expose] public section

namespace AlgebraicCurve.Modulus

open Divisor AnabelianGeometry.FunctionField

variable {K F G : Type*} [Field K] [Field F] [Algebra K F] [Field G] [Algebra K G]

/-- Comparison of the values of two functions with corresponding orders
and no zero or pole on the respective boundaries. -/
def BoundaryRatios (e : Place K F ≃ Place K G) (S : Set (Place K F)) (T : Set (Place K G))
    (ρ : K ≃* K) : Prop :=
  ∀ (f : semilocalUnits S) (g : semilocalUnits T),
    (∀ v, (e v).ord (g.val : G) = v.ord (f.val : F)) →
    ∀ P ∈ S, ∀ Q ∈ S, ∀ a b c d : K, P.HasValue (f.val : F) a →
      Q.HasValue (f.val : F) b → (e P).HasValue (g.val : G) c →
        (e Q).HasValue (g.val : G) d → ρ (a / b) = c / d

variable [IsAlgClosed K] [IsCurveOver K F] [IsCurveOver K G]
  [Algebra.EssFiniteType K F] [Algebra.EssFiniteType K G]

/-- Three marks suffice. Normalization at one transports all the other
residues via their ratios, giving the required principal-unit comparison. -/
theorem BoundaryRatios.exists_semilinear
    {S : Finset (Place K F)} {T : Finset (Place K G)} {e : Place K F ≃ Place K G}
    {ρ : K ≃* K} (h : BoundaryRatios e (↑S) (↑T) ρ)
    (hpr : ∀ B : Divisor K F, IsPrincipal (Finsupp.domCongr e B) ↔ B.IsPrincipal)
    (hs : ∀ v, e v ∈ T ↔ v ∈ S) (hr : 3 ≤ S.card) :
    ∃ (σ : K ≃+* K) (ψ : F ≃+* G),
      (∀ a, ψ (algebraMap K F a) = algebraMap K G (σ a)) ∧
      ∀ v f, (e v).ord (ψ f) = v.ord f := by
  obtain ⟨Q, hQ⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hT : T.Nonempty := ⟨e Q, (hs Q).mpr hQ⟩
  have hs' (v) : e v ∈ (T : Set (Place K G)) ↔ v ∈ (S : Set (Place K F)) := hs v
  obtain ⟨φ, ho, hv⟩ := exists_normalized_semilocal_equiv hpr hs' hQ ρ
  have hu (P) (hp : P ∈ S) (f : semilocalUnits (S : Set (Place K F)))
      (hf : P.HasValue (f.val : F) 1) : (e P).HasValue ((φ f).val : G) 1 := by
    obtain ⟨b, hb, hn⟩ := exists_semilocal_value (S := (S : Set (Place K F))) hQ f
    obtain ⟨c, hc, -⟩ := exists_semilocal_value (S := (T : Set (Place K G))) ((hs P).mpr hp) (φ f)
    have he := h f (φ f) (fun v => ho v f) P hp Q hQ 1 b c _ hf hb hc (hv f b hb)
    rw [map_div₀, map_one] at he
    have h₁ : 1 = c := (div_left_inj₀ ((map_ne_zero ρ).mpr hn)).mp he
    rw [h₁]
    exact hc
  have hC := constantsAreBase_of_deg_eq_one Q (IsCurveOver.deg_eq_one_of_isAlgClosed Q)
  have hC' := constantsAreBase_of_deg_eq_one (e Q) (IsCurveOver.deg_eq_one_of_isAlgClosed (e Q))
  obtain ⟨ψ, ⟨hc, -, hord, -⟩, -⟩ :=
    existsUnique_fieldEquiv_of_semilocalUnits hC hC' S T hr hT φ e ho hu
  exact ⟨semilocalConstantRingEquiv hC hC' S T hr hT φ e ho hu, ψ, hc, hord⟩

end AlgebraicCurve.Modulus
