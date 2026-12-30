/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCosetAlternative
public import Nyll.JacobianVarieties.Picard.Torsion.PicardFiniteTorsion

/-!
# Removing the sign on a compact Abel image

A pointwise ambiguity between a curve map and its hyperelliptic
conjugate is a single global choice. The two affine alternatives
have finite common kernel, even in characteristic two.
-/

public section

universe u

namespace AlgebraicCurve.Pic0

variable {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] [Algebra.EssFiniteType K F] {A : Type*} [AddCommGroup A]
  (p : Place K F)

local notation "x" => placeDifference p (IsCurveOver.deg_eq_one_of_isAlgClosed p)

/-- A pair of affine formulas with opposite injective linear parts
covering cofinitely many Abel points yields one identity on the full
Jacobian, with its constant term. -/
theorem eq_or_neg_of_cofinite_abel
    (φ ψ : Pic0 K F →+ A) (hi : Function.Injective ψ) (a b : A)
    (S : Set (Place K F)) (hs : S.Finite)
    (h : ∀ v ∉ S, φ (x v) = a + ψ (x v) ∨ φ (x v) = b - ψ (x v)) :
    φ = ψ ∧ a = 0 ∨ φ = -ψ ∧ b = 0 := by
  have : Finite (torsion K F 2) := finite_torsion_of_isAlgClosed 2 (by decide)
  have hk : Set.Finite {z : Pic0 K F | (φ - ψ) z = 0 ∧ (φ + ψ) z = 0} := by
    refine (Set.finite_range (fun t : torsion K F 2 => t.val)).subset ?_
    rintro z ⟨h₁, h₂⟩
    change φ z - ψ z = 0 at h₁
    change φ z + ψ z = 0 at h₂
    rw [sub_eq_zero.mp h₁] at h₂
    refine ⟨⟨z, mem_torsion.mpr ?_⟩, rfl⟩
    apply hi
    rw [map_zsmul, map_zero, natCast_zsmul, two_nsmul]
    exact h₂
  have halt (v : Place K F) (hv : v ∉ S) :
      (φ - ψ) (x v) = a ∨ (φ + ψ) (x v) = b := by
    change φ (x v) - ψ (x v) = a ∨ φ (x v) + ψ (x v) = b
    exact (h v hv).imp sub_eq_iff_eq_add.mpr eq_sub_iff_add_eq.mp
  rcases eq_zero_or_eq_zero_of_abel_alternative p (φ - ψ) (φ + ψ) a b hk S hs halt with
    ⟨e, ha⟩ | ⟨e, hb⟩
  · exact .inl ⟨sub_eq_zero.mp e, ha⟩
  · exact .inr ⟨eq_neg_of_add_eq_zero_left e, hb⟩

end AlgebraicCurve.Pic0
