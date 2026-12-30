/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticPrimaryGeometricKernel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TwoPrimeSetArithmeticPrimary

/-! # Conjugation and markings on the actual arithmetic primary kernel -/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

open ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

universe u v

variable {P Q : Type u}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (p : ℕ) [Fact p.Prime] (π : P →ₜ* Γ) (ρ : Q →ₜ* Γ)
  [CompactSpace π.toMonoidHom.ker] [CompactSpace ρ.toMonoidHom.ker]

local notation "D" => π.toMonoidHom.ker
local notation "E" => ρ.toMonoidHom.ker
local notation "A" => ArithmeticPrimaryQuotient p D
local notation "B" => ArithmeticPrimaryQuotient p E
local notation "a" => arithmeticPrimaryProjection p π
local notation "b" => arithmeticPrimaryProjection p ρ
local notation "K" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom a)
local notation "L" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom b)
local notation "I" => arithmeticPrimaryGeometricKernelEquiv p π
local notation "J" => arithmeticPrimaryGeometricKernelEquiv p ρ

/-- The identified geometric kernel sees actual conjugation by the image
of every original arithmetic lift. -/
theorem arithmeticPrimaryGeometricKernelEquiv_conjugation (g : P)
    (x : AbelianProPQuotient p D) :
    I (primaryConjugation p D g x) =
      Subgroup.conjNormalContinuousMulEquiv K (arithmeticPrimaryMk p D g) (I x) := by
  obtain ⟨x, rfl⟩ := AbelianProPQuotient.surjective_mk p D x
  rw [primaryConjugation_apply_mk, arithmeticPrimaryGeometricKernelEquiv_apply_mk,
    arithmeticPrimaryGeometricKernelEquiv_apply_mk]
  apply Subtype.ext
  change arithmeticPrimaryMk p D (g * x.val * g⁻¹) =
    arithmeticPrimaryMk p D g * arithmeticPrimaryMk p D x.val * (arithmeticPrimaryMk p D g)⁻¹
  rw [map_mul, map_mul, map_inv]

/-- A marked comparison on the arithmetic primary groups induces the
comparison on the full geometric primary abelianizations. -/
def arithmeticPrimaryGeometricCongr (e : A ≃ₜ* B) (he : ∀ x : A, b (e x) = a x) :
    AbelianProPQuotient p D ≃ₜ* AbelianProPQuotient p E := by
  let e₀ : K ≃ₜ* L := kernelContinuousMulEquiv e (a).toMonoidHom (b).toMonoidHom he
  exact (I).trans (e₀.trans (J).symm)

/-- The comparison on the geometric groups intertwines conjugation by
any two original arithmetic elements representing the paired classes. -/
theorem arithmeticPrimaryGeometricCongr_conjugation
    (e : A ≃ₜ* B) (he : ∀ x : A, b (e x) = a x) (g : P) (w : Q)
    (hgw : e (arithmeticPrimaryMk p D g) = arithmeticPrimaryMk p E w)
    (x : AbelianProPQuotient p D) :
    arithmeticPrimaryGeometricCongr p π ρ e he (primaryConjugation p D g x) =
      primaryConjugation p E w (arithmeticPrimaryGeometricCongr p π ρ e he x) := by
  let F := arithmeticPrimaryGeometricCongr p π ρ e he
  let e₀ : K ≃ₜ* L := kernelContinuousMulEquiv e (a).toMonoidHom (b).toMonoidHom he
  have hF (z : AbelianProPQuotient p D) : J (F z) = e₀ (I z) :=
    (J).apply_symm_apply _
  apply (J).injective
  change J (F (primaryConjugation p D g x)) = J (primaryConjugation p E w (F x))
  rw [hF, arithmeticPrimaryGeometricKernelEquiv_conjugation,
    arithmeticPrimaryGeometricKernelEquiv_conjugation, hF]
  apply Subtype.ext
  change e (arithmeticPrimaryMk p D g * (I x).val * (arithmeticPrimaryMk p D g)⁻¹) =
    arithmeticPrimaryMk p E w * e (I x).val * (arithmeticPrimaryMk p E w)⁻¹
  rw [map_mul, map_mul, map_inv, hgw]

/-- A representative of either source arithmetic element has a matching
target lift with the same original Galois label and geometric primary action. -/
theorem arithmeticPrimaryGeometricCongr_exists_lift
    (e : A ≃ₜ* B) (he : ∀ x : A, b (e x) = a x) (g : P) :
    ∃ w : Q, ρ w = π g ∧ ∀ x : AbelianProPQuotient p D,
      arithmeticPrimaryGeometricCongr p π ρ e he (primaryConjugation p D g x) =
        primaryConjugation p E w (arithmeticPrimaryGeometricCongr p π ρ e he x) := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk'_surjective (arithmeticPrimaryKernel p E)
    (e (arithmeticPrimaryMk p D g))
  have h : e (arithmeticPrimaryMk p D g) = arithmeticPrimaryMk p E w := hw.symm
  refine ⟨w, ?_, fun x => arithmeticPrimaryGeometricCongr_conjugation p π ρ e he g w h x⟩
  exact (congrArg b h.symm).trans (he (arithmeticPrimaryMk p D g))

end ProCGroups.Abelian
