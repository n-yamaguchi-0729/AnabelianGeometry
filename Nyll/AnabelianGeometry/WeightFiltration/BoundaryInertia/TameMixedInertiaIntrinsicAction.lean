module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TwoPrimeSetAbelianCoverSections

/-! # The marked Galois action on the intrinsic geometric abelian group -/

@[expose] public section

noncomputable section

open scoped IsMulCommutative

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

universe u v

section QuotientAction

variable {B Γ : Type*} [Group B] [Group Γ] (p : B →* Γ)
  (hp : Function.Surjective p) [IsMulCommutative p.ker]

/-- Conjugation on a commutative kernel descends to the quotient by that kernel. -/
def kernelQuotientConjugation : B ⧸ p.ker →* MulAut p.ker :=
  QuotientGroup.lift p.ker (MulAut.conjNormal (H := p.ker)) (by
    intro b hb
    apply MulEquiv.ext
    intro x
    let z : p.ker := ⟨b, hb⟩
    have h : z * x * z⁻¹ = x := by rw [mul_comm z x, mul_assoc, mul_inv_cancel, mul_one]
    exact Subtype.ext (congrArg Subtype.val h))

/-- A surjective arithmetic marking transports quotient conjugation to its target. -/
def kernelMarkedConjugation : Γ →* MulAut p.ker :=
  (kernelQuotientConjugation p).comp
    (QuotientGroup.quotientKerEquivOfSurjective p hp).symm.toMonoidHom

private theorem kernelMarkedConjugation_apply (b : B) :
    kernelMarkedConjugation p hp (p b) = MulAut.conjNormal b := by
  let E := QuotientGroup.quotientKerEquivOfSurjective p hp
  have he : E (QuotientGroup.mk' p.ker b) = p b := rfl
  change kernelQuotientConjugation p (E.symm (p b)) = MulAut.conjNormal b
  rw [← he, E.symm_apply_apply]
  rfl

end QuotientAction

variable (sigma sigma' : Set ℕ)
  {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [TotallyDisconnectedSpace P] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker] (hπ : Function.Surjective π)

local notation "B" => ArithmeticAbelianQuotient sigma sigma' π
local notation "p" => arithmeticAbelianProjection sigma sigma' π
local notation "A" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom p)

include hπ in
omit [TotallyDisconnectedSpace P] in
/-- The first arithmetic projection remains surjective under a surjective marking. -/
theorem firstArithmeticProjection_surjective : Function.Surjective p := by
  intro γ
  obtain ⟨g, rfl⟩ := hπ γ
  exact ⟨arithmeticAbelianMk sigma sigma' π g,
    arithmeticAbelianProjection_apply_mk sigma sigma' π g⟩

/-- The first geometric kernel is commutative. -/
theorem firstGeometric_isMulCommutative : IsMulCommutative A := by
  let E := arithmeticAbelianGeometricEquiv sigma sigma' π
  apply IsMulCommutative.of_comm
  intro x y
  apply E.symm.injective
  rw [map_mul, map_mul, mul_comm]

/-- An element of the original arithmetic marking acts on the first
geometric kernel by conjugation by any lift in the intrinsic quotient. -/
def abelianFirstGaloisConjugation : Γ →* MulAut A := by
  let : IsMulCommutative A := firstGeometric_isMulCommutative sigma sigma' π
  exact kernelMarkedConjugation (ContinuousMonoidHom.toMonoidHom p)
    (firstArithmeticProjection_surjective sigma sigma' π hπ)

theorem abelianFirstGaloisConjugation_apply_lift (b : B) :
    abelianFirstGaloisConjugation sigma sigma' π hπ (p b) = MulAut.conjNormal b := by
  let : IsMulCommutative A := firstGeometric_isMulCommutative sigma sigma' π
  unfold abelianFirstGaloisConjugation
  exact kernelMarkedConjugation_apply _ _ b

/-- On an original arithmetic representative, the marked action is the
original conjugation on the full abelian pro-`sigma'` group. -/
theorem abelianFirstGaloisConjugation_arithmeticAbelianGeometricEquiv
    (g : P) (a : AbelianProSigmaQuotient sigma' π.toMonoidHom.ker) :
    abelianFirstGaloisConjugation sigma sigma' π hπ (π g)
        (arithmeticAbelianGeometricEquiv sigma sigma' π a) =
      arithmeticAbelianGeometricEquiv sigma sigma' π
        (abelianConjugation sigma' π.toMonoidHom.ker g a) := by
  rw [← arithmeticAbelianProjection_apply_mk sigma sigma' π g,
    abelianFirstGaloisConjugation_apply_lift]
  exact (arithmeticAbelianGeometricEquiv_conjugation sigma sigma' π g a).symm

variable {P' : Type u} [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P'] [T2Space P']
  (π' : P' →ₜ* Γ) [CompactSpace π'.toMonoidHom.ker] [TotallyDisconnectedSpace P']
  (hπ' : Function.Surjective π')
  (e : ArithmeticQuotient sigma sigma' π.toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma sigma' π'.toMonoidHom.ker)
  (he : ∀ g, arithmeticProjection sigma sigma' π' (e g) = arithmeticProjection sigma sigma' π g)

/-- The marked mixed isomorphism preserves the actual Galois conjugation
actions on the two intrinsic first geometric kernels. -/
theorem abelianFirstGeometricEquivOfMarked_galoisConjugation (γ : Γ) (a : A) :
    let E := abelianFirstGeometricEquivOfMarked sigma sigma' π π' e he
    E (abelianFirstGaloisConjugation sigma sigma' π hπ γ a) =
      abelianFirstGaloisConjugation sigma sigma' π' hπ' γ (E a) := by
  intro E
  obtain ⟨b, rfl⟩ := firstArithmeticProjection_surjective sigma sigma' π hπ γ
  let eB := arithmeticAbelianEquivOfMarked sigma sigma' π π' e he
  have hlabel : arithmeticAbelianProjection sigma sigma' π' (eB b) = p b :=
    arithmeticAbelianEquivOfMarked_over_base sigma sigma' π π' e he b
  have hsrc := abelianFirstGaloisConjugation_apply_lift sigma sigma' π hπ b
  have htgt := abelianFirstGaloisConjugation_apply_lift sigma sigma' π' hπ' (eB b)
  rw [hlabel] at htgt
  rw [hsrc, htgt]
  apply Subtype.ext
  change eB (b * a.val * b⁻¹) = eB b * eB a.val * (eB b)⁻¹
  rw [map_mul, map_mul, map_inv]

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet
