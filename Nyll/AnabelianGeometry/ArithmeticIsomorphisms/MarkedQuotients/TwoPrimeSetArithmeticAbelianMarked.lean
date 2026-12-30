module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TwoPrimeSetArithmeticAbelian

/-! # Marked transport on the intrinsic abelian geometric quotient -/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

universe u v

variable (sigma sigma' : Set ℕ)

local instance markedKernelTransport_compactSpace
    {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] (π : P →ₜ* Γ)
    [CompactSpace π.toMonoidHom.ker] :
    CompactSpace (arithmeticProjection sigma sigma' π).toMonoidHom.ker :=
  Function.Surjective.compactSpace
    (geometricKernelMap sigma sigma' π).continuous_toFun
    (geometricKernelMap_surjective sigma sigma' π)

section MarkedTransport

variable {P P' : Type u}
  [Group P] [Group P'] [TopologicalSpace P] [TopologicalSpace P']
  [IsTopologicalGroup P] [IsTopologicalGroup P'] [T2Space P] [T2Space P']
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) (π' : P' →ₜ* Γ)
  [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]

local notation "D" => π.toMonoidHom.ker
local notation "D'" => π'.toMonoidHom.ker
local notation "Q" => ArithmeticQuotient sigma sigma' π.toMonoidHom.ker
local notation "Q'" => ArithmeticQuotient sigma sigma' π'.toMonoidHom.ker
local notation "E" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (arithmeticProjection sigma sigma' π))
local notation "E'" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (arithmeticProjection sigma sigma' π'))
local notation "q" => arithmeticMk sigma sigma' π.toMonoidHom.ker
local notation "q'" => arithmeticMk sigma sigma' π'.toMonoidHom.ker

variable (e : ArithmeticQuotient sigma sigma' π.toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma sigma' π'.toMonoidHom.ker)
    (he : ∀ g, arithmeticProjection sigma sigma' π' (e g) = arithmeticProjection sigma sigma' π g)

local notation "F" => kernelContinuousMulEquiv e
  (ContinuousMonoidHom.toMonoidHom (arithmeticProjection sigma sigma' π))
  (ContinuousMonoidHom.toMonoidHom (arithmeticProjection sigma sigma' π')) he

include he in
/-- An arithmetic isomorphism preserving the marking maps the geometric kernel onto the
target kernel. -/
theorem markedKernel_map_eq : Subgroup.map e.toMulEquiv.toMonoidHom E = E' := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change arithmeticProjection sigma sigma' π' (e x) = 1
    exact (he x).trans hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    change arithmeticProjection sigma sigma' π (e.symm y) = 1
    rw [← he (e.symm y), e.apply_symm_apply]
    exact hy

/-- A mixed arithmetic isomorphism over the marking induces the first
arithmetic isomorphism between the actual intrinsic quotients. -/
def arithmeticAbelianEquivOfMarked :
    ArithmeticAbelianQuotient sigma sigma' π ≃ₜ* ArithmeticAbelianQuotient sigma sigma' π' :=
  arithmeticFirstCongr E E' e (markedKernel_map_eq sigma sigma' π π' e he)

/-- The first arithmetic comparison applies the given mixed isomorphism to representatives. -/
@[simp] theorem arithmeticAbelianEquivOfMarked_apply_firstMk (b : Q) :
    arithmeticAbelianEquivOfMarked sigma sigma' π π' e he
        (arithmeticAbelianFirstMk sigma sigma' π b) =
      arithmeticAbelianFirstMk sigma sigma' π' (e b) := rfl

/-- The first arithmetic comparison preserves the original marking. -/
theorem arithmeticAbelianEquivOfMarked_over_base (b : ArithmeticAbelianQuotient sigma sigma' π) :
    arithmeticAbelianProjection sigma sigma' π'
        (arithmeticAbelianEquivOfMarked sigma sigma' π π' e he b) =
      arithmeticAbelianProjection sigma sigma' π b := by
  obtain ⟨g, rfl⟩ := arithmeticAbelianFirstMk_surjective sigma sigma' π b
  simpa only [arithmeticAbelianEquivOfMarked_apply_firstMk,
    arithmeticAbelianProjection_apply_firstMk] using he g

include he in
private theorem markedAbelianCongr_conjugation
    (b : Q) (a : TopologicalAbelianization E) :
    TopologicalAbelianization.congr F (conjugationTopologicalAbelianizationContinuousAut E b a) =
      conjugationTopologicalAbelianizationContinuousAut E' (e b)
        (TopologicalAbelianization.congr F a) := by
  obtain ⟨d, rfl⟩ := TopologicalAbelianization.surjective_mk E a
  change TopologicalAbelianization.mk E' (F (Subgroup.conjNormalContinuousMulEquiv E b d)) =
    TopologicalAbelianization.mk E' (Subgroup.conjNormalContinuousMulEquiv E' (e b) (F d))
  apply congrArg (TopologicalAbelianization.mk E')
  apply Subtype.ext
  change e (b * d.val * b⁻¹) = e b * e d.val * (e b)⁻¹
  rw [map_mul, map_mul, map_inv]

variable [TotallyDisconnectedSpace P] [TotallyDisconnectedSpace P']

/-- A specified isomorphism over the original arithmetic marking induces
the isomorphism on full abelian geometric pro-`sigma'` groups. -/
def abelianGeometricEquivOfMarked :
    AbelianProSigmaQuotient sigma' D ≃ₜ* AbelianProSigmaQuotient sigma' D' :=
  (abelianGeometricKernelEquiv sigma sigma' π).trans
    ((TopologicalAbelianization.congr F).trans (abelianGeometricKernelEquiv sigma sigma' π').symm)

/-- The full abelian comparison intertwines conjugation by corresponding lifts. -/
theorem abelianGeometricEquivOfMarked_conjugation
    (g : P) (g' : P') (hg : e (q g) = q' g') (a : AbelianProSigmaQuotient sigma' D) :
    abelianGeometricEquivOfMarked sigma sigma' π π' e he (abelianConjugation sigma' D g a) =
      abelianConjugation sigma' D' g' (abelianGeometricEquivOfMarked sigma sigma' π π' e he a) := by
  have happly (x : AbelianProSigmaQuotient sigma' D) :
      abelianGeometricKernelEquiv sigma sigma' π'
          (abelianGeometricEquivOfMarked sigma sigma' π π' e he x) =
        TopologicalAbelianization.congr F (abelianGeometricKernelEquiv sigma sigma' π x) :=
    (abelianGeometricKernelEquiv sigma sigma' π').apply_symm_apply _
  apply (abelianGeometricKernelEquiv sigma sigma' π').injective
  rw [happly, abelianGeometricKernelEquiv_conjugation sigma sigma' π g a,
    abelianGeometricKernelEquiv_conjugation sigma sigma' π' g', happly,
    markedAbelianCongr_conjugation sigma sigma' π π' e he, hg]

/-- The induced comparison is equivariant for the original arithmetic labels,
independently of the chosen lifts in the two groups. -/
theorem abelianGeometricEquivOfMarked_conjugation_of_projection_eq
    (g : P) (g' : P') (hg : π g = π' g') (a : AbelianProSigmaQuotient sigma' D) :
    abelianGeometricEquivOfMarked sigma sigma' π π' e he (abelianConjugation sigma' D g a) =
      abelianConjugation sigma' D' g' (abelianGeometricEquivOfMarked sigma sigma' π π' e he a) := by
  obtain ⟨h, hh⟩ := arithmeticMk_surjective sigma sigma' D' (e (q g))
  have hmark : π' h = π' g' := by
    rw [← arithmeticProjection_apply_mk sigma sigma' π' h, hh, he,
      arithmeticProjection_apply_mk sigma sigma' π g, hg]
  exact (abelianGeometricEquivOfMarked_conjugation sigma sigma' π π' e he g h hh.symm a).trans
    (abelianConjugation_eq_of_projection_eq sigma' π' hmark _)

end MarkedTransport

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet
