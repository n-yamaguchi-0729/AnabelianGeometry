/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.MaximalQuotients.SigmaFixedPrimeCharacters
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildGeometricCharacters

/-!
# Full Sigma conjugation and characters of an original quotient preimage

An original character that kills the actual projection kernel descends continuously. Full
Sigma conjugation downstairs therefore detects its upstairs conjugation action. The
coefficient prime only selects a test character; the original Sigma residual quotient is
unchanged.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.ProC

open ProCGroups

universe u v w

/-- Full Sigma-trivial conjugation in an actual quotient fixes every prime-power
character of the original preimage that kills the actual projection kernel. -/
theorem character_conj_eq_of_sigmaResidualAction_quotient
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (f : G →ₜ* H) (hf : Function.Surjective f)
    (sigma : Set ℕ) (N : Subgroup H) [N.Normal] (hN : IsClosed (N : Set H))
    (g : G)
    (hg : residualAbelianizationQuotientConjugation
      (FiniteGroupClass.sigmaGroup_fullFormation sigma) N hN (QuotientGroup.mk' N (f g)) = 1)
    (p : ℕ) (hp : p.Prime) (hpsigma : p ∈ sigma) (m : ℕ)
    {B : Type w} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]
    (χ : N.comap f.toMonoidHom →ₜ* B)
    (hkill : (ContinuousMonoidHom.restrictPreimage f N).toMonoidHom.ker ≤ χ.toMonoidHom.ker)
    (hpow : ∀ b : B, b ^ (p ^ m) = 1) (x : N.comap f.toMonoidHom) :
    χ (MulAut.conjNormal g x) = χ x := by
  let P := N.comap f.toMonoidHom
  have : CompactSpace P :=
    (hN.preimage f.continuous_toFun).isClosedEmbedding_subtypeVal.compactSpace
  let q := ContinuousMonoidHom.restrictPreimage f N
  obtain ⟨ψ, hψ⟩ := EtaleFundamentalGroups.Tame.exists_continuous_factor_of_surjective
    q (ContinuousMonoidHom.restrictPreimage_surjective f hf N) χ hkill
  have hq : q (MulAut.conjNormal g x) = MulAut.conjNormal (f g) (q x) := by
    apply Subtype.ext
    change f (g * x.val * g⁻¹) = f g * f x.val * (f g)⁻¹
    rw [map_mul, map_mul, map_inv]
  have hfix := character_conj_eq_of_sigmaResidualAbelianization_eq_one
    sigma N hN (f g) hg p hp hpsigma m ψ hpow (q x)
  have hvalues (y : P) : ψ (q y) = χ y := DFunLike.congr_fun hψ y
  rw [← hvalues, hq, hfix, hvalues]

end ProCGroups.ProC
