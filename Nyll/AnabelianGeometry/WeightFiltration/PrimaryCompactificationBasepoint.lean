module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.GeometricPrimaryFunctoriality
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TwoPrimeSetArithmeticPrimary
public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberIsoKernel

/-! # The actual primary compactification kernel after changing the geometric point -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- Changing the geometric point by an actual fibre isomorphism transports
the primary compactification kernel of the same open immersion. -/
theorem primaryCompactificationKernel_map_eq_of_fiberIso
    {X C : Scheme.{u}} [IsIntegral X] [IsIntegral C]
    [IsNormalIntegral C] [IsLocallyNoetherian C]
    (j : X ⟶ C) [IsOpenImmersion j]
    {Ω Λ : Type u} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ X)
    (t : fiber x ≅ fiber y) (p : ℕ) [Fact p.Prime] :
    let A := TwoPrimeSet.primaryCongr p (continuousConjAut t)
    ((AbelianProPQuotient.map p (fundamentalGroupHom j x)).toMonoidHom.ker).map
      A.toMonoidHom = (AbelianProPQuotient.map p (fundamentalGroupHom j y)).toMonoidHom.ker := by
  intro A
  let f := fundamentalGroupHom j x
  let g := fundamentalGroupHom j y
  let Q := continuousConjAut t
  have hg₁ (v : π₁ᵉᵗ(x)) (hv : f v = 1) : g (Q v) = 1 :=
    autHomOfCompIso_conj_eq_one_of_eq_one (FiniteEtale.pullback j) t
      (pullbackFiberIso j x) (pullbackFiberIso j y) v hv
  have hg₂ (v : π₁ᵉᵗ(y)) (hv : g v = 1) : f (Q.symm v) = 1 :=
    autHomOfCompIso_conj_eq_one_of_eq_one (FiniteEtale.pullback j) t.symm
      (pullbackFiberIso j y) (pullbackFiberIso j x) v hv
  change ((AbelianProPQuotient.map p f).toMonoidHom.ker.map A.toMonoidHom) =
    (AbelianProPQuotient.map p g).toMonoidHom.ker
  rw [AbelianProPQuotient.ker_map_of_surjective p f
      (fundamentalGroupHom_surjective_of_isOpenImmersion j x),
    AbelianProPQuotient.ker_map_of_surjective p g
      (fundamentalGroupHom_surjective_of_isOpenImmersion j y)]
  ext v
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨Q a, hg₁ a ha, (TwoPrimeSet.primaryCongr_apply_mk p Q a).symm⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨AbelianProPQuotient.mk p (π₁ᵉᵗ(x)) (Q.symm a), ⟨Q.symm a, hg₂ a ha, rfl⟩, ?_⟩
    exact (TwoPrimeSet.primaryCongr_apply_mk p Q (Q.symm a)).trans
      (congrArg (AbelianProPQuotient.mk p (π₁ᵉᵗ(y))) (Q.apply_symm_apply a))

end AlgebraicGeometry.FiniteEtale
