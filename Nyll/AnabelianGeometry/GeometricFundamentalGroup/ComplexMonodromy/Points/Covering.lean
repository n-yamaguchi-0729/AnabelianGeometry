/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Points.Action
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Points.Proper
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.FreeAction.Away
public import Mathlib.RingTheory.IsGaloisGroup.Defs

/-!
# A covering of the punctured complex plane

An integral Galois algebra over a polynomial ring gives a topological
cover on the étale locus. This follows from properness, conjugacy of
points and freeness, with no analytic comparison theorem.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Point

open Polynomial Topology Set

variable {K B : Type*} [Field K] [CommRing B] [Algebra K ℂ] [Algebra K B]
  [Algebra K[X] B] [IsScalarTower K K[X] B]
  [IsDomain B] [IsNoetherianRing B]
  (G : Type*) [Group G] [MulSemiringAction G B] [SMulCommClass G K B]
  [hG : IsGaloisGroup G K[X] B]

/-- An automorphism of the cover fixing a point over the étale locus
fixes every element of the algebra. -/
theorem stabilizer_eq_bot_of_etale_away (r : K[X])
    (het : (Localization.awayMap (algebraMap K[X] B) r).Etale)
    (x : Point K B) (hr : aeval x.parameter r ≠ 0) :
    MulAction.stabilizer G x = ⊥ := by
  have := hG.commutes
  apply bot_unique
  intro g hg
  have hg' : g • x = x := hg
  have hr' : x.hom.toRingHom (algebraMap K[X] B r) ≠ 0 := by
    rw [← RingHom.comp_apply, comp_algebraMap]
    exact hr
  have he : MulSemiringAction.toAlgHom K[X] B g⁻¹ = AlgHom.id K[X] B :=
    eq_of_point_eq_of_etale_away r het x.hom.toRingHom hr'
      (fun b => congrArg (fun y : Point K B => y.hom b) hg')
  apply Subgroup.mem_bot.mpr
  apply inv_eq_one.mp
  apply hG.faithful.eq_of_smul_eq_smul
  intro b
  rw [one_smul]
  exact DFunLike.congr_fun he b

include hG in
/-- The parameter map is a covering away from the roots of the
polynomial over whose localization the algebra is étale. -/
theorem isCoveringMapOn_parameter [Infinite K] [Finite G] [Algebra.IsIntegral K[X] B]
    (hi : Function.Injective (algebraMap K[X] B)) (r : K[X])
    (het : (Localization.awayMap (algebraMap K[X] B) r).Etale) :
    IsCoveringMapOn (parameter : Point K B → ℂ) {z | aeval z r = 0}ᶜ := by
  have := hG.commutes
  have := hG.isInvariant
  have : WeaklyLocallyCompactSpace (Point K B) := by
    constructor
    intro x
    obtain ⟨t, ht, hm⟩ := exists_compact_mem_nhds x.parameter
    exact ⟨_, isProperMap_parameter.isCompact_preimage ht, continuous_parameter.continuousAt hm⟩
  have ho : ∀ {x y : Point K B}, x.parameter = y.parameter ↔ x ∈ MulAction.orbit G y := by
    intro x y
    constructor
    · exact fun h => exists_smul_eq G y x h.symm
    rintro ⟨g, rfl⟩
    exact parameter_smul g y
  apply ((isQuotientMap_parameter hi).isCoveringMapOn_of_properlyDiscontinuousSMul ho).mono
  intro z hz
  obtain ⟨x, rfl⟩ := parameter_surjective hi z
  exact ⟨x, stabilizer_eq_bot_of_etale_away G r het x hz, rfl⟩

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Point
