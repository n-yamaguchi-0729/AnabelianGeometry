/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Diamond.Parameters
public import Nyll.GaloisCohomology.HilbertianFields.Galois.ConstantDescent
public import Nyll.GaloisCohomology.HilbertianFields.RationalDescent.Separable

/-!
# Separating the distinguished family from its translates

The auxiliary field contains the other evaluations. We can adjoin algebraic
elements to that field without creating a dependency among the distinguished
coordinates. Relative separable closedness then descends the solution.
-/

@[expose] public section

namespace HilbertianFields.Diamond

open IntermediateField Filter

variable {K Ω E ι I : Type*} [Field K] [Field Ω] [Field E]
  [Algebra K Ω] [Algebra K E] [Algebra Ω E] [IsScalarTower K Ω E]

/-- An intermediate field contains the elements generated over a smaller
intermediate field by any subset it contains. -/
theorem mem_of_adjoin_mem {A B : IntermediateField K E} {s : Set E}
    (hA : A ≤ B) (hs : s ⊆ B) {z : E} (hz : z ∈ adjoin A s) : z ∈ B := by
  change z ∈ (adjoin A s).restrictScalars K at hz
  rw [restrictScalars_adjoin_eq_sup] at hz
  exact sup_le hA (adjoin_le_iff.mpr hs) hz

/-- If the conjugate parameters belong to an auxiliary field then the
conjugate solution belongs to its relative separable closure. -/
theorem translate_mem_separableClosure {M : Type*} [Field M] [Algebra K M] [Algebra.IsSeparable K M]
    [Algebra M E] [IsScalarTower K M E]
    (L : IntermediateField Ω E) (σ : Gal(E/K)) {y : ι → E}
    (hy : ∀ j, σ (y j) ∈ L)
    {b : E} (hb : IsSeparable (adjoin M (Set.range y)) b) : σ b ∈ separableClosure L E := by
  apply mem_separableClosure_iff.mpr
  exact isSeparable_of_parameters (M := M) (L.restrictScalars K) σ
    (fun j => (separableClosure (L.restrictScalars K) E).algebraMap_mem
      (⟨_, hy j⟩ : L.restrictScalars K)) hb

/-- Rational-function descent from a separably enlarged complement in an
ultrapower. -/
theorem mem_adjoin_of_complement [Infinite Ω] {D : Ultrafilter I}
    (L : IntermediateField Ω (Germ D.toFilter Ω)) {y : ι → Germ D.toFilter Ω}
    (hi : AlgebraicIndependent L y) {b : Germ D.toFilter Ω}
    (hm : b ∈ (separableClosure L (Germ D.toFilter Ω)).restrictScalars Ω ⊔ adjoin Ω (Set.range y))
    (hs : IsSeparable (adjoin Ω (Set.range y)) b) :
    b ∈ adjoin Ω (Set.range y) := by
  let S := separableClosure L (Germ D.toFilter Ω)
  let T := S.restrictScalars Ω
  have ht : AlgebraicIndependent T y := hi.extendScalars S
  refine mem_adjoin_of_isSeparable T ?_ ht hm hs
  intro z hz
  have hz' : IsSeparable Ω (z : Germ D.toFilter Ω) := hz.map T.val T.val.injective
  obtain ⟨c, hc⟩ := mem_bot.mp (mem_bot_of_isAlgebraic_germ hz'.isIntegral.isAlgebraic)
  exact mem_bot.mpr ⟨c, Subtype.ext hc⟩

end HilbertianFields.Diamond
