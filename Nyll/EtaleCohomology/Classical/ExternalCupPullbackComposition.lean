/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.Adic
public import Nyll.EtaleCohomology.Classical.AdicPullback
public import Nyll.EtaleCohomology.Classical.EndomorphismPullbackComposition
public import Nyll.EtaleCohomology.Classical.RationalAdic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Composition of pullbacks needed for external cup

The actual base-change comparison and the constant-sheaf adjunction units
give composition for maps between different schemes. Ext functoriality
then proves composition on the original abelian cohomology. The same
original maps compose at every finite level, on the integral inverse
limits, and on the original rational scalar extensions.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian

namespace EtaleCohomology

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

namespace Classical

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Original finite-level pullback composes for arbitrary scheme maps. -/
theorem finiteLevelCohomologyPullback_comp (n i : ℕ) :
    finiteLevelCohomologyPullback ℓ (f ≫ g) n i =
      (finiteLevelCohomologyPullback ℓ f n i).comp
        (finiteLevelCohomologyPullback ℓ g n i) := by
  apply LinearMap.ext
  intro x
  exact etaleAbelianConstantCohomologyPullbackMap_comp f g (ellPowerCoefficients ℓ n) i x

/-- Original integral pullback composes on the existing inverse limits
for arbitrary scheme maps. -/
theorem ellAdicCohomologyPullback_comp (i : ℕ) :
    ellAdicCohomologyPullback ℓ (f ≫ g) i =
      (ellAdicCohomologyPullback ℓ f i).comp (ellAdicCohomologyPullback ℓ g i) := by
  apply LinearMap.ext
  intro x
  apply ellAdicCohomology_ext X ℓ i
  intro n
  exact LinearMap.congr_fun (finiteLevelCohomologyPullback_comp f g ℓ n i) (x.val n)

/-- Original rational pullback composes for arbitrary scheme maps on the
existing rational scalar extensions. -/
theorem rationalEllAdicCohomologyPullback_comp (i : ℕ) :
    rationalEllAdicCohomologyPullback ℓ (f ≫ g) i =
      (rationalEllAdicCohomologyPullback ℓ f i).comp
        (rationalEllAdicCohomologyPullback ℓ g i) := by
  change (ellAdicCohomologyPullback ℓ (f ≫ g) i).baseChange ℚ_[ℓ] =
    ((ellAdicCohomologyPullback ℓ f i).baseChange ℚ_[ℓ]).comp
      ((ellAdicCohomologyPullback ℓ g i).baseChange ℚ_[ℓ])
  rw [ellAdicCohomologyPullback_comp]
  exact LinearMap.baseChange_comp (A := ℚ_[ℓ])
    (ellAdicCohomologyPullback ℓ g i) (ellAdicCohomologyPullback ℓ f i)

end Classical

end EtaleCohomology
