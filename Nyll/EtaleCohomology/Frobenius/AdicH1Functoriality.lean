/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Frobenius.RationalAdic
public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1PullbackIdentity

/-!
# Functoriality of adic H¹

The finite-coefficient composition law passes to the original inverse limit
and its rational scalar extension. Commuting scheme squares therefore induce
commuting linear maps.

These lemmas concern actual cohomology and actual morphisms; they do not
assume a character comparison or a weight decomposition as additional data.
-/

@[expose] public section

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits EtaleFundamentalGroups.Cohomology

namespace EtaleCohomology.Classical

variable {X Y Z : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y] [ConnectedSpace Z]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
  (ℓ : ℕ) [Fact ℓ.Prime]

include ξ

/-- Identity pullback on the original integral H¹ inverse limit. -/
@[simp] theorem ellAdicH1Pullback_id : ellAdicCohomologyPullback ℓ (𝟙 X) 1 = LinearMap.id := by
  apply LinearMap.ext
  intro a
  apply ellAdicCohomology_ext X ℓ 1
  intro n
  exact constantFiniteH1Pullback_id ξ (ellPowerCoefficients ℓ n) (a.val n)

/-- Composition of original integral H¹ pullbacks, with no chosen comparison map. -/
theorem ellAdicH1Pullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    ellAdicCohomologyPullback ℓ (f ≫ g) 1 =
      (ellAdicCohomologyPullback ℓ f 1).comp (ellAdicCohomologyPullback ℓ g 1) := by
  apply LinearMap.ext
  intro a
  apply ellAdicCohomology_ext X ℓ 1
  intro n
  exact constantFiniteH1Pullback_comp f g ξ (ellPowerCoefficients ℓ n) (a.val n)

/-- Identity pullback on actual rational H¹. -/
@[simp] theorem rationalEllAdicH1Pullback_id :
    rationalEllAdicCohomologyPullback ℓ (𝟙 X) 1 = LinearMap.id := by
  change (ellAdicCohomologyPullback ℓ (𝟙 X) 1).baseChange ℚ_[ℓ] = LinearMap.id
  rw [ellAdicH1Pullback_id ξ ℓ]
  exact LinearMap.baseChange_id

/-- Composition on actual rational H¹ is scalar extension of integral composition. -/
theorem rationalEllAdicH1Pullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    rationalEllAdicCohomologyPullback ℓ (f ≫ g) 1 =
      (rationalEllAdicCohomologyPullback ℓ f 1).comp (rationalEllAdicCohomologyPullback ℓ g 1) := by
  change (ellAdicCohomologyPullback ℓ (f ≫ g) 1).baseChange ℚ_[ℓ] =
    ((ellAdicCohomologyPullback ℓ f 1).baseChange ℚ_[ℓ]).comp
      ((ellAdicCohomologyPullback ℓ g 1).baseChange ℚ_[ℓ])
  rw [ellAdicH1Pullback_comp ξ ℓ f g]
  exact LinearMap.baseChange_comp _ _

/-- Any commuting square of original endomorphisms induces the expected H¹ square. -/
theorem rationalEllAdicH1Pullback_square
    (f : X ⟶ Y) (a : X ⟶ X) (b : Y ⟶ Y) (h : a ≫ f = f ≫ b) :
    (rationalEllAdicCohomologyPullback ℓ a 1).comp (rationalEllAdicCohomologyPullback ℓ f 1) =
      (rationalEllAdicCohomologyPullback ℓ f 1).comp (rationalEllAdicCohomologyPullback ℓ b 1) := by
  rw [← rationalEllAdicH1Pullback_comp ξ ℓ a f, h,
    rationalEllAdicH1Pullback_comp ξ ℓ f b]

end EtaleCohomology.Classical

namespace AlgebraicGeometry.Scheme

variable (k L : Type u) [Field k] [Fintype k] [Field L] [Algebra k L]
  [Algebra.IsAlgebraic k L] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k L))
local notation "fX" => (X ↘ Spec (CommRingCat.of k))
local notation "fY" => (Y ↘ Spec (CommRingCat.of k))

/-- Frobenius commutes with the actual morphism after constant base change.
The two original projection equations characterize that morphism, so the lemma
also applies to either conventional presentation of the scheme pullback. -/
theorem constantBaseChangeFrobenius_naturality
    (f : X ⟶ Y) (fL : pullback fX b ⟶ pullback fY b)
    (hfst : fL ≫ pullback.fst fY b = pullback.fst fX b ≫ f)
    (hsnd : fL ≫ pullback.snd fY b = pullback.snd fX b) :
    constantBaseChangeFrobenius k L X ≫ fL =
      fL ≫ constantBaseChangeFrobenius k L Y := by
  apply pullback.hom_ext
  · calc
      _ = pullback.fst fX b ≫ X.finiteFieldFrobenius k ≫ f := by
        rw [Category.assoc, hfst, ← Category.assoc,
          constantBaseChangeFrobenius_fst, Category.assoc]
      _ = pullback.fst fX b ≫ f ≫ Y.finiteFieldFrobenius k := by
        rw [finiteFieldFrobenius_naturality X k Y f]
      _ = _ := by
        rw [Category.assoc, constantBaseChangeFrobenius_fst,
          ← Category.assoc fL, hfst, Category.assoc]
  · rw [Category.assoc, hsnd, constantBaseChangeFrobenius_snd,
      Category.assoc, constantBaseChangeFrobenius_snd, hsnd]

end AlgebraicGeometry.Scheme
