/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveProPCharacters
public import Nyll.AlgebraicCurves.Models.Construction.SmoothOpenCompactification
public import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenNormalFundamentalGroup
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.ProPKernel

/-!
# Prime characters of the fundamental group of any smooth curve

For an invertible prime, compactification and the geometric character
count give finiteness without any presentation of the fundamental group.
The same applies to every open normal subgroup via its pointed cover.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open ProCGroups ProCGroups.Abelian ProCGroups.ProC

variable {K Ω : Type} [Field K] [IsAlgClosed K] [Field Ω] [IsSepClosed Ω]
  {X : Scheme} [ConnectedSpace X] (f : X ⟶ Spec (.of K))
  [SmoothOfRelativeDimension 1 f] [IsSeparated f] [QuasiCompact f]
  (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K)) (xi : Spec (.of Ω) ⟶ X)

include f hp

/-- A smooth connected curve of finite type has only finitely many
continuous prime characters when the prime is invertible on the curve. -/
theorem finite_primeCharacters_of_smoothCurve :
    Finite (Aut (fiber xi) →ₜ* Multiplicative (ZMod p)) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsIntegral X := isIntegral_of_smooth_of_preconnectedSpace f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let : Algebra K X.functionField := (baseToFunctionField f).toAlgebra
  obtain ⟨M, j, hj, _⟩ := exists_curveModel_openImmersion_of_smooth_curve K f
  have h := natCard_abelianProP_curve_characters M j p hp xi 1
  have hfin : Finite (AbelianProPQuotient p (Aut (fiber xi)) →ₜ*
      Multiplicative (ZMod (p ^ 1))) :=
    Nat.finite_of_card_ne_zero (by
      rw [h]
      exact pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  suffices Finite (Aut (fiber xi) →ₜ* Multiplicative (ZMod (p ^ 1))) by
    rwa [pow_one] at this
  apply Finite.of_surjective (fun χ : AbelianProPQuotient p (Aut (fiber xi)) →ₜ*
    Multiplicative (ZMod (p ^ 1)) => χ.comp (AbelianProPQuotient.mk p _))
  exact fun χ => ⟨AbelianProPQuotient.liftPrimePowerCharacter p 1 χ, rfl⟩

/-- The same finiteness holds on all open normal subgroups, including
in positive characteristic. -/
theorem finite_primeCharacters_openNormal_of_smoothCurve
    (U : OpenNormalSubgroup (Aut (fiber xi))) :
    Finite (U →ₜ* Multiplicative (ZMod p)) := by
  obtain ⟨W, hW, xiW, _, e, _⟩ :=
    exists_galoisCover_lift_fundamentalGroup_equiv_openNormal_compatible xi U
  have : ConnectedSpace W.left := connectedSpace_left_of_isConnected W
  have : IsFiniteEtale W.hom := W.prop
  have : SmoothOfRelativeDimension 1 (W.hom ≫ f) := smoothOfRelativeDimension_comp 0 1 W.hom f
  have := finite_primeCharacters_of_smoothCurve (X := W.left) (W.hom ≫ f) p hp xiW
  exact HilbertianFields.finite_characters_of_surjective p e.toContinuousMonoidHom e.surjective

end AnabelianGeometry.GeometricFundamentalGroup
