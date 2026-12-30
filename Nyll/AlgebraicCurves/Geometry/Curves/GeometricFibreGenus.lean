/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.ConnectedFibreRiemannRochGenus
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapDataLeIsUnit
public import Nyll.AlgebraicCurves.Models.Construction.OfSmoothProperCurve
public import Nyll.AlgebraicCurves.Models.Construction.CurveIsIntegral
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.CanonicalDivisorGenusRiemannRoch
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeFunctionField

/-!
# Function-field genus of geometric fibres

The connected-base Riemann–Roch genus computes the actual function-field
genus on every geometric fibre, in any characteristic. An auxiliary
section is used to construct a finite projection of the proper family.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicCurve NeronModelInfra

namespace AlgebraicGeometry.SmoothProperCurve

universe u

/-- A smooth proper family over a connected local base with a section
has the same function-field genus on all its geometric fibres. -/
theorem exists_genusFF_forall_geometricFibre_of_section
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [ConnectedSpace (PrimeSpectrum R)]
    {C : Scheme.{u}} (c : C ⟶ Spec (.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (.of R))) c) :
    ∃ g : ℕ, ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (s : Spec (.of K) ⟶ Spec (.of R))
      {D : Scheme.{u}} [IsIntegral D] (d : D ⟶ Spec (.of K))
      [IsProper d] [SmoothOfRelativeDimension 1 d]
      (e : D ≅ pullback c s), e.hom ≫ pullback.snd c s = d →
        let _ : Algebra K D.functionField := (baseToFunctionField d).toAlgebra
        genusFF K D.functionField = g := by
  obtain ⟨P, _, _⟩ := exists_finiteMapData_le_isUnit R c ε 0
  obtain ⟨g, hg⟩ := exists_genus_forall_geometricFibre_riemannRoch_imp_eq_of_connectedSpace
    R c ε P
  refine ⟨g, ?_⟩
  intro K hK hAlg s D hD d hd hdim e he a
  have : IsCurveOver K D.functionField :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one d (RingEquiv.refl _)
      (fun _ => rfl)
  have : Algebra.EssFiniteType K D.functionField := essFiniteType_functionField d
  obtain ⟨Kc, hKc⟩ := exists_canonicalDivisor_genusFF_riemannRoch K D.functionField
  exact hg K s D.functionField (CurveModel.ofSmoothProperCurve d) e he Kc _ hKc

end AlgebraicGeometry.SmoothProperCurve
