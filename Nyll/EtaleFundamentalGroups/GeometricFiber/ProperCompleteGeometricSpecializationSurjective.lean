/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperCompleteGeometricSpecialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.StrictHenselianProperFiberSurjective

/-! # Surjectivity of actual proper specialization over a strict local base -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- For a smooth proper family with geometrically connected fibres, the
original proper specialization homomorphism is surjective. -/
theorem properCompleteGeometricSpecializationHom_surjective
    (R : Type u) [CommRing R] [HenselianLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsSepClosed (IsLocalRing.ResidueField R)]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f] [Smooth f] [GeometricallyConnected f]
    {k K Ωη Ωs : Type u} [Field k] [IsSepClosed k] [Field K] [IsSepClosed K]
    [Field Ωη] [IsSepClosed Ωη] [Field Ωs]
    (s : Spec (.of k) ⟶ Spec (.of R)) (ι : IsLocalRing.ResidueField R →+* k)
    (hs : s = Spec.map (CommRingCat.ofHom ι) ≫
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (η : Spec (.of K) ⟶ Spec (.of R))
    (xη : Spec (.of Ωη) ⟶ Limits.pullback f η)
    (xs : Spec (.of Ωs) ⟶ Limits.pullback f s)
    (t : fiber (xη ≫ Limits.pullback.fst f η) ≅ fiber (xs ≫ Limits.pullback.fst f s)) :
    Function.Surjective (properCompleteGeometricSpecializationHom R f s ι hs η xη xs t) :=
  (fundamentalGroupEquivProperCompleteGeometricClosedFiber R f s ι hs xs).symm.surjective.comp
    ((continuousConjAut t).surjective.comp
      (fundamentalGroupHom_smoothProper_fiberFst_surjective_of_strictHenselian R f η xη))

end AlgebraicGeometry.FiniteEtale
