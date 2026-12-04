/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1ProperSpecialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperCompleteGeometricSpecialization

/-! # Lifting the proper finite cohomology correction across specialization -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups.Cohomology

variable {A : AddCommGrpCat.{u}} [Finite A]

/-- The actual geometric closed-fibre projection of the proper family over a
complete strictly local base lifts every finite-coefficient H¹ class. -/
theorem constantFiniteH1Pullback_properComplete_geometricClosedFiber_surjective
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsSepClosed (IsLocalRing.ResidueField R)]
    {Y : Scheme.{u}} [ConnectedSpace Y] (f : Y ⟶ Spec (.of R)) [IsProper f]
    {k : Type u} [Field k] [IsSepClosed k]
    (s : Spec (.of k) ⟶ Spec (.of R)) (ι : IsLocalRing.ResidueField R →+* k)
    (hs : s = Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    [ConnectedSpace ↥(Limits.pullback f s)]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ pullback f s) :
    Function.Surjective (constantCohomologyPullback (pullback.fst f s) A 1) :=
  constantFiniteH1Pullback_surjective_of_fundamentalGroupEquiv (pullback.fst f s) x
    (FiniteEtale.fundamentalGroupEquivProperCompleteGeometricClosedFiber R f s ι hs x)
    (FiniteEtale.fundamentalGroupEquivProperCompleteGeometricClosedFiber_apply R f s ι hs x)

end EtaleFundamentalGroups.Cohomology
