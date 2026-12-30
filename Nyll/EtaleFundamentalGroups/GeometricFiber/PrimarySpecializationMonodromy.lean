/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricSpecializationCoverAction

/-! # The specialization kernel on an actual geometric cover image -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.FiniteEtale

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

variable (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsSepClosed (IsLocalRing.ResidueField R)]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f]
  {k K Ωη Ωs : Type u} [Field k] [IsSepClosed k] [Field K] [Field Ωη] [Field Ωs]
  (s : Spec (.of k) ⟶ Spec (.of R))
  (ι : IsLocalRing.ResidueField R →+* k)
  (hs : s = Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
  (η : Spec (.of K) ⟶ Spec (.of R))
  (xη : Spec (.of Ωη) ⟶ Limits.pullback f η)
  (xs : Spec (.of Ωs) ⟶ Limits.pullback f s)
  (t : fiber (xη ≫ Limits.pullback.fst f η) ≅ fiber (xs ≫ Limits.pullback.fst f s))

omit [IsNoetherianRing R] in
/-- The specialization kernel fixes the image of a geometric point from any
generic cover mapping to the restriction of an actual total-space cover. -/
theorem properCompleteGeometricSpecialization_kernel_fixes_cover_image
    (W : FiniteEtale X) {D : FiniteEtale (Limits.pullback f η)}
    (q : D ⟶ (FiniteEtale.pullback (Limits.pullback.fst f η)).obj W)
    (a : π₁ᵉᵗ(xη)) (z : (fiber xη).obj D)
    (ha : properCompleteGeometricSpecializationHom R f s ι hs η xη xs t a = 1) :
    (fiber xη).map q (a.asIso.hom.app D z) = (fiber xη).map q z := by
  let E := (pullbackFiberIso (Limits.pullback.fst f η) xη).app W ≪≫ t.app W ≪≫
    ((pullbackFiberIso (Limits.pullback.fst f s) xs).app W).symm
  let y := (fiber xη).map q z
  let U := (FiniteEtale.pullback (Limits.pullback.fst f η)).obj W
  have hmove : E.hom (a.asIso.hom.app U y) = E.hom y := by
    have h := properCompleteGeometricSpecialization_cover_smul R f s ι hs η xη xs t W a y
    change E.hom (a.asIso.hom.app U y) =
      (properCompleteGeometricSpecializationHom R f s ι hs η xη xs t a).asIso.hom.app _
        (E.hom y) at h
    rw [ha] at h
    exact h
  have hfixed := (ConcreteCategory.bijective_of_isIso E.hom).injective hmove
  change (fiber xη).map q (a • z) = _
  exact (mulAction_naturality (fiber xη) a q z).symm.trans hfixed

end AlgebraicGeometry.FiniteEtale
