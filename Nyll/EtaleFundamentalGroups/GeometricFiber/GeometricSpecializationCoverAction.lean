/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperCompleteGeometricSpecialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackFiberPoint

/-! # Monodromy on the actual finite étale cover under proper specialization -/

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
/-- On an actual finite étale cover of the total space, the geometric
fibre comparison intertwines the geometric specialization with monodromy. -/
theorem properCompleteGeometricSpecialization_cover_smul (W : FiniteEtale X)
    (a : π₁ᵉᵗ(xη)) (z : (fiber xη).obj ((FiniteEtale.pullback (Limits.pullback.fst f η)).obj W)) :
    let E := (pullbackFiberIso (Limits.pullback.fst f η) xη).app W ≪≫ t.app W ≪≫
      ((pullbackFiberIso (Limits.pullback.fst f s) xs).app W).symm
    E.hom (a.asIso.hom.app _ z) =
      (properCompleteGeometricSpecializationHom R f s ι hs η xη xs t a).asIso.hom.app _
        (E.hom z) := by
  intro E
  let lη := (pullbackFiberIso (Limits.pullback.fst f η) xη).app W
  let ls := (pullbackFiberIso (Limits.pullback.fst f s) xs).app W
  let b := fundamentalGroupHom (Limits.pullback.fst f η) xη a
  let sp := properCompleteGeometricSpecializationHom R f s ι hs η xη xs t a
  have hE (v : (fiber xη).obj ((FiniteEtale.pullback (Limits.pullback.fst f η)).obj W)) :
      ls.hom (E.hom v) = t.hom.app W (lη.hom v) := by
    change ls.hom (ls.inv (t.hom.app W (lη.hom v))) = _
    exact FintypeCat.hom_inv_id_apply ls.symm _
  have ht (v : (fiber (xη ≫ Limits.pullback.fst f η)).obj W) :
      t.hom.app W (b.asIso.hom.app W v) =
        (t.conjAut b).asIso.hom.app W (t.hom.app W v) := by
    change t.hom.app W (b.asIso.hom.app W v) =
      t.hom.app W (b.asIso.hom.app W (t.inv.app W (t.hom.app W v)))
    exact congrArg (fun w => t.hom.app W (b.asIso.hom.app W w))
      (FintypeCat.hom_inv_id_apply (t.app W) v).symm
  have hsp : fundamentalGroupHom (Limits.pullback.fst f s) xs sp = t.conjAut b :=
    properCompleteGeometricSpecializationHom_triangle R f s ι hs η xη xs t a
  apply (ConcreteCategory.bijective_of_isIso ls.hom).injective
  calc
    ls.hom (E.hom (a.asIso.hom.app _ z)) = t.hom.app W (lη.hom (a.asIso.hom.app _ z)) :=
      hE (a.asIso.hom.app _ z)
    _ = t.hom.app W (b.asIso.hom.app W (lη.hom z)) :=
      congrArg (t.hom.app W)
        (pullbackFiberIso_hom_fundamentalGroupHom_apply (Limits.pullback.fst f η) xη a W z)
    _ = (fundamentalGroupHom (Limits.pullback.fst f s) xs sp).asIso.hom.app W
        (ls.hom (E.hom z)) := by
      rw [hsp, hE]
      exact ht _
    _ = ls.hom (sp.asIso.hom.app _ (E.hom z)) :=
      (pullbackFiberIso_hom_fundamentalGroupHom_apply
        (Limits.pullback.fst f s) xs sp W (E.hom z)).symm

end AlgebraicGeometry.FiniteEtale
