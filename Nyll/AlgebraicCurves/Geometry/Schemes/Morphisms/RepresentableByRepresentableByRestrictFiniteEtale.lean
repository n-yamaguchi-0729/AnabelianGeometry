/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Descent.FiniteFaithfullyFlat
public import Nyll.AlgebraicCurves.Geometry.Descent.GlobalRepresentation

/-! # Representability from effective descent data -/

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry

universe u

public theorem representableBy_of_effective_action {S T : Scheme.{u}} (s : T ⟶ S)
    [∀ U : Over S, EffectiveEpi (pullback.fst U.hom s)]
    (G : (Over S)ᵒᵖ ⥤ Type (u + 1))
    (sheaf : ∀ U : Over S, Presieve.IsSheafFor G
      (Presieve.singleton ((Over.mapPullbackAdj s).counit.app U)))
    {Y : Scheme.{u}} (g : Y ⟶ T) (rep : ((Over.map s).op ⋙ G).RepresentableBy (Over.mk g))
    (action : (DescentAction.ofRepresentableBy s G g rep).Effective) :
    ∃ (X : Scheme.{u}) (f : X ⟶ S) (_ : G.RepresentableBy (Over.mk f))
      (e : pullback f s ≅ Y), e.hom ≫ g = pullback.snd f s := by
  obtain ⟨X, f, e, over, compat⟩ := action
  refine ⟨X, f, DescentAction.globalRepresentation
    s G g rep f e over ?_ compat, e, over⟩
  intro U
  exact (DescentAction.counit_app_eq_coverT s U) ▸ sheaf U

public theorem exists_representableBy_of_representableBy_restrict_finiteEtale
    (R : Type u) [CommRing R] (R' : Type u) [CommRing R'] [Algebra R R'] [Module.Finite R R']
    [Algebra.Etale R R'] [Module.FaithfullyFlat R R']
    (G : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type (u + 1))
    (hG : ∀ T : Over (Spec (CommRingCat.of R)), Presieve.IsSheafFor G (Presieve.singleton
      ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap R R')))).counit.app T)))
    {X' : Scheme.{u}} (x' : X' ⟶ Spec (CommRingCat.of R'))
    (hX' : ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap R R')))).op ⋙ G).RepresentableBy
      (Over.mk x'))
    (haff : ∀ S : Finset X', ∃ U : X'.Opens, IsAffineOpen U ∧ ∀ x ∈ S, x ∈ U) :
    ∃ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R)) (_ : G.RepresentableBy (Over.mk f))
      (e : pullback f (Spec.map (CommRingCat.ofHom (algebraMap R R'))) ≅ X'),
      e.hom ≫ x' = pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R R'))) := by
  let b := CommRingCat.ofHom (algebraMap R R')
  obtain ⟨flat, surj⟩ := (flat_and_surjective_SpecMap_iff b).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  refine representableBy_of_effective_action (Spec.map b) G hG x' hX' ?_
  exact DescentAction.effective_of_finiteEtale R R' _ haff

public theorem exists_representableBy_of_representableBy_restrict_finiteEtale_of_forall_orbit
    (R : Type u) [CommRing R] (R' : Type u) [CommRing R'] [Algebra R R'] [Module.Finite R R']
    [Algebra.Etale R R'] [Module.FaithfullyFlat R R']
    (G : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type (u + 1))
    (hG : ∀ T : Over (Spec (CommRingCat.of R)), Presieve.IsSheafFor G (Presieve.singleton
      ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap R R')))).counit.app T)))
    {X' : Scheme.{u}} (x' : X' ⟶ Spec (CommRingCat.of R'))
    (hX' : ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap R R')))).op ⋙ G).RepresentableBy
      (Over.mk x'))
    (haff : ∀ x : X', ∃ U : X'.Opens, IsAffineOpen U ∧
      ∀ r : ↑(pullback (x' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) (Spec.map
        (CommRingCat.ofHom (algebraMap R R')))),
        (pullback.fst (x' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) (Spec.map
          (CommRingCat.ofHom (algebraMap R R')))) r = x →
        (DescentAction.ofRepresentableBy (Spec.map (CommRingCat.ofHom (algebraMap R R'))) G x'
          hX').act r ∈ U) :
    ∃ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R)) (_ : G.RepresentableBy (Over.mk f))
      (e : pullback f (Spec.map (CommRingCat.ofHom (algebraMap R R'))) ≅ X'),
      e.hom ≫ x' = pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R R'))) := by
  let b := CommRingCat.ofHom (algebraMap R R')
  obtain ⟨flat, surj⟩ := (flat_and_surjective_SpecMap_iff b).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  refine representableBy_of_effective_action (Spec.map b) G hG x' hX' ?_
  exact DescentAction.effective_of_finiteEtale_of_forall_orbit R R' _ haff

end AlgebraicGeometry
