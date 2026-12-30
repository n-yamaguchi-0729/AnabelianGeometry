/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

/-! # Section thickenings and functorial restriction to fibres -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra MonoidalCategory

namespace AlgebraicGeometry.RelPicard

section RigidifyingSection

variable {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
  (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) {T : Scheme.{u}} (t : T ⟶ Spec
    (CommRingCat.of R))

/-- The defining ideal of the marked graph. -/
def sectionIdeal : (pullback c t).IdealSheafData :=
  Scheme.Hom.ker (rigSection c t ε)

/-- Allow poles of order at most r along the marked graph. -/
def sectionTwist (r : ℕ) : (pullback c t).Modules :=
  ((sectionIdeal c ε t) ^ r).twistPair.2

/-- Restriction along the projection from a test scheme over the base. -/
abbrev restrictToTest {Y : Scheme.{u}} (s : Y ⟶ T) :=
  Scheme.Modules.pullback (pullback.fst (pullback.snd c t) s)

/-- Restriction to a field valued point. -/
abbrev fibreModule {k : Type u} [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
    (F : (pullback c t).Modules) := (restrictToTest c t s).obj F

end RigidifyingSection

section FibreIso

variable {R : Type u} [CommRing R]
  {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R))
  {k : Type u} [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
    (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
  (hx : s ≫ t = x)

/-- Compare both ways of restricting all coefficients at once. -/
def fibreComparison :
    restrictToTest c t s ≅ Scheme.Modules.pullback
      (baseChangeSnd c (⟨s, hx⟩ : SchemeHomOver x t)) ⋙
        Scheme.Modules.pullback (fibreIso c t s x hx).hom :=
  (Scheme.Modules.pullbackCongr (fibreIso_hom_baseChangeSnd c t s x hx)).symm ≪≫
    (Scheme.Modules.pullbackComp _ _).symm

/-- Identify fibre modules using the canonical fibre isomorphism. -/
def fibreModuleIso (F : (pullback c t).Modules) :
    fibreModule c t s F ≅ (Scheme.Modules.pullback (fibreIso c t s x hx).hom).obj
      ((Scheme.Modules.pullback (baseChangeSnd c (⟨s, hx⟩ : SchemeHomOver x t))).obj F) :=
  (fibreComparison c t s x hx).app F

/-- Identify the unit module under the canonical fibre isomorphism. -/
def fibreUnitIso :
    (𝟙_ (pullback (pullback.snd c t) s).Modules) ≅
      (Scheme.Modules.pullback (fibreIso c t s x hx).hom).obj (𝟙_ (pullback c x).Modules) :=
  (Scheme.Modules.pullbackUnitIso (fibreIso c t s x hx).hom).symm

end FibreIso

end AlgebraicGeometry.RelPicard

end
