/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal

public import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison

/-! # Rigidification along a section

Dualization and pullback form one contravariant functor on modules over
the base. Its value at the unit is computed by the Stacks comparison.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite

namespace AlgebraicGeometry.Scheme.Modules

variable {T P : Scheme.{u}}

/-- Evaluate the internal Hom bifunctor at the structure sheaf. -/
def moduleDualFunctor (X : Scheme.{u}) : X.Modulesᵒᵖ ⥤ X.Modules :=
  MonoidalClosed.internalHom ⋙ (evaluation X.Modules X.Modules).obj (𝟙_ X.Modules)

/-- The isomorphism induced on the dual module. -/
def dualMapIso {X : Scheme.{u}} {L L' : X.Modules} (e : L ≅ L') :
    Scheme.Modules.tensorDual L ≅ Scheme.Modules.tensorDual L' :=
  (moduleDualFunctor X).mapIso e.symm.op

/-- The twisting module depends contravariantly on the restriction to the section. -/
def rigidifyingFactor (q : P ⟶ T) : T.Modulesᵒᵖ ⥤ P.Modules :=
  moduleDualFunctor T ⋙ pullback q

/-- Trivialization of the rigidifying factor along the section. -/
def rigidifyingFactorUnitIso (q : P ⟶ T) :
    (rigidifyingFactor q).obj (op (𝟙_ T.Modules)) ≅ 𝟙_ P.Modules :=
  (pullback q).mapIso (MonoidalClosed.unitIsoSelf (𝟙_ T.Modules)) ≪≫ pullbackUnitIso q

/-- Rigidify a line bundle along the chosen section. -/
def rigidify (σ : T ⟶ P) (q : P ⟶ T) (L : P.Modules) : P.Modules :=
  L ⊗ (rigidifyingFactor q).obj (op ((pullback σ).obj L))

lemma rigidify_def (σ : T ⟶ P) (q : P ⟶ T) (L : P.Modules) :
    rigidify σ q L = L ⊗ (Scheme.Modules.pullback q).obj
      (Scheme.Modules.tensorDual ((Scheme.Modules.pullback σ).obj L)) := rfl

/-- The isomorphism induced by rigidification. -/
def rigidifyMapIso (σ : T ⟶ P) (q : P ⟶ T) {L L' : P.Modules} (e : L ≅ L') :
    rigidify σ q L ≅ rigidify σ q L' :=
  e ⊗ᵢ (rigidifyingFactor q).mapIso ((pullback σ).mapIso e.symm).op

/-- A chosen trivialization along the section removes the twisting factor. -/
def rigidifyIsoOfTrivialization (σ : T ⟶ P) (q : P ⟶ T) (L : P.Modules)
    (e : (pullback σ).obj L ≅ 𝟙_ T.Modules) : rigidify σ q L ≅ L :=
  (tensorLeft L).mapIso ((rigidifyingFactor q).mapIso e.symm.op ≪≫
    rigidifyingFactorUnitIso q) ≪≫ ρ_ L

theorem nonempty_rigidify_iso_of_nonempty_pullback_iso_unit
    {T P : Scheme.{u}} (σ : T ⟶ P) (q : P ⟶ T) (L : P.Modules)
    (hσL : Nonempty ((Scheme.Modules.pullback σ).obj L ≅ 𝟙_ T.Modules)) :
    Nonempty (Scheme.Modules.rigidify σ q L ≅ L) :=
  hσL.map (rigidifyIsoOfTrivialization σ q L)

end AlgebraicGeometry.Scheme.Modules

end

section

open _root_.PresheafOfModules.PullbackMonoidal in
attribute [-instance]
  AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap
  AlgebraicGeometry.Scheme.Modules.pullback_monoidal
  AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization'
  AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap
  AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal
  AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap
  AlgebraicGeometry.Scheme.Modules.sheafifyPullback_lifting
  pullback_monoidal
  isIso_δ
  PresheafOfModules.pushforward_laxMonoidal
  isIso_η
  PresheafOfModules.free_monoidal
  PresheafOfModules.restrictScalars_laxMonoidal
  isIso_δ_gS
  PresheafOfModules.pullback_oplaxMonoidal
  instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb
  PresheafOfModules.pullback_monoidal'
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

end
