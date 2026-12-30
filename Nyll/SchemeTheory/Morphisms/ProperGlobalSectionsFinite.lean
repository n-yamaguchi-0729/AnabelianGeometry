/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverOf
public import Nyll.SchemeTheory.Cohomology.Cech.ModulePresheafCechFiniteProper
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafCoherence
import StacksFrontier.AlgebraicGeometry.ProperFiniteness.GlobalSectionsFinite

/-!
# Finiteness of global sections over a Noetherian affine base

The finiteness of global sections is the degree-zero case of Stacks, Tag 02O6.
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

theorem finite_appTop_of_isProper_of_isNoetherianRing
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A)) [IsProper q] :
    q.appTop.hom.Finite :=
  finiteGlobalSectionsOfProper A inferInstance q inferInstance

end AlgebraicGeometry
