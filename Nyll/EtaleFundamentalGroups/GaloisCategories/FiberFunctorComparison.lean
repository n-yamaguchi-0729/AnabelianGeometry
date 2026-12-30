/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberFunctorExactness
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.CategoryTheory.Limits.FintypeCat
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCategories.ContActionForget
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCategories.Exactness

/-!
# Comparison of exact functors on a Galois category

An exact functor from a Galois category to finite sets is isomorphic to any
chosen fiber functor. For the comparison across categories, see Stacks
Tag 0BN5, `CategoryTheory.nonempty_fiberIso_of_exact`.
-/

@[expose] public section

universe u u₁ u₂ w

noncomputable section

open CategoryTheory Limits
open scoped FintypeCatDiscrete

namespace CategoryTheory.FiniteContinuousAction

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Lift the set-valued comparison of Tag 0BMV along the fully faithful inclusion. -/
@[stacks 0BMV]
theorem nonempty_iso_forget_of_exact
    (F : ContAction FintypeCat.{u} G ⥤ FintypeCat.{u})
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    Nonempty
      (forget₂ (ContAction FintypeCat.{u} G) FintypeCat ≅ F) := by
  let U := forget₂ (ContAction FintypeCat.{u} G) FintypeCat
  let T := F ⋙ FintypeCat.incl
  have : PreservesFiniteLimits T := comp_preservesFiniteLimits F FintypeCat.incl
  have : PreservesFiniteColimits T := comp_preservesFiniteColimits F FintypeCat.incl
  have : ∀ X, Finite (T.obj X) := fun X => inferInstanceAs (Finite (F.obj X))
  obtain ⟨e⟩ := CategoryTheory.nonempty_iso_forget_of_preservesFiniteLimits_and_colimits T
  let comparison : U ⋙ FintypeCat.incl ≅ F ⋙ FintypeCat.incl :=
    CategoryTheory.forget₂InclIso (G := G) ≪≫ e.symm
  exact ⟨((Functor.FullyFaithful.ofFullyFaithful FintypeCat.incl).whiskeringRight
    (ContAction FintypeCat.{u} G)).preimageIso comparison⟩

end CategoryTheory.FiniteContinuousAction

namespace CategoryTheory.PreGaloisCategory

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]

/-- Any exact finite-set-valued functor on a Galois category is isomorphic to
a chosen fiber functor. -/
theorem nonempty_iso_of_exact
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
    (P : C ⥤ FintypeCat.{w})
    [PreservesFiniteLimits P] [PreservesFiniteColimits P] :
    Nonempty (F ≅ P) := by
  let S :=
    FintypeCat.uSwitchEquivalence.{w, max u₁ u₂ w}
  let F' := F ⋙ S.functor
  let P' := P ⋙ S.functor
  let E := functorToContAction F'
  let A := ContAction FintypeCat.{max u₁ u₂ w} (Aut F')
  let U := forget₂ A FintypeCat
  let Q := E.asEquivalence.inverse ⋙ P'
  let : FiberFunctor F' :=
    FiberFunctor.comp_right _
  let : PreservesFiniteLimits P' := by
    apply comp_preservesFiniteLimits
  let : PreservesFiniteColimits P' := by
    apply comp_preservesFiniteColimits
  let : PreservesFiniteLimits Q := by
    apply comp_preservesFiniteLimits
  let : PreservesFiniteColimits Q := by
    apply comp_preservesFiniteColimits
  obtain ⟨e⟩ :=
    FiniteContinuousAction.nonempty_iso_forget_of_exact
      (Aut F') Q
  let eF : E ⋙ U ≅ F' := CategoryTheory.actionForgetFinIso F'
  let eP : E ⋙ Q ≅ P' :=
    (Functor.associator E E.asEquivalence.inverse P').symm ≪≫
      Functor.isoWhiskerRight E.asEquivalence.unitIso.symm P' ≪≫
        Functor.leftUnitor P'
  let e' : F' ≅ P' :=
    eF.symm ≪≫ Functor.isoWhiskerLeft E e ≪≫ eP
  exact ⟨
    ((Functor.FullyFaithful.ofFullyFaithful S.functor).whiskeringRight C).preimageIso e'⟩

end CategoryTheory.PreGaloisCategory
