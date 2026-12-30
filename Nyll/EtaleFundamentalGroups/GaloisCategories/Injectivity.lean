/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


module

public import Nyll.EtaleFundamentalGroups.GaloisCategories.Functoriality
import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberFunctorExactness
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FunctorsHomomorphisms.Injectivity

/-!
# Injectivity of the map attached to a functor of Galois categories

The map on profinite automorphism groups induced by a functor of Galois
categories is injective exactly when every connected target object admits the
epi--mono span of [Stacks Project, Tag 0BN7](https://stacks.math.columbia.edu/tag/0BN7).
-/

@[expose] public section

noncomputable section

universe u₁ u₂ v₁ v₂ w

open CategoryTheory
open scoped FintypeCatDiscrete

namespace CategoryTheory.PreGaloisCategory

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]
variable {C' : Type v₁} [Category.{v₂} C'] [GaloisCategory C']
variable {F : C ⥤ FintypeCat.{w}} [FiberFunctor F]
variable {F' : C' ⥤ FintypeCat.{w}} [FiberFunctor F']

/--
The homomorphism on profinite automorphism groups induced by `H` and `t` is
injective exactly when every connected object of the target admits an
epimorphism from an object that embeds into an object in the image of `H`.
-/
@[stacks 0BN7]
theorem autHomOfCompIso_injective_iff_exists_epi_mono_span
    (H : C ⥤ C') (t : H ⋙ F' ≅ F) :
    Function.Injective (autHomOfCompIso H t) ↔
      ∀ X' : C', IsConnected X' →
        ∃ (Y' : C') (X : C)
          (q : Y' ⟶ X') (i : Y' ⟶ H.obj X),
          Epi q ∧ Mono i := by
  have : CategoryTheory.IsGaloisCategory (setValuedFiberFunctor F) :=
    FiberFunctor.isGaloisCategory_incl F
  have : CategoryTheory.IsGaloisCategory (setValuedFiberFunctor F') :=
    FiberFunctor.isGaloisCategory_incl F'
  let d := galoisFunctorDataOfFiberIso F F' H t
  rw [autHomOfCompIso_eq_data H t d, injective_inducedHom_iff_exists_epi_mono F F' H t d]
  exact forall_congr' fun _ => forall_congr' fun _ => exists_comm

/-- Restriction of automorphisms along an essentially surjective functor is
injective. No fullness assumption is needed: every target object is already
isomorphic to an object in the image. -/
theorem autHomOfCompIso_injective_of_essSurj
    (H : Functor C C') [H.EssSurj] (t : H ⋙ F' ≅ F) :
    Function.Injective (autHomOfCompIso H t) := by
  rw [autHomOfCompIso_injective_iff_exists_epi_mono_span]
  intro X' _
  let X := H.objPreimage X'
  let e : H.obj X ≅ X' := H.objObjPreimageIso X'
  exact ⟨X', X, 𝟙 X', e.inv, inferInstance, inferInstance⟩

end CategoryTheory.PreGaloisCategory
