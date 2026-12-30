/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


module

public import Nyll.EtaleFundamentalGroups.GaloisCategories.ConnectedActions
public import Nyll.EtaleFundamentalGroups.GaloisCategories.TrivialComposite
import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberFunctorExactness
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FunctorsHomomorphisms.NormalImage

/-!
# Normal images for functors of Galois categories

The image of the homomorphism induced by a functor of Galois categories is
normal exactly when the connected objects having a point after applying the
functor become finite coproducts of terminal objects, as in
[Stacks Project, Tag 0BTS](https://stacks.math.columbia.edu/tag/0BTS).
-/

@[expose] public section

noncomputable section

universe u₁ u₂ v₁ v₂ w

open CategoryTheory Limits
open scoped FintypeCatDiscrete

namespace CategoryTheory.PreGaloisCategory

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]
variable {C' : Type v₁} [Category.{v₂} C'] [GaloisCategory C']
variable {F : C ⥤ FintypeCat.{w}} [FiberFunctor F]
variable {F' : C' ⥤ FintypeCat.{w}} [FiberFunctor F']

/--
The image of the homomorphism induced by `H` and `t` is normal exactly when
every connected object that acquires a point after applying `H` becomes a
finite coproduct of terminal objects.
-/
@[stacks 0BTS]
theorem autHomOfCompIso_range_normal_iff_terminal_decomposition
    (H : C ⥤ C') (t : H ⋙ F' ≅ F) :
    (autHomOfCompIso H t).toMonoidHom.range.Normal ↔
      ∀ X : C, IsConnected X →
        Nonempty (⊤_ C' ⟶ H.obj X) →
        ∃ (ι : Type) (_ : Finite ι),
          Nonempty ((∐ fun _ : ι => ⊤_ C') ≅ H.obj X) := by
  have : CategoryTheory.IsGaloisCategory (setValuedFiberFunctor F) :=
    FiberFunctor.isGaloisCategory_incl F
  have : CategoryTheory.IsGaloisCategory (setValuedFiberFunctor F') :=
    FiberFunctor.isGaloisCategory_incl F'
  let d := galoisFunctorDataOfFiberIso F F' H t
  rw [autHomOfCompIso_eq_data H t d,
    normal_range_iff_connected_image_finite_coproduct_of_terminal F F' H t d]
  constructor
  · intro normal X conn point
    exact (terminal_coproduct_iff_iso _).mp
      (normal X conn ⟨⊤_ C', ⟨terminalIsTerminal⟩, point⟩)
  · rintro decompose X conn ⟨Z, ⟨terminal⟩, ⟨p⟩⟩
    exact (terminal_coproduct_iff_iso _).mpr
      (decompose X conn ⟨terminal.from (⊤_ C') ≫ p⟩)

end CategoryTheory.PreGaloisCategory
