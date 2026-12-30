/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.RootsOfUnityConstant

public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.RepresentableSheaves
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Yoneda
public import StacksFrontier.CategoryTheory.Limits.CoproductCokernel
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.FiniteConstantRepresentable
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.RootsOfUnityConstant

/-!
# Constant étale sheaves represented by disjoint unions

The disjoint union of copies of a scheme indexed by a set represents the
constant sheaf with that set as value. The disjoint open covering gives a
coproduct of represented sheaves, and the constant-sheaf adjunction identifies
that coproduct with the sheafification of the constant presheaf.

The index set need not be finite, and no hypothesis on the base scheme is used.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite

universe u v

namespace EtaleCohomology

/-- The represented coproduct identifies with the constant sheaf. -/
def coprodConstantIso {C : Type v} [Category.{u} C]
    (J : GrothendieckTopology C) [J.Subcanonical] [HasWeakSheafify J (Type u)]
    {T : C} (hT : IsTerminal T) (ι : Type u)
    {D : C} (j : ι → (T ⟶ D))
    (hc : IsColimit (Cofan.mk (J.yoneda.obj D) (fun i => J.yoneda.map (j i)))) :
    J.yoneda.obj D ≅ (constantSheaf J (Type u)).obj ι := by
  let e (G : Sheaf J (Type u)) :
      (J.yoneda.obj D ⟶ G) ≃ ((constantSheaf J (Type u)).obj ι ⟶ G) :=
    (cofanHomEquiv (N := G) (fun i => J.yoneda.map (j i)) hc).trans
      ((Equiv.piCongrRight (fun _ => J.yonedaEquiv)).trans
        (TypeCat.homEquiv.symm.trans ((constantSheafAdj J (Type u) hT).homEquiv ι G).symm))
  refine (Coyoneda.ext _ _ (fun {G} a => (e G).symm a) (fun {G} a => e G a)
    (fun a => (e _).apply_symm_apply a) (fun a => (e _).symm_apply_apply a) ?_).symm
  intro G H f g
  change ((constantSheafAdj J (Type u) hT).homEquiv ι H).symm
      (↾fun i => J.yonedaEquiv (J.yoneda.map (j i) ≫ (f ≫ g))) =
    ((constantSheafAdj J (Type u) hT).homEquiv ι G).symm
      (↾fun i => J.yonedaEquiv (J.yoneda.map (j i) ≫ f)) ≫ g
  rw [← (constantSheafAdj J (Type u) hT).homEquiv_naturality_right_symm]
  congr 1

/-- The disjoint union of copies of the base, as an object of its small étale site. -/
def etaleCopies (X : Scheme.{u}) (ι : Type u) : X.Etale :=
  MorphismProperty.Over.mk ⊤ (Sigma.desc (fun _ : ι => 𝟙 X))
    (by exact Stacks.EtaleCohomology.etale_sigmaDescId (V := X) ι)

/-- The inclusion of one copy, as a morphism in the small étale category. -/
def etaleCopiesInj (X : Scheme.{u}) (ι : Type u) (i : ι) :
    Scheme.Etale.mk (𝟙 X) ⟶ etaleCopies X ι :=
  MorphismProperty.Over.homMk (Sigma.ι (fun _ : ι => X) i) (Sigma.ι_comp_desc _ i)

/-- The represented copies form the coproduct of the represented base. -/
def etaleCopiesSheafIsColimit (X : Scheme.{u}) (ι : Type u) :
    IsColimit (Cofan.mk (X.smallEtaleTopology.yoneda.obj (etaleCopies X ι))
      (fun i => X.smallEtaleTopology.yoneda.map (etaleCopiesInj X ι i))) := by
  have (i : ι) : Mono ((Cofan.mk (etaleCopies X ι) (etaleCopiesInj X ι)).inj i) := by
    constructor
    intro Y a b hab
    apply MorphismProperty.Over.Hom.ext
    exact (cancel_mono (Sigma.ι (fun _ : ι => X) i)).mp
      (congrArg (fun f => f.left) hab)
  apply X.smallEtaleTopology.isColimitCofanMkYoneda (fun _ : ι => Scheme.Etale.mk (𝟙 X))
    (c := Cofan.mk (etaleCopies X ι) (etaleCopiesInj X ι))
  · rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    ext x
    constructor
    · intro _
      trivial
    · intro _
      obtain ⟨i, y, hy⟩ := (sigmaOpenCover (fun _ : ι => X)).exists_eq x
      exact Set.mem_iUnion.mpr ⟨i, y, hy⟩
  · intro Y hY
    let E : X.Etale := MorphismProperty.Over.mk ⊤ (Scheme.emptyTo X) inferInstance
    have h : IsEmpty Y.left :=
      ⟨fun y => isEmptyElim (show (∅ : Scheme.{u}) from (hY.to E).left y)⟩
    exact Stacks.Kummer.mem_smallEtaleTopology_of_isEmpty Y h ⊥
  · intro i j hij Y a b hab
    have : IsEmpty Y.left := isEmpty_of_commSq_sigmaι_of_ne
      ⟨congrArg (fun f => f.left) hab⟩ hij
    let hY : IsInitial Y.left := isInitialOfIsEmpty
    let : ∀ Z : X.Etale, Unique (Y ⟶ Z) := fun Z =>
      { default := MorphismProperty.Over.homMk (hY.to Z.left) (hY.hom_ext _ _)
        uniq f := MorphismProperty.Over.Hom.ext (hY.hom_ext _ _) }
    exact ⟨IsInitial.ofUnique Y⟩

/-- A disjoint union of copies of the base represents the constant étale sheaf. -/
def etaleCopiesSheafIso (X : Scheme.{u}) (ι : Type u) :
    X.smallEtaleTopology.yoneda.obj (etaleCopies X ι) ≅
      (constantSheaf X.smallEtaleTopology (Type u)).obj ι :=
  coprodConstantIso X.smallEtaleTopology
    (MorphismProperty.Over.mkIdTerminal (show MorphismProperty Scheme.{u} from @Etale) X)
    ι (etaleCopiesInj X ι) (etaleCopiesSheafIsColimit X ι)

/-- Under the disjoint-union representation, a constant section is the
corresponding component inclusion. -/
lemma etaleCopiesSheafIso_inv_unit (X : Scheme.{u}) (ι : Type u) (i : ι) :
    (etaleCopiesSheafIso X ι).inv.hom.app (op (Scheme.Etale.mk (𝟙 X)))
      (((constantSheafAdj X.smallEtaleTopology (Type u)
        (MorphismProperty.Over.mkIdTerminal
          (show MorphismProperty Scheme.{u} from @Etale) X)).unit.app
          ι) i) = etaleCopiesInj X ι i := by
  let hT := MorphismProperty.Over.mkIdTerminal
    (show MorphismProperty Scheme.{u} from @Etale) X
  have he : (constantSheafAdj X.smallEtaleTopology (Type u) hT).homEquiv ι
      (X.smallEtaleTopology.yoneda.obj (etaleCopies X ι))
      (etaleCopiesSheafIso X ι).inv =
    ↾(fun j => X.smallEtaleTopology.yonedaEquiv
      (X.smallEtaleTopology.yoneda.map (etaleCopiesInj X ι j))) := by
    exact (Equiv.apply_symm_apply _ _)
  rw [Adjunction.homEquiv_unit] at he
  exact congrArg (fun f => f i) he

end EtaleCohomology
