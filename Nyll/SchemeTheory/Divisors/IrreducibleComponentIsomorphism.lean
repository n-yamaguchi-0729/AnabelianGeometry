/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Divisors.IrreducibleComponentMap
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Topology.Irreducible

/-!
# Actual isomorphisms on the original reduced components

An original scheme isomorphism permutes its original irreducible
components. The existing reduced-component morphism gives actual
scheme isomorphisms on the corresponding reduced components. Both
inclusions and the original scheme morphisms are retained, without
choosing substitute component schemes or a component trivialization.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} (e : X ≅ Y)

/-- The original scheme isomorphism acts on the actual component
index by its actual image map. -/
def irreducibleComponentsIsoEquiv : irreducibleComponents X ≃ irreducibleComponents Y :=
  (irreducibleComponentsEquivOfIsPreirreducibleFiber e.hom e.hom.continuous
    e.hom.homeomorph.isOpenMap
    (fun y => ((Set.subsingleton_singleton (a := y)).preimage
      e.hom.homeomorph.injective).isPreirreducible)
    e.hom.homeomorph.surjective).toEquiv.symm

/-- The component permutation retains the actual image subset. -/
theorem irreducibleComponentsIsoEquiv_coe (Z : irreducibleComponents X) :
    (irreducibleComponentsIsoEquiv e Z).val = e.hom '' Z.val := rfl

/-- The original inverse morphism takes that same image component
back to its original source component. -/
theorem irreducibleComponentsIsoEquiv_inv_image (Z : irreducibleComponents X) :
    e.inv '' (irreducibleComponentsIsoEquiv e Z).val = Z.val := by
  rw [irreducibleComponentsIsoEquiv_coe, Set.image_image]
  have hcomp : (fun x : X => e.inv (e.hom x)) = id := by
    funext x
    exact congrArg (fun f : X ⟶ X => f x) e.hom_inv_id
  rw [hcomp, Set.image_id]

/-- The original reduced-component maps in both directions are
inverse scheme morphisms. -/
def reducedIrreducibleComponentIso (Z : irreducibleComponents X) :
    X.reducedIrreducibleComponent Z.val Z.property ≅
      Y.reducedIrreducibleComponent (irreducibleComponentsIsoEquiv e Z).val
        (irreducibleComponentsIsoEquiv e Z).property where
  hom := X.reducedIrreducibleComponentMap e.hom Z.val Z.property
    (irreducibleComponentsIsoEquiv e Z).val (irreducibleComponentsIsoEquiv e Z).property
    (irreducibleComponentsIsoEquiv_coe e Z).symm
  inv := Y.reducedIrreducibleComponentMap e.inv
    (irreducibleComponentsIsoEquiv e Z).val (irreducibleComponentsIsoEquiv e Z).property
    Z.val Z.property (irreducibleComponentsIsoEquiv_inv_image e Z)
  hom_inv_id := by
    apply (cancel_mono (X.reducedIrreducibleComponentι Z.val Z.property)).mp
    rw [Category.assoc, reducedIrreducibleComponentMap_ι, ← Category.assoc,
      reducedIrreducibleComponentMap_ι, Category.assoc, e.hom_inv_id,
      Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (Y.reducedIrreducibleComponentι
      (irreducibleComponentsIsoEquiv e Z).val (irreducibleComponentsIsoEquiv e Z).property)).mp
    rw [Category.assoc, reducedIrreducibleComponentMap_ι, ← Category.assoc,
      reducedIrreducibleComponentMap_ι, Category.assoc, e.inv_hom_id,
      Category.comp_id, Category.id_comp]

/-- The actual component isomorphism commutes with the original
scheme isomorphism and the two original component inclusions. -/
theorem reducedIrreducibleComponentIso_hom_ι (Z : irreducibleComponents X) :
    (reducedIrreducibleComponentIso e Z).hom ≫
        Y.reducedIrreducibleComponentι (irreducibleComponentsIsoEquiv e Z).val
          (irreducibleComponentsIsoEquiv e Z).property =
      X.reducedIrreducibleComponentι Z.val Z.property ≫ e.hom :=
  reducedIrreducibleComponentMap_ι e.hom Z.val Z.property
    (irreducibleComponentsIsoEquiv e Z).val (irreducibleComponentsIsoEquiv e Z).property
    (irreducibleComponentsIsoEquiv_coe e Z).symm

/-- The inverse component isomorphism retains the original inverse
scheme map and the same original inclusions. -/
theorem reducedIrreducibleComponentIso_inv_ι (Z : irreducibleComponents X) :
    (reducedIrreducibleComponentIso e Z).inv ≫
        X.reducedIrreducibleComponentι Z.val Z.property =
      Y.reducedIrreducibleComponentι (irreducibleComponentsIsoEquiv e Z).val
        (irreducibleComponentsIsoEquiv e Z).property ≫ e.inv :=
  reducedIrreducibleComponentMap_ι e.inv
    (irreducibleComponentsIsoEquiv e Z).val (irreducibleComponentsIsoEquiv e Z).property
    Z.val Z.property (irreducibleComponentsIsoEquiv_inv_image e Z)

end AlgebraicGeometry.Scheme
