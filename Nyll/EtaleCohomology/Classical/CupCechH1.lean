/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ConstantCoefficientUnit
public import Nyll.EtaleCohomology.Classical.CupCechResolution
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Actual degree-one classes of module Cech cocycles

The proved exact free-module relations descend an actual edge cocycle
to the original augmentation kernel. The original short exact covering
sequence then gives its native Ext class. A local lift into an actual
extension identifies this class with that extension's original class.
No Cech-to-derived comparison is an additional assumption.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian

namespace EtaleCohomology

variable (X : Scheme.{u}) (R : Type u) [CommRing R]
  {T : X.Etale} (hT : IsTerminal T) {V : X.Etale} (f : V ⟶ T)
  {F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)}

/-- An actual edge cocycle vanishes on the kernel of the first relation map. -/
theorem moduleCechCocycle_kernel_zero
    (z : (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj
      (cechEdgeFunctor (yoneda.map f) ⋙ ModuleCat.free R) ⟶ F)
    (hz : (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} R)).map
      (freeModuleCechTriangleBoundaryNat R (yoneda.map f)) ≫ z = 0) :
    kernel.ι (moduleCechFirstRelationMap X.smallEtaleTopology R hT f) ≫ z = 0 := by
  have : Epi (moduleCechSecondRelationMap X.smallEtaleTopology R hT f) :=
    moduleCechSecondRelationMap_epi X.smallEtaleTopology R hT f
  apply (cancel_epi (moduleCechSecondRelationMap X.smallEtaleTopology R hT f)).mp
  rw [← Category.assoc, moduleCechSecondRelationMap, kernel.lift_ι, hz, comp_zero]

/-- Descent of the actual edge cocycle through the proved original
epimorphism onto the augmentation kernel. -/
def moduleCechCocycleDesc
    (z : (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj
      (cechEdgeFunctor (yoneda.map f) ⋙ ModuleCat.free R) ⟶ F)
    (hz : (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} R)).map
      (freeModuleCechTriangleBoundaryNat R (yoneda.map f)) ≫ z = 0) :
    kernel (moduleCechUnitAugmentation X.smallEtaleTopology R hT f) ⟶ F := by
  have : Epi (moduleCechFirstRelationMap X.smallEtaleTopology R hT f) :=
    moduleCechFirstRelationMap_epi X.smallEtaleTopology R hT f
  exact Abelian.epiDesc (moduleCechFirstRelationMap X.smallEtaleTopology R hT f) z
    (moduleCechCocycle_kernel_zero X R hT f z hz)

/-- The descended map recovers the same original edge cocycle. -/
theorem moduleCechCocycleDesc_comp
    (z : (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj
      (cechEdgeFunctor (yoneda.map f) ⋙ ModuleCat.free R) ⟶ F)
    (hz : (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} R)).map
      (freeModuleCechTriangleBoundaryNat R (yoneda.map f)) ≫ z = 0) :
    moduleCechFirstRelationMap X.smallEtaleTopology R hT f ≫
      moduleCechCocycleDesc X R hT f z hz = z := by
  have : Epi (moduleCechFirstRelationMap X.smallEtaleTopology R hT f) :=
    moduleCechFirstRelationMap_epi X.smallEtaleTopology R hT f
  exact Abelian.comp_epiDesc _ z (moduleCechCocycle_kernel_zero X R hT f z hz)

/-- The actual native Ext class of an edge cocycle on an original cover. -/
def moduleCechH1Class
    (hf : Sieve.generate (Presieve.singleton f) ∈ X.smallEtaleTopology T)
    (z : (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj
      (cechEdgeFunctor (yoneda.map f) ⋙ ModuleCat.free R) ⟶ F)
    (hz : (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} R)).map
      (freeModuleCechTriangleBoundaryNat R (yoneda.map f)) ≫ z = 0) :
    Ext.{u} ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj (ModuleCat.of R R))
      F 1 :=
  (moduleCechAugmentationSequence_shortExact X.smallEtaleTopology R hT f hf).extClass.comp
    (Ext.mk₀ (moduleCechCocycleDesc X R hT f z hz)) (add_zero 1)

/-- The corresponding class belongs to the original classical
cohomology, through its existing constant-source comparison. -/
def etaleCechH1Class
    (hf : Sieve.generate (Presieve.singleton f) ∈ X.smallEtaleTopology T)
    (z : (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj
      (cechEdgeFunctor (yoneda.map f) ⋙ ModuleCat.free R) ⟶ F)
    (hz : (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} R)).map
      (freeModuleCechTriangleBoundaryNat R (yoneda.map f)) ≫ z = 0) :
    etaleCohomology X R F 1 :=
  etaleConstantModuleExtCohomologyEquiv X R F 1 (moduleCechH1Class X R hT f hf z hz)

end EtaleCohomology
