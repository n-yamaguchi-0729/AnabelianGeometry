/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.H1FiniteCover
public import Nyll.EtaleFundamentalGroups.Cohomology.ExtensionSplitting
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.CategoryTheory.Sites.Sheafification
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Torsors.FirstCohomology.FiberTorsor

/-!
# Global lifts of one and vanishing of the actual extension class

A global section of the fiber over the constant integer section `1` gives a
splitting of the original quotient morphism, by taking integral multiples and
using the sheafification adjunction. Conversely a splitting gives such a
section. Thus this torsor has a global point precisely when the actual Ext
class vanishes.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleFundamentalGroups.Cohomology

attribute [local instance] smallEtaleHasExt

variable {X : Scheme.{u}} {K E : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
  (i : K ⟶ E)
  (p : E ⟶ (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))) (h : i ≫ p = 0)

/-- A global lift of the section `1` splits the actual extension quotient. -/
theorem exists_section_of_integerFiber_section
    (d : (Functor.const X.Etaleᵒᵖ).obj PUnit ⟶
      (extensionFiber (ShortComplex.mk i p h) (integerUnitSection X)).obj) :
    ∃ s : (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ E, s ≫ p = 𝟙 _ := by
  let P := (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))
  let adj := sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}
  let s := fun U => (d.app U PUnit.unit).val
  have hs {U V : X.Etaleᵒᵖ} (g : U ⟶ V) : E.obj.map g (s U) = s V :=
    by
      have hd := ConcreteCategory.congr_hom (d.naturality g) PUnit.unit
      exact congrArg Subtype.val hd.symm
  let f := Stacks.Cohomology.Torsors.morphismOfSectionFamily E.obj s hs
  have hf : f ≫ p.hom = toSheafify X.smallEtaleTopology P := by
    apply NatTrans.ext
    funext U
    apply Stacks.Cohomology.Torsors.liftedInt_hom_ext
    change p.hom.app U (f.app U ⟨1⟩) = (toSheafify X.smallEtaleTopology P).app U ⟨1⟩
    unfold f
    rw [Stacks.Cohomology.Torsors.morphismOfSectionFamily_one]
    exact (d.app U PUnit.unit).property
  refine ⟨(adj.homEquiv P E).symm f, ?_⟩
  apply (adj.homEquiv P _).injective
  exact (adj.homEquiv_naturality_right ((adj.homEquiv P E).symm f) p).trans
    ((congrArg (· ≫ p.hom) ((adj.homEquiv P E).apply_symm_apply f)).trans
      (hf.trans (Category.comp_id _).symm))

/-- A splitting gives a section of the actual fiber over `1`. -/
def integerFiberSectionOfSection
    (s : (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ E) (hs : s ≫ p = 𝟙 _) :
    (Functor.const X.Etaleᵒᵖ).obj PUnit ⟶
      (extensionFiber (ShortComplex.mk i p h) (integerUnitSection X)).obj where
  app U := ↾fun _ => ⟨s.hom.app U ((integerUnitSection X).app U PUnit.unit), by
    have hh := ConcreteCategory.congr_hom
      (congrArg (fun k => k.hom.app U) hs) ((integerUnitSection X).app U PUnit.unit)
    exact hh⟩
  naturality U V f := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    have hn := ConcreteCategory.congr_hom (s.hom.naturality f)
      ((integerUnitSection X).app U PUnit.unit)
    have ht := ConcreteCategory.congr_hom ((integerUnitSection X).naturality f) PUnit.unit
    exact (congrArg (s.hom.app V) ht).trans hn

/-- The actual extension class is zero precisely when its fiber over `1` has
a global section. -/
theorem extClass_eq_zero_iff_integerFiber_section (hs : (ShortComplex.mk i p h).ShortExact) :
    ShortComplex.ShortExact.extClass.{u} hs = 0 ↔ Nonempty ((Functor.const X.Etaleᵒᵖ).obj PUnit ⟶
      (extensionFiber (ShortComplex.mk i p h) (integerUnitSection X)).obj) := by
  rw [extClass_eq_zero_iff_exists_section]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨integerFiberSectionOfSection i p h s hs⟩
  · rintro ⟨d⟩
    exact exists_section_of_integerFiber_section i p h d

end EtaleFundamentalGroups.Cohomology
