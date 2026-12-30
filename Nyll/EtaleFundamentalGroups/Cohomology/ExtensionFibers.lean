/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.H1Extensions
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.CategoryTheory.Sites.Whiskering
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Torsors.FirstCohomology.FiberTorsor

/-!
# Fibers of extensions of étale abelian sheaves

The inverse image of a global section of the quotient of a short exact
sequence is an actual sheaf of sets. It has sections étale locally, and any
section identifies that fiber with the kernel by translation. These are the
local torsor constructions for the comparison with degree-one cohomology.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace EtaleFundamentalGroups.Cohomology

variable {X : Scheme.{u}} (S : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}))
  (t : (Functor.const X.Etaleᵒᵖ).obj PUnit ⟶ S.X₃.obj ⋙ forget AddCommGrpCat.{u})

private lemma section_naturality {U V : X.Etaleᵒᵖ} (f : U ⟶ V) :
    S.X₃.obj.map f (t.app U PUnit.unit) = t.app V PUnit.unit := by
  exact (ConcreteCategory.congr_hom (t.naturality f) PUnit.unit).symm

/-- The sectionwise fiber of the quotient map over a global section. -/
abbrev extensionFiberSubfunctor : Subfunctor (S.X₂.obj ⋙ forget AddCommGrpCat.{u}) where
  obj U := {e | S.g.hom.app U e = t.app U PUnit.unit}
  map {U V} f e he := by
    change S.g.hom.app V (S.X₂.obj.map f e) = t.app V PUnit.unit
    have hn := ConcreteCategory.congr_hom (S.g.hom.naturality f) e
    change S.g.hom.app V (S.X₂.obj.map f e) =
      S.X₃.obj.map f (S.g.hom.app U e) at hn
    exact hn.trans ((congrArg (S.X₃.obj.map f) he).trans (section_naturality S t f))

/-- Equality with a fixed quotient section is local, so the sectionwise fiber
is a sheaf, not merely a presheaf. -/
theorem extensionFiber_isSheaf :
    Presheaf.IsSheaf X.smallEtaleTopology (extensionFiberSubfunctor S t).toFunctor := by
  rw [isSheaf_iff_isSheaf_of_type]
  have hE : Presieve.IsSheaf X.smallEtaleTopology (S.X₂.obj ⋙ forget AddCommGrpCat.{u}) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((sheafCompose X.smallEtaleTopology (forget AddCommGrpCat.{u})).obj S.X₂).property
  have hZ : Presieve.IsSheaf X.smallEtaleTopology (S.X₃.obj ⋙ forget AddCommGrpCat.{u}) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((sheafCompose X.smallEtaleTopology (forget AddCommGrpCat.{u})).obj S.X₃).property
  apply (Subfunctor.isSheaf_iff _ hE).mpr
  intro U e hcov
  change S.g.hom.app U e = t.app U PUnit.unit
  apply (hZ _ hcov).isSeparatedFor.ext
  intro V f hf
  change S.X₃.obj.map f.op (S.g.hom.app U e) =
    S.X₃.obj.map f.op (t.app U PUnit.unit)
  have hn := ConcreteCategory.congr_hom (S.g.hom.naturality f.op) e
  change S.g.hom.app (op V) (S.X₂.obj.map f.op e) =
    S.X₃.obj.map f.op (S.g.hom.app U e) at hn
  exact hn.symm.trans (hf.trans (section_naturality S t f.op).symm)

/-- The actual étale sheaf obtained as the inverse image of the quotient section. -/
abbrev extensionFiber : Sheaf X.smallEtaleTopology (Type u) :=
  ⟨(extensionFiberSubfunctor S t).toFunctor, extensionFiber_isSheaf S t⟩

/-- Translation by a chosen lift is bijective from the kernel sections to the
fiber. The inverse is supplied by the actual kernel universal property. -/
theorem extensionFiber_translation_bijective (hS : S.ShortExact) (U : X.Etaleᵒᵖ)
    (e : {b : S.X₂.obj.obj U // S.g.hom.app U b = t.app U PUnit.unit}) :
    Function.Bijective (fun a : S.X₁.obj.obj U =>
      (⟨S.f.hom.app U a + e.val, by
        rw [map_add, Stacks.Cohomology.Torsors.shortComplex_sections_zero S U a, zero_add]
        exact e.property⟩ : {b : S.X₂.obj.obj U // S.g.hom.app U b = t.app U PUnit.unit})) := by
  obtain ⟨hi, hlift⟩ := Stacks.Cohomology.Torsors.shortExact_sections_left_exact S hS U
  constructor
  · intro a b hab
    exact hi (add_right_cancel (congrArg Subtype.val hab))
  · intro z
    have hz : S.g.hom.app U (z.val - e.val) = 0 := by
      rw [map_sub, z.property, e.property, sub_self]
    obtain ⟨a, ha⟩ := hlift (z.val - e.val) hz
    refine ⟨a, Subtype.ext ?_⟩
    change S.f.hom.app U a + e.val = z.val
    exact (congrArg (fun q => q + e.val) ha).trans (sub_add_cancel z.val e.val)

end EtaleFundamentalGroups.Cohomology
