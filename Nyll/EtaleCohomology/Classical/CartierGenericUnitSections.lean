/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.CartierGenericUnitLocalSections
public import Nyll.EtaleCohomology.Classical.MultiplicativeGroupPushforward
public import Nyll.EtaleCohomology.Sites.ZariskiGlobalSections
public import Nyll.EtaleCohomology.Sites.ZariskiRestriction
public import Nyll.SchemeTheory.Divisors.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Actual Cartier divisors as original generic-unit sections

The local equations furnished by an effective Cartier divisor have compatible
classes in the original generic-unit quotient. The genuine sheaf condition
glues them on the Zariski restriction of that quotient. The resulting native
H⁰ class is characterized by every actual affine local equation, independently
of the charts used in its construction.
-/

@[expose] public section

noncomputable section

universe u

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace

namespace EtaleCohomology

/-- Choose an affine local equation for an effective Cartier divisor at each point. -/
def effectiveCartierEquation
    {X : Scheme.{u}} [IsIntegral X] (D : Scheme.EffectiveCartierDivisor X) (x : X) :
    Σ U : X.affineOpens,
      {f : Γ(X, U.val) // x ∈ U.val ∧ f ≠ 0 ∧ D.val.ideal U = Ideal.span {f}} := by
  let U := Classical.choose (D.property x)
  have hU : ∃ (_hx : x ∈ U.val) (f : Γ(X, U.val)),
      IsRegular f ∧ D.val.ideal U = Ideal.span {f} := Classical.choose_spec (D.property x)
  have hx : x ∈ U.val := Classical.choose hU
  have hex : ∃ f : Γ(X, U.val), IsRegular f ∧ D.val.ideal U = Ideal.span {f} :=
    Classical.choose_spec hU
  let f := Classical.choose hex
  have hf : IsRegular f ∧ D.val.ideal U = Ideal.span {f} := Classical.choose_spec hex
  have : Nonempty U.val := ⟨⟨x, hx⟩⟩
  refine ⟨U, f, hx, ?_, hf.2⟩
  intro hzero
  apply (zero_ne_one : (0 : Γ(X, U.val)) ≠ 1)
  exact hf.1.left (by
    change f * (0 : Γ(X, U.val)) = f * (1 : Γ(X, U.val))
    rw [hzero, zero_mul, zero_mul])

/-- A chosen local equation gives a section of the original generic-unit quotient. -/
def effectiveCartierEquationSection
    {X : Scheme.{u}} [IsIntegral X] (D : Scheme.EffectiveCartierDivisor X) (x : X) :
    (etaleGenericUnitQuotient X).obj.obj
      (op ((opensToEtale X).obj (effectiveCartierEquation D x).1.val)) := by
  let e := effectiveCartierEquation D x
  have : Nonempty e.1.val := ⟨⟨x, e.2.property.1⟩⟩
  exact openSectionGenericUnitQuotient X e.1.val e.2.val e.2.property.2.1

/-- The quotient sections of the chosen local equations agree on overlaps. -/
theorem effectiveCartierEquationSections_compatible
    {X : Scheme.{u}} [IsIntegral X] (D : Scheme.EffectiveCartierDivisor X) :
    TopCat.Presheaf.IsCompatible
      ((etaleZariskiRestriction X AddCommGrpCat.{u}).obj
        (etaleGenericUnitQuotient X)).obj
      (fun x : X => (effectiveCartierEquation D x).1.val)
      (effectiveCartierEquationSection D) := by
  intro x y
  let e := effectiveCartierEquation D x
  let d := effectiveCartierEquation D y
  have : Nonempty e.1.val := ⟨⟨x, e.2.property.1⟩⟩
  have : Nonempty d.1.val := ⟨⟨y, d.2.property.1⟩⟩
  exact idealSheafGenerators_genericUnit_overlap X D.val e.1 d.1
    e.2.val d.2.val e.2.property.2.1 d.2.property.2.1
    e.2.property.2.2 d.2.property.2.2

/-- Glue the local equation classes, retaining their restriction identities. -/
def effectiveCartierGenericUnitGluing
    {X : Scheme.{u}} [IsIntegral X] (D : Scheme.EffectiveCartierDivisor X) :
    {s : ((etaleZariskiRestriction X AddCommGrpCat.{u}).obj
        (etaleGenericUnitQuotient X)).obj.obj (op (⊤ : X.Opens)) //
      ∀ x : X, ((etaleZariskiRestriction X AddCommGrpCat.{u}).obj
        (etaleGenericUnitQuotient X)).obj.map
          (homOfLE (show (effectiveCartierEquation D x).1.val ≤ ⊤ from le_top)).op s =
            effectiveCartierEquationSection D x} := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} X :=
    (etaleZariskiRestriction X AddCommGrpCat.{u}).obj (etaleGenericUnitQuotient X)
  let U : X → X.Opens := fun x => (effectiveCartierEquation D x).1.val
  have hcover : (⊤ : X.Opens) ≤ iSup U := by
    intro x hx
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨x, (effectiveCartierEquation D x).2.property.1⟩
  let h := F.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) hcover
    (effectiveCartierEquationSection D) (effectiveCartierEquationSections_compatible D)
  exact ⟨Classical.choose h, (Classical.choose_spec h).1⟩

/-- The global section obtained by actual sheaf gluing of the divisor's
actual local equations in the original quotient. -/
def effectiveCartierGenericUnitZariskiSection
    {X : Scheme.{u}} [IsIntegral X] (D : Scheme.EffectiveCartierDivisor X) :
    ((etaleZariskiRestriction X AddCommGrpCat.{u}).obj
      (etaleGenericUnitQuotient X)).obj.obj (op (⊤ : X.Opens)) :=
  (effectiveCartierGenericUnitGluing D).val

/-- Every genuine affine local equation computes the glued section.
No compatibility of chart choices is part of this theorem's input. -/
theorem effectiveCartierGenericUnitZariskiSection_restrict
    {X : Scheme.{u}} [IsIntegral X] (D : Scheme.EffectiveCartierDivisor X)
    (U : X.affineOpens) [Nonempty U.val] (f : Γ(X, U.val)) (hf : f ≠ 0)
    (hI : D.val.ideal U = Ideal.span {f}) :
    ((etaleZariskiRestriction X AddCommGrpCat.{u}).obj
      (etaleGenericUnitQuotient X)).obj.map (homOfLE (show U.val ≤ ⊤ from le_top)).op
        (effectiveCartierGenericUnitZariskiSection D) =
      openSectionGenericUnitQuotient X U.val f hf := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} X :=
    (etaleZariskiRestriction X AddCommGrpCat.{u}).obj (etaleGenericUnitQuotient X)
  apply TopCat.Presheaf.IsSheaf.section_ext F.property
  intro x hx
  let e := effectiveCartierEquation D x
  have : Nonempty e.1.val := ⟨⟨x, e.2.property.1⟩⟩
  refine ⟨U.val ⊓ e.1.val, inf_le_left, ⟨hx, e.2.property.1⟩, ?_⟩
  have he : F.obj.map (homOfLE (show e.1.val ≤ ⊤ from le_top)).op
      (effectiveCartierGenericUnitZariskiSection D) =
        openSectionGenericUnitQuotient X e.1.val e.2.val e.2.property.2.1 :=
    (effectiveCartierGenericUnitGluing D).property x
  have hover := idealSheafGenerators_genericUnit_overlap X D.val U e.1
    f e.2.val hf e.2.property.2.1 hI e.2.property.2.2
  calc
    F.obj.map (homOfLE (show U.val ⊓ e.1.val ≤ U.val from inf_le_left)).op
        (F.obj.map (homOfLE (show U.val ≤ ⊤ from le_top)).op
          (effectiveCartierGenericUnitZariskiSection D)) =
      F.obj.map (TopologicalSpace.Opens.infLERight U.val e.1.val).op
        (F.obj.map (homOfLE (show e.1.val ≤ ⊤ from le_top)).op
          (effectiveCartierGenericUnitZariskiSection D)) := by
            have hthin :
                (homOfLE (show U.val ≤ ⊤ from le_top)).op ≫
                    (homOfLE (show U.val ⊓ e.1.val ≤ U.val from inf_le_left)).op =
                  (homOfLE (show e.1.val ≤ ⊤ from le_top)).op ≫
                    (TopologicalSpace.Opens.infLERight U.val e.1.val).op :=
              Subsingleton.elim _ _
            simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using
              ConcreteCategory.congr_hom (congrArg F.obj.map hthin)
                (effectiveCartierGenericUnitZariskiSection D)
    _ = F.obj.map (TopologicalSpace.Opens.infLERight U.val e.1.val).op
        (openSectionGenericUnitQuotient X e.1.val e.2.val e.2.property.2.1) :=
      congrArg (F.obj.map (TopologicalSpace.Opens.infLERight U.val e.1.val).op) he
    _ = F.obj.map (homOfLE (show U.val ⊓ e.1.val ≤ U.val from inf_le_left)).op
        (openSectionGenericUnitQuotient X U.val f hf) := hover.symm

/-- The original global étale section represented by an actual effective
Cartier divisor. -/
def effectiveCartierGenericUnitSection
    {X : Scheme.{u}} [IsIntegral X] (D : Scheme.EffectiveCartierDivisor X) :
    (etaleGenericUnitQuotient X).obj.obj (op (Scheme.Etale.mk (𝟙 X))) :=
  (etaleZariskiGlobalSectionsIso X AddCommGrpCat.{u}
    (etaleGenericUnitQuotient X)).hom (effectiveCartierGenericUnitZariskiSection D)

/-- The effective Cartier divisor's native H⁰ class in the original
generic-unit quotient. -/
def effectiveCartierGenericUnitH0
    {X : Scheme.{u}} [IsIntegral X] (D : Scheme.EffectiveCartierDivisor X) :
    Sheaf.H.{u} (etaleGenericUnitQuotient X) 0 :=
  (Sheaf.H.equiv₀.{u} (etaleGenericUnitQuotient X)
    (MorphismProperty.Over.mkIdTerminal
      (show MorphismProperty Scheme.{u} from @Etale) X)).symm
        (effectiveCartierGenericUnitSection D)

/-- On the original small étale site the native H⁰ representative is
exactly the class of any actual affine equation for the divisor. -/
theorem effectiveCartierGenericUnitH0_section
    {X : Scheme.{u}} [IsIntegral X] (D : Scheme.EffectiveCartierDivisor X)
    (U : X.affineOpens) [Nonempty U.val] (f : Γ(X, U.val)) (hf : f ≠ 0)
    (hI : D.val.ideal U = Ideal.span {f}) :
    let hT := MorphismProperty.Over.mkIdTerminal
      (show MorphismProperty Scheme.{u} from @Etale) X
    (etaleGenericUnitQuotient X).obj.map
      (hT.from ((opensToEtale X).obj U.val)).op
        (Sheaf.H.equiv₀.{u} (etaleGenericUnitQuotient X) hT
          (effectiveCartierGenericUnitH0 D)) =
      openSectionGenericUnitQuotient X U.val f hf := by
  intro hT
  rw [effectiveCartierGenericUnitH0, AddEquiv.apply_symm_apply]
  let e := etaleZariskiGlobalSectionsIso X AddCommGrpCat.{u}
    (etaleGenericUnitQuotient X)
  let s := effectiveCartierGenericUnitZariskiSection D
  let j : (opensToEtale X).obj U.val ⟶ Scheme.Etale.mk (𝟙 X) :=
    MorphismProperty.Over.homMk
      (P := show MorphismProperty Scheme.{u} from @Etale) (Q := ⊤)
      U.val.ι (Category.comp_id U.val.ι)
  have ht : hT.from ((opensToEtale X).obj U.val) = j := hT.hom_ext _ _
  have hr := ConcreteCategory.congr_hom
    (etaleZariskiGlobalSectionsIso_inv_restrict X AddCommGrpCat.{u}
      (etaleGenericUnitQuotient X) U.val) (e.hom s)
  change ((etaleZariskiRestriction X AddCommGrpCat.{u}).obj
      (etaleGenericUnitQuotient X)).obj.map (homOfLE (show U.val ≤ ⊤ from le_top)).op
      (e.inv (e.hom s)) = (etaleGenericUnitQuotient X).obj.map j.op (e.hom s) at hr
  have hc : e.inv (e.hom s) = s := ConcreteCategory.congr_hom e.hom_inv_id s
  rw [hc] at hr
  rw [ht]
  exact hr.symm.trans (effectiveCartierGenericUnitZariskiSection_restrict D U f hf hI)

end EtaleCohomology
