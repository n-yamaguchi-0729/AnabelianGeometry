/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Morphisms.AffineAnd
public import StacksFrontier.AlgebraicGeometry.FiniteEtaleColimits.CoequalizerBaseChange
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.ForgetfulFunctors
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.CategoryTheory.Limits.MorphismProperty
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleConnectedObjects

/-!
# The finite étale category on the Stacks morphism property

The bundled predicate supplies typeclass instances for finiteness and
étaleness. Changing the predicate on the over-category gives the Stacks
functors on the same schemes and arrows.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits

namespace RingHom

/-- The Stacks condition on an algebra map in terms of étaleness and module finiteness. -/
lemma finiteEtale_algebraMap_iff {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] :
    (algebraMap R S).FiniteEtale ↔ Algebra.Etale R S ∧ Module.Finite R S := by
  rw [RingHom.FiniteEtale, RingHom.finite_algebraMap, RingHom.etale_algebraMap]
  exact and_comm

end RingHom

namespace AlgebraicGeometry

/-- A certificate of the Stacks property for the implicit argument of `IsFiniteEtale`. -/
class FiniteEtaleWitness {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop where
  /-- The data witnessing finite étaleness. -/
  out : finiteEtale f

instance (priority := low) {X Y : Scheme.{u}} {f : X ⟶ Y}
    [IsFinite f] [Etale f] : FiniteEtaleWitness f :=
  ⟨⟨inferInstance, inferInstance⟩⟩

/-- The Stacks morphism property `finiteEtale` packaged for typeclass search. -/
class IsFiniteEtale {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop where
  of_witness ::
  /-- The underlying finite étale morphism property. -/
  [witness : FiniteEtaleWitness f]

theorem isFiniteEtale_iff {X Y : Scheme.{u}} (f : X ⟶ Y) :
    IsFiniteEtale f ↔ IsFinite f ∧ Etale f :=
  ⟨fun h ↦ h.witness.out, fun h ↦ @IsFiniteEtale.of_witness X Y f ⟨h⟩⟩

namespace IsFiniteEtale

open MorphismProperty

/-- Use a proof of the Stacks morphism property as a finite étale instance. -/
theorem of_stacks {X Y : Scheme.{u}} {f : X ⟶ Y} (h : finiteEtale f) : IsFiniteEtale f :=
  (isFiniteEtale_iff f).2 h

/-- The Stacks property of a morphism with a finite étale instance. -/
theorem «stacks» {X Y : Scheme.{u}} {f : X ⟶ Y} [h : IsFiniteEtale f] : finiteEtale f :=
  (isFiniteEtale_iff f).1 h

instance toIsFinite {X Y : Scheme.{u}} {f : X ⟶ Y} [h : IsFiniteEtale f] : IsFinite f :=
  h.stacks.1

instance toEtale {X Y : Scheme.{u}} {f : X ⟶ Y} [h : IsFiniteEtale f] : Etale f :=
  h.stacks.2

/-- Compatibility constructor for callers with separate finiteness and étaleness instances. -/
abbrev mk {X Y : Scheme.{u}} {f : X ⟶ Y} [toIsFinite : IsFinite f] [toEtale : Etale f] :
    IsFiniteEtale f :=
  of_stacks ⟨toIsFinite, toEtale⟩

lemma eq_inf :
    (@IsFiniteEtale : MorphismProperty Scheme.{u}) = finiteEtale := by
  apply MorphismProperty.ext
  intro X Y f
  exact isFiniteEtale_iff f

lemma SpecMap_iff {R S : CommRingCat.{u}} {f : R ⟶ S} :
    IsFiniteEtale (Spec.map f) ↔ f.hom.FiniteEtale := by
  rw [isFiniteEtale_iff]
  exact and_congr (IsFinite.SpecMap_iff f) (HasRingHomProperty.Spec_iff (P := @Etale))

instance : ContainsIdentities (@IsFiniteEtale : MorphismProperty Scheme.{u}) :=
  eq_inf.symm ▸ (inferInstance : ContainsIdentities (finiteEtale : MorphismProperty Scheme.{u}))

instance : IsStableUnderComposition (@IsFiniteEtale : MorphismProperty Scheme.{u}) :=
  eq_inf.symm ▸
    (inferInstance : IsStableUnderComposition (finiteEtale : MorphismProperty Scheme.{u}))

instance : IsMultiplicative (@IsFiniteEtale : MorphismProperty Scheme.{u}) where

instance : IsStableUnderBaseChange (@IsFiniteEtale : MorphismProperty Scheme.{u}) :=
  eq_inf.symm ▸
    (inferInstance : IsStableUnderBaseChange (finiteEtale : MorphismProperty Scheme.{u}))

instance : HasOfPostcompProperty
    (@IsFiniteEtale : MorphismProperty Scheme.{u})
    (@IsFiniteEtale : MorphismProperty Scheme.{u}) :=
  eq_inf.symm ▸ (inferInstance : HasOfPostcompProperty
    (finiteEtale : MorphismProperty Scheme.{u}) finiteEtale)

instance : HasAffineProperty
    (@IsFiniteEtale : MorphismProperty Scheme.{u})
    (affineAnd RingHom.FiniteEtale) := by
  let P : MorphismProperty Scheme.{u} := finiteEtale
  have hFiniteAffine : HasAffineProperty (@IsFinite : MorphismProperty Scheme.{u})
      (affineAnd RingHom.Finite) :=
    (HasAffineProperty.affineAnd_iff _ RingHom.finite_respectsIso
      RingHom.finite_localizationPreserves.away RingHom.finite_ofLocalizationSpan).mpr
      fun _ ↦ by simp only [isFinite_iff]
  have hLocalFinite : IsZariskiLocalAtTarget (@IsFinite : MorphismProperty Scheme.{u}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget @IsFinite _ hFiniteAffine
  have hLocalEtale : IsZariskiLocalAtTarget (@Etale : MorphismProperty Scheme.{u}) :=
    @HasRingHomProperty.instIsZariskiLocalAtTarget @Etale RingHom.Etale
      Etale.instHasRingHomPropertyEtale
  have hP : IsZariskiLocalAtTarget P :=
    @MorphismProperty.IsLocalAtTarget.inf _ _ _ @IsFinite @Etale hLocalFinite hLocalEtale
  have hAffine : affineAnd RingHom.FiniteEtale = AffineTargetMorphismProperty.of P := by
    ext X Y f _
    change IsAffine X ∧ f.appTop.hom.Finite ∧ f.appTop.hom.Etale ↔ IsFinite f ∧ Etale f
    have hFinite : IsFinite f ↔ affineAnd RingHom.Finite f :=
      @HasAffineProperty.iff_of_isAffine @IsFinite _ hFiniteAffine _ _ f inferInstance
    constructor
    · rintro ⟨hX, hf, he⟩
      let : IsAffine X := hX
      exact ⟨hFinite.mpr ⟨hX, hf⟩,
        (HasRingHomProperty.iff_of_isAffine (P := @Etale) (f := f)).mpr he⟩
    · rintro ⟨hf, he⟩
      obtain ⟨hX, hfin⟩ := hFinite.mp hf
      let : IsAffine X := hX
      exact ⟨hX, hfin,
        (HasRingHomProperty.iff_of_isAffine (P := @Etale) (f := f)).mp he⟩
  have h : HasAffineProperty P (affineAnd RingHom.FiniteEtale) :=
    (HasAffineProperty.iff (P := P) (Q := affineAnd RingHom.FiniteEtale)).mpr ⟨hP, hAffine⟩
  exact eq_inf.symm ▸ h

instance {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [IsFiniteEtale f] [IsFiniteEtale g] :
    IsFiniteEtale (f ≫ g) :=
  MorphismProperty.comp_mem (@IsFiniteEtale : MorphismProperty Scheme.{u})
    f g ‹IsFiniteEtale f› ‹IsFiniteEtale g›

lemma mono_iff {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFiniteEtale f] :
    Mono f ↔ IsOpenImmersion f ∧ IsClosedImmersion f := by
  constructor
  · intro hf
    let : Mono f := hf
    exact ⟨IsOpenImmersion.of_flat_of_mono f,
      (IsClosedImmersion.iff_isFinite_and_mono f).mpr ⟨inferInstance, hf⟩⟩
  · rintro ⟨ho, _⟩
    let : IsOpenImmersion f := ho
    infer_instance

end IsFiniteEtale

/-- Finite étale schemes over `X` presented with the bundled predicate
`IsFiniteEtale`. The equivalence `FiniteEtale.equivStacks` identifies this
presentation with the Stacks category without changing the underlying maps. -/
def FiniteEtale (X : Scheme.{u}) : Type _ :=
  MorphismProperty.Over
    (@IsFiniteEtale : MorphismProperty Scheme.{u})
    (⊤ : MorphismProperty Scheme.{u}) X

namespace FiniteEtale

variable (X : Scheme.{u})

instance : Category.{u} (FiniteEtale X) :=
  MorphismProperty.Comma.instCategory (𝟭 Scheme) (Functor.fromPUnit X)
    (@IsFiniteEtale : MorphismProperty Scheme.{u}) ⊤ ⊤

/-- The finite étale category dictionary on its `MorphismProperty.Over` presentation. -/
abbrev finiteEtaleOverCategory (X : Scheme.{u}) :
    Category (MorphismProperty.Over
      (@IsFiniteEtale : MorphismProperty Scheme.{u})
      (⊤ : MorphismProperty Scheme.{u}) X) :=
  instCategory X

attribute [local instance] finiteEtaleOverCategory

/-- Finite étale covers have pullbacks along every scheme morphism. -/
theorem finiteEtaleHasPullbacksAlong
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.HasPullbacksAlong
      (@IsFiniteEtale : MorphismProperty Scheme.{u}) f :=
  IsFiniteEtale.eq_inf.symm ▸
    (inferInstance : MorphismProperty.HasPullbacksAlong
      (finiteEtale : MorphismProperty Scheme.{u}) f)

/-- A pullback of a finite étale cover along any scheme morphism is finite étale. -/
theorem finiteEtaleIsStableUnderBaseChangeAlong
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.IsStableUnderBaseChangeAlong
      (@IsFiniteEtale : MorphismProperty Scheme.{u}) f :=
  IsFiniteEtale.eq_inf.symm ▸
    (inferInstance : MorphismProperty.IsStableUnderBaseChangeAlong
      (finiteEtale : MorphismProperty Scheme.{u}) f)

/-- Change from the bundled finite étale condition to the Stacks morphism property.
The underlying schemes, structural maps and morphisms are carried over verbatim. -/
def equivStacks : FiniteEtale X ≌ FiniteEtaleOver X where
  functor := MorphismProperty.Over.changeProp X (le_of_eq IsFiniteEtale.eq_inf) le_rfl
  inverse := MorphismProperty.Over.changeProp X (le_of_eq IsFiniteEtale.eq_inf.symm) le_rfl
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- The forgetful functor from schemes finite étale over `X` to schemes over `X`. -/
def forget : FiniteEtale X ⥤ Over X :=
  (equivStacks X).functor ⋙ finiteEtaleOverForgetOver X

/-- The forgetful functor from schemes finite étale over `X` to schemes over `X` is fully
faithful. -/
def forgetFullyFaithful : (FiniteEtale.forget X).FullyFaithful :=
  (MorphismProperty.Comma.fullyFaithfulChangeProp (Q := ⊤) (W := ⊤)
    (Functor.id Scheme) (Functor.fromPUnit X) (le_of_eq IsFiniteEtale.eq_inf)).comp
      (MorphismProperty.Comma.forgetFullyFaithful
        (Functor.id Scheme) (Functor.fromPUnit X) finiteEtale)

instance : (FiniteEtale.forget X).Full :=
  (forgetFullyFaithful X).full
instance : (FiniteEtale.forget X).Faithful :=
  (forgetFullyFaithful X).faithful

instance (f : FiniteEtale X) : IsFiniteEtale f.hom := f.prop

instance : HasTerminal (FiniteEtale X) :=
  Adjunction.hasLimitsOfShape_of_equivalence (equivStacks X).functor

instance : HasPullbacks (FiniteEtale X) :=
  Adjunction.hasLimitsOfShape_of_equivalence (equivStacks X).functor

instance : HasFiniteColimits (FiniteEtale X) where
  out _ _ _ := Adjunction.hasColimitsOfShape_of_equivalence (equivStacks X).functor

instance (f g : FiniteEtale X) (i : f ⟶ g) : IsFiniteEtale i.hom.left := by
  have hcomp : finiteEtale (i.hom.left ≫ g.hom) :=
    (MorphismProperty.Over.w i).symm ▸ f.prop.stacks
  exact IsFiniteEtale.of_stacks
    (MorphismProperty.of_postcomp finiteEtale (W' := finiteEtale) _ _ g.prop.stacks hcomp)

lemma mono_iff (f g : FiniteEtale X) (i : f ⟶ g) :
    Mono i ↔ IsOpenImmersion i.hom.left ∧ IsClosedImmersion i.hom.left := by
  let F : FiniteEtale X ⥤ Scheme.{u} := (equivStacks X).functor ⋙ finiteEtaleOverForget X
  refine Iff.trans ?_ (IsFiniteEtale.mono_iff i.hom.left)
  constructor
  · intro hi
    let : Mono ((equivStacks X).functor.map i) := (equivStacks X).functor.map_mono i
    exact AlgebraicGeometry.mono_left_of_mono ((equivStacks X).functor.map i)
  · intro hi
    exact F.mono_of_mono_map (show Mono (F.map i) from hi)

variable {X}

/-- Base change of finite étale schemes along `f`. -/
abbrev pullback {Y : Scheme.{u}} (f : X ⟶ Y) : FiniteEtale Y ⥤ FiniteEtale X :=
  (equivStacks Y).functor ⋙ finiteEtaleBaseChange f ⋙ (equivStacks X).inverse

/-- A finite étale morphism `f : T ⟶ X` viewed as an object of `FiniteEtale X`. -/
def mk {T : Scheme.{u}} (f : T ⟶ X) [IsFiniteEtale f] : FiniteEtale X :=
  (equivStacks X).inverse.obj (MorphismProperty.Over.mk
    (P := (finiteEtale : MorphismProperty Scheme.{u})) ⊤ f
    IsFiniteEtale.stacks)

@[simp]
lemma mk_hom {T : Scheme.{u}} (f : T ⟶ X) [IsFiniteEtale f] : (mk f).hom = f :=
  rfl

@[simp]
lemma mk_left {T : Scheme.{u}} (f : T ⟶ X) [IsFiniteEtale f] : (mk f).left = T :=
  rfl

instance {Y : Scheme.{u}} (f : X ⟶ Y) :
    PreservesFiniteColimits (pullback f) := by
  let : PreservesFiniteColimits (finiteEtaleBaseChange f) :=
    Stacks.FundamentalGroup.preservesFiniteColimits_finiteEtaleBaseChange f
  let : PreservesFiniteColimits (finiteEtaleBaseChange f ⋙ (equivStacks X).inverse) :=
    comp_preservesFiniteColimits _ _
  exact comp_preservesFiniteColimits (equivStacks Y).functor _

end FiniteEtale

end AlgebraicGeometry
