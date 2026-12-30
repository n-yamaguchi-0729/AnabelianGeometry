/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.H1FiniteCover

public import Nyll.EtaleFundamentalGroups.Cohomology.ExtensionComparison
public import Nyll.EtaleFundamentalGroups.Cohomology.ExtensionMonodromy
public import Nyll.EtaleFundamentalGroups.Cohomology.ExtensionVanishing
public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberIso
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.Basic.ExtOneAndVanishing

/-!
# The comparison character of an actual degree-one étale cohomology class

Every derived étale cohomology class with finite constant abelian coefficients
defines a continuous character of the actual étale fundamental group.
Comparison of extension representatives proves that the character is canonical.
Its vanishing detects the zero cohomology class. Additivity and surjectivity are
separate comparison results, not assumed in this construction.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe u

namespace EtaleFundamentalGroups.Cohomology

attribute [local instance] smallEtaleHasExt

variable {X : Scheme.{u}} [ConnectedSpace X] (A : AddCommGrpCat.{u}) [Finite A]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)

/-- Every degree-one class has a character computed by any extension representative. -/
theorem exists_character_of_h1
    (a : Sheaf.H.{u} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) 1) :
    let : TopologicalSpace (Multiplicative A) := ⊥
    ∃ χ : Aut (FiniteEtale.fiber ξ) →ₜ* Multiplicative A,
      ∀ (E : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
        (i : (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A ⟶ E)
        (p : E ⟶ (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ))) (h : i ≫ p = 0)
        (hs : (ShortComplex.mk i p h).ShortExact), hs.extClass = a →
          χ = extensionMonodromyCharacter A i p h hs (integerUnitSection X) ξ := by
  intro sharedOwner1
  obtain ⟨E, i, p, h, hs, ha⟩ := exists_h1_extension X _ a
  refine ⟨extensionMonodromyCharacter A i p h hs (integerUnitSection X) ξ, ?_⟩
  intro E' i' p' h' hs' ha'
  obtain ⟨e, hi, hp⟩ :=
    ((Ext.extClass_surjective_and_eq_iff_iso_and_baerSum.{u}
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) _ _).2.1
      E E' i p h i' p' h' hs hs').mp (ha.trans ha'.symm)
  exact extensionMonodromyCharacter_eq_of_comparison A i p h hs
    (integerUnitSection X) ξ i' p' h' hs' e.hom hi hp

/-- The canonical continuous fundamental-group character of a class in the
existing derived-functor étale cohomology with finite constant coefficients. -/
def h1Character
    (a : Sheaf.H.{u} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) 1) :
    let : TopologicalSpace (Multiplicative A) := ⊥
    Aut (FiniteEtale.fiber ξ) →ₜ* Multiplicative A :=
  (exists_character_of_h1 A ξ a).choose

/-- The canonical character can be computed from any actual extension
representative; it is independent of all choices made to construct one. -/
theorem h1Character_extClass
    {E : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (i : (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A ⟶ E)
    (p : E ⟶ (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))) (h : i ≫ p = 0)
    (hs : (ShortComplex.mk i p h).ShortExact) :
    let : TopologicalSpace (Multiplicative A) := ⊥
    h1Character A ξ hs.extClass =
      extensionMonodromyCharacter A i p h hs (integerUnitSection X) ξ :=
  (exists_character_of_h1 A ξ hs.extClass).choose_spec E i p h hs rfl

/-- The actual finite-coefficient derived H¹ character is natural in the
geometric base point, through any isomorphism of the actual fiber functors. -/
theorem h1Character_basePoint
    {Ω' : Type u} [Field Ω'] [IsSepClosed Ω'] (η : Spec (.of Ω') ⟶ X)
    (τ : FiniteEtale.fiber ξ ≅ FiniteEtale.fiber η)
    (a : Sheaf.H.{u} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) 1) :
    let : TopologicalSpace (Multiplicative A) := ⊥
    (h1Character A η a).comp (ContinuousMonoidHom.ofClass
      (PreGaloisCategory.continuousConjAut τ)) = h1Character A ξ a := by
  intro sharedOwner1
  obtain ⟨E, i, p, h, hs, ha⟩ := exists_h1_extension X _ a
  rw [← ha, h1Character_extClass A η i p h hs, h1Character_extClass A ξ i p h hs]
  exact extensionMonodromyCharacter_basePoint A i p h hs (integerUnitSection X) ξ η τ

/-- The canonical character is trivial exactly for the zero cohomology class. -/
theorem h1Character_eq_one_iff
    (a : Sheaf.H.{u} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) 1) :
    let : TopologicalSpace (Multiplicative A) := ⊥
    h1Character A ξ a = 1 ↔ a = 0 := by
  intro sharedOwner1
  obtain ⟨E, i, p, h, hs, ha⟩ := exists_h1_extension X _ a
  rw [← ha, h1Character_extClass A ξ i p h hs]
  exact extensionMonodromyCharacter_eq_one_iff A i p h hs ξ

/-- The same comparison character on the actual quotient by the closed
commutator subgroup of the étale fundamental group. -/
def h1AbelianCharacter
    (a : Sheaf.H.{u} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) 1) :
    let : TopologicalSpace (Multiplicative A) := ⊥
    TopologicalAbelianization (Aut (FiniteEtale.fiber ξ)) →ₜ* Multiplicative A := by
  intro sharedDefinitionOwner1
  have : DiscreteTopology (Multiplicative A) := ⟨rfl⟩
  exact ProCGroups.Abelian.TopologicalAbelianization.lift (h1Character A ξ a)

/-- Evaluation after the abelianization quotient recovers the actual H¹ character. -/
theorem h1AbelianCharacter_apply_mk
    (a : Sheaf.H.{u} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) 1)
    (g : Aut (FiniteEtale.fiber ξ)) :
    h1AbelianCharacter A ξ a
      (ProCGroups.Abelian.TopologicalAbelianization.mk (Aut (FiniteEtale.fiber ξ)) g) =
        h1Character A ξ a g := by
  let : TopologicalSpace (Multiplicative A) := ⊥
  have : DiscreteTopology (Multiplicative A) := ⟨rfl⟩
  exact ProCGroups.Abelian.TopologicalAbelianization.lift_apply_mk (h1Character A ξ a) g

end EtaleFundamentalGroups.Cohomology
