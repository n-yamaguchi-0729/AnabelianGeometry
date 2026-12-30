/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Nyll.SchemeTheory.FiniteEtale.Geometry
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.NeighborhoodsStalksPoints.StalksTestMaps
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleLimits
import Mathlib.Algebra.Group.Shrink
import Mathlib.Data.Fintype.Shrink
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.ScalarExtensionSplitting

/-!
# Finite étale covers and their fiber functors

Over any scheme, a monomorphism of finite étale covers splits off its open
complement. Over a connected scheme, pullback to a separably closed field
followed by taking points supplies the fiber functor.
-/


@[expose] public section

universe u

noncomputable section

open CategoryTheory Limits


namespace AlgebraicGeometry

namespace FiniteEtale

variable (X : Scheme.{u})

/-- Finite group quotients and complementary subcovers give the pre-Galois
structure on finite étale covers. -/
instance (X : Scheme.{u}) : PreGaloisCategory (FiniteEtale X) where
  hasQuotientsByFiniteGroups := by
    intro G _ _
    let : Fintype (Shrink.{0} G) := Fintype.ofFinite _
    exact hasColimitsOfShape_of_equivalence
      (Shrink.mulEquiv : Shrink.{0} G ≃* G).toSingleObjEquiv
  monoInducesIsoOnDirectSummand {A B} i hi := by
    obtain ⟨hOpen, hClosed⟩ := (FiniteEtale.mono_iff X A B i).mp hi
    let : IsOpenImmersion i.hom.left := hOpen
    let : IsClosedImmersion i.hom.left := hClosed
    let U := Stacks.WeilCohomology.rangeComplement i.hom.left
    let : IsClosedImmersion U.ι := IsClosedImmersion.of_isPreimmersion U.ι (by
      rw [Scheme.Opens.range_ι]
      change IsClosed ((Set.range i.hom.left)ᶜ)
      exact (IsOpenImmersion.isOpen_range i.hom.left).isClosed_compl)
    let : IsFiniteEtale U.ι := IsFiniteEtale.of_stacks ⟨inferInstance, inferInstance⟩
    let D := FiniteEtale.mk (U.ι ≫ B.hom)
    refine ⟨D, MorphismProperty.Over.homMk U.ι rfl, ⟨?_⟩⟩
    apply isColimitOfReflectsOfMapIsColimit (FiniteEtale.forget X)
    apply isColimitOfReflectsOfMapIsColimit (Over.forget X)
    change IsColimit (BinaryCofan.mk i.hom.left U.ι)
    exact (Stacks.WeilCohomology.nonempty_isColimit_rangeComplement i.hom.left).some

variable {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ X)
variable {X}

/-- Take the finite set of points of the Stacks base change along the field point. -/
def fiber : FiniteEtale X ⥤ FintypeCat :=
  pullback ξ ⋙ forgetScheme Ω

instance : PreservesFiniteLimits (pullback ξ) := by
  let : PreservesFiniteLimits (finiteEtaleBaseChange ξ) :=
    Stacks.FundamentalGroup.preservesFiniteLimits_finiteEtaleBaseChange ξ
  let : PreservesFiniteLimits
      (finiteEtaleBaseChange ξ ⋙ (equivStacks (Spec (.of Ω))).inverse) :=
    comp_preservesFiniteLimits _ _
  exact comp_preservesFiniteLimits (equivStacks X).functor _

instance [ConnectedSpace X] [IsSepClosed Ω] : (fiber ξ).ReflectsIsomorphisms :=
  reflectsIsomorphisms_comp (pullback ξ) (forgetScheme Ω)

instance [IsSepClosed Ω] : PreservesFiniteColimits (fiber ξ) :=
  comp_preservesFiniteColimits (pullback ξ) (forgetScheme Ω)

open PreGaloisCategory

/-- For a connected base and a separably closed field `Ω`, the chosen pullback
and point-set functors give a fiber functor at `ξ`. -/
instance fiberFunctor [ConnectedSpace X] [IsSepClosed Ω] : FiberFunctor (fiber ξ) := by
  have : PreservesFiniteLimits (fiber ξ) :=
    comp_preservesFiniteLimits (pullback ξ) (forgetScheme Ω)
  refine { preservesQuotientsByFiniteGroups := ?_ }
  intro G _ _
  let : Fintype (Shrink.{0} G) := Fintype.ofFinite _
  exact preservesColimitsOfShape_of_equiv
    (Shrink.mulEquiv : Shrink.{0} G ≃* G).toSingleObjEquiv (fiber ξ)

/-- An algebraic closure of a residue field supplies a fiber functor for the
finite étale covers of a connected scheme. -/
instance galoisCategory [ConnectedSpace X] : GaloisCategory (FiniteEtale X) where
  hasFiberFunctor := by
    let x : X := Classical.choice (inferInstance : Nonempty X)
    exact ⟨fiber (X.algClosedPoint x).hom, inferInstance⟩

/-- Automorphisms of the fiber functor at a field point, written as the
étale fundamental group at that point. -/
notation:arg "π₁ᵉᵗ" "(" x ")" => Aut (fiber x)


end AlgebraicGeometry.FiniteEtale
