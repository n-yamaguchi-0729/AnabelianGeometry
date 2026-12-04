/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ProjectiveLine.ConfigurationScalarExtension
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.PointedRationalModelPreimage
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGalois

/-! # The retained arithmetic comparison for a scalar-extended punctured line -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open ProCGroups ProCGroups.ProC
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.ProjectiveLine

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- Changing the chosen separable closure only changes the arithmetic labeling
of the same pointed fundamental group by a continuous isomorphism. -/
theorem exists_arithmeticFundamentalGroupHom_closureEquiv
    (k K L : Type u) [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [IsSepClosure k K] [IsSepClosure k L]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    ∃ e : Gal(K/k) ≃ₜ* Gal(L/k), ∀ z : π₁ᵉᵗ(x),
      arithmeticFundamentalGroupHom k L f x z = e (arithmeticFundamentalGroupHom k K f x z) := by
  let : IsSepClosed K := IsSepClosure.sep_closed k
  let : IsSepClosed L := IsSepClosure.sep_closed k
  let a : Gal(K/k) ≃ₜ* Aut (fib k K) := suppliedGaloisEquivFundamentalGroup k K
  let b : Gal(L/k) ≃ₜ* Aut (fib k L) := suppliedGaloisEquivFundamentalGroup k L
  let s : fiber (x ≫ f) ≅ fib k K := (nonempty_fiber_iso (x ≫ f) (ξ k K)).some
  let t : fiber (x ≫ f) ≅ fib k L := (nonempty_fiber_iso (x ≫ f) (ξ k L)).some
  let e := (a.trans (continuousConjAut (s.symm ≪≫ t))).trans b.symm
  refine ⟨e, fun z => ?_⟩
  let w := fundamentalGroupHom f x z
  change b.symm (continuousConjAut t w) =
    b.symm (continuousConjAut (s.symm ≪≫ t) (a (a.symm (continuousConjAut s w))))
  rw [a.apply_symm_apply]
  apply congrArg b.symm
  have hcomp : s ≪≫ (s.symm ≪≫ t) = t := by
    rw [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  change t.conjAut w = (s.symm ≪≫ t).conjAut (s.conjAut w)
  exact (congrArg (fun v : fiber (x ≫ f) ≅ fib k L => v.conjAut w) hcomp.symm).trans
    (Iso.trans_conjAut s (s.symm ≪≫ t) w)

end AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

local instance compactSplitModelArithmeticKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

/-- The marked arithmetic group of the scalar-extended punctured line,
using the new field's algebraic closure, is the original literal preimage
over that field's fixing subgroup. -/
theorem exists_rationalConfigurationMetabelianConstantPreimage
    (k κ : Type) [Field k] [Field κ] [CharZero k] [Algebra k κ] [IsSepClosure k κ]
    (E : IntermediateField k κ) [FiniteDimensional k E]
    (s : Finset (Projectivization k (k × k)))
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ (rationalConfigurationOpen s : Scheme))
    (y : Spec (.of Λ) ⟶
      (rationalConfigurationOpen (configurationScalarExtension k E s) : Scheme))
    (p : ℕ) [Fact p.Prime] :
    let f := (rationalConfigurationOpen s).ι ≫ π k 1
    let g := (rationalConfigurationOpen (configurationScalarExtension k E s)).ι ≫ π E 1
    let r := arithmeticProPMetabelianProjection p (arithmeticFundamentalGroupHom k κ f x)
    let a := arithmeticProPMetabelianProjection p
      (arithmeticFundamentalGroupHom E (AlgebraicClosure E) g y)
    let H := (nativeConstantCoverFixingGroup k κ E).toSubgroup
    ∃ j : Gal(AlgebraicClosure E/E) →ₜ* Gal(κ/k), Function.Injective j ∧
      Nonempty (MarkedModelPreimage r a.toMonoidHom H j.toMonoidHom) := by
  intro f g r a H
  let : IsSepClosed κ := IsSepClosure.sep_closed k
  let : IsSepClosure E κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  have : IsFiniteEtale (Spec.algebraMap k E) := constantField_specMap_isFiniteEtale k E
  have : GeometricallyConnected f := rationalConfigurationOpen_geometricallyConnected k s
  have : ConnectedSpace (rationalConfigurationOpen s : Scheme) :=
    GeometricallyConnected.connectedSpace_of_subsingleton f
  let T := configurationScalarExtension k E s
  let J := rationalConfigurationScalarExtensionIso k E s
  obtain ⟨_, D, _⟩ := exists_nativeRationalModelPreimage k κ E p f x T J
    (rationalConfigurationScalarExtensionIso_hom_base k E s) y
  let q₀ := arithmeticFundamentalGroupHom E (AlgebraicClosure E) g y
  let q₁ := arithmeticFundamentalGroupHom E κ g y
  obtain ⟨e, he⟩ :=
    exists_arithmeticFundamentalGroupHom_closureEquiv E (AlgebraicClosure E) κ g y
  let e₀ := ContinuousMonoidHom.toContinuousMonoidHom e
  let j := (nativeConstantCoverRestriction k κ E).comp e₀
  let b := arithmeticProPMetabelianCongrOfBaseEmbedding p (ContinuousMulEquiv.refl _)
    q₀ q₁ e₀ e.injective he
  refine ⟨j, (nativeConstantCoverRestriction_injective k κ E).comp e.injective, ⟨?_⟩⟩
  refine ⟨b.trans D.equiv, fun z => ?_⟩
  have hz := arithmeticProPMetabelianCongrOfBaseEmbedding_projection p
    (ContinuousMulEquiv.refl _) q₀ q₁ e₀ e.injective he z
  exact (D.label (b z)).trans (congrArg (nativeConstantCoverRestriction k κ E) hz)

end AnabelianGeometry.WeightFiltration
