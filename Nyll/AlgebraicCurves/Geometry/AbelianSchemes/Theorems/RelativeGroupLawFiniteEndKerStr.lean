/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Jacobson.Ring
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.EndDegree
public import Nyll.AbelianVarieties.Geometry.AbelianSchemeGeometricallyIntegral
public import Nyll.SchemeTheory.Morphisms.AppLECongr
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.KernelPair
public import Nyll.SchemeTheory.Morphisms.SmoothRelativeDimension
public import Nyll.SchemeTheory.LocalGeometry.RationalSectionFieldPoints
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawSmoothOfRelativeDimension

import StacksFrontier.Topology.Dimension.SpecializingSurjection
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.GenericallyFinite

/-! # Kernels of surjective endomorphisms -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open NeronModelInfra (SchemeHomOver schemeHomOverId schemeHomOverComp_id_right)

universe u

namespace GoodReductionJacobian.RelativeGroupLaw

/-- Any point above the generic point has a closure of full dimension.
Finite dimension makes this possible only for the generic point itself. -/
private theorem generic_preimage {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ X) [IsProper f] (n : ℕ) (hn : topologicalKrullDim X ≤ n)
    (x : X) (hx : f x = genericPoint X) : x = genericPoint X := by
  let C := IrreducibleCloseds.closureSingleton x
  let D := IrreducibleCloseds.closureSingleton (genericPoint X)
  have bound : topologicalKrullDim X ≤ (Order.height C : WithBot ℕ∞) :=
    Topology.topologicalKrullDim_le_height_closureSingleton_of_specializingMap
      f f.continuous f.isClosedMap.specializingMap
      (Set.top_eq_univ (α := X) ▸ genericPoint_spec X) hx
  have le : C ≤ D := by
    change closure ({x} : Set X) ⊆ closure ({genericPoint X} : Set X)
    rw [genericPoint_closure]
    exact Set.subset_univ _
  have finite : Order.height C < ⊤ := by
    have h : Order.height C ≤ (n : ℕ∞) :=
      WithBot.coe_le_coe.mp ((Order.height_le_krullDim C).trans hn)
    exact lt_of_le_of_lt h (ENat.natCast_lt_top _)
  have eq : C = D := le.eq_or_lt.resolve_right fun lt ↦
    (Order.height_strictMono lt finite).not_ge (WithBot.coe_le_coe.mp
      ((Order.height_le_krullDim D).trans bound))
  have h : IsGenericPoint x (⊤ : Set X) :=
    (congrArg (fun Z : IrreducibleCloseds X ↦ (Z : Set X)) eq).trans (genericPoint_spec X).def
  exact h.eq (genericPoint_spec X)

local infixl:80 " ⊚ " => NeronModelInfra.schemeHomOverComp

/-- A translation embeds the unit fibre into the fibre over the translated value. -/
private theorem embed_kernel {K : Type u} [Field K] {A : Scheme.{u}}
    {f : A ⟶ Spec (.of K)} [IsSeparated f] (L : RelativeGroupLaw K f)
    (γ : SchemeHomOver f f) (hom : L.IsHom L γ)
    (x : SchemeHomOver (𝟙 (Spec (.of K))) f) :
    ∃ i : L.endKer γ ⟶ A, Function.Injective i ∧ i ≫ γ.val = L.endKerStr γ ≫ x.val ≫ γ.val := by
  let t := L.endKerStr γ
  let a : SchemeHomOver t f := ⟨L.endKerι γ, L.unitKernel_fst_comp_base γ⟩
  let b := schemeHomOverComp t (Category.comp_id t) x
  let y := schemeHomOverComp f (Category.comp_id f) x
  let i := L.mul t a b
  refine ⟨i.val, ?_, ?_⟩
  · let r := L.mul f (schemeHomOverId f) (L.inv f y)
    have iy : i ⊚ y = b := by
      apply Subtype.ext
      change i.val ≫ f ≫ x.val = t ≫ x.val
      rw [← Category.assoc, i.property]
    have ir : i ⊚ r = a := by
      have inv : i ⊚ L.inv f y = L.inv t (i ⊚ y) := L.inv_natural f t i.val i.property y
      unfold r
      rw [L.pointEval_mul, schemeHomOverComp_id_right, inv, iy]
      exact (L.mul_assoc t a b _).trans ((congrArg (L.mul t a) (L.mul_inv_cancel t b)).trans
        (L.mul_one t a))
    have : IsClosedImmersion (L.one (𝟙 (Spec (.of K)))).val :=
      isClosedImmersion_of_comp_eq_id f _ (L.one (𝟙 _)).property
    have : IsClosedImmersion (L.endKerι γ) := inferInstanceAs
      (IsClosedImmersion (pullback.fst γ.val (L.one (𝟙 _)).val))
    have eq : i.val ≫ r.val = L.endKerι γ := congrArg Subtype.val ir
    intro z w h
    apply (L.endKerι γ).isClosedEmbedding.injective
    rw [← eq, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h]
  · have ha : a ⊚ γ = L.one t :=
      L.comp_eq_one_of_unitKernel_lift γ a (𝟙 _) (Category.id_comp _)
    have eq : i ⊚ γ = b ⊚ γ := by rw [show i = L.mul t a b from rfl, hom.mul, ha, L.one_mul]
    exact (congrArg Subtype.val eq).trans (Category.assoc _ _ _)

theorem isFinite_endKerStr_of_surjective
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hA : AbelianSchemePropertyBundle K f)
    (γ : SchemeHomOver f f)
    (hγ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) γ =
        L.mul t (NeronModelInfra.schemeHomOverComp x γ) (NeronModelInfra.schemeHomOverComp y γ))
    [Surjective γ.val] :
    IsFinite (L.endKerStr γ) := by
  have : IsIntegral A := hA.isIntegral_of_field
  have : IsProper f := hA.proper
  have : Smooth f := hA.smooth
  have : IsProper (γ.val ≫ f) := by rw [γ.property]; infer_instance
  have : IsProper γ.val := IsProper.of_comp γ.val f
  have : IsDominant γ.val := ⟨γ.val.surjective.denseRange⟩
  obtain ⟨n, hn⟩ := L.exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
  have atGeneric : (γ.val ⁻¹' {genericPoint A}).Finite :=
    (Set.finite_singleton _).subset
      (fun x hx => generic_preimage γ.val n
        (SmoothOfRelativeDimension.topologicalKrullDim_le f n) x hx)
  obtain ⟨V, hV, finite⟩ :=
    (finite_preimage_singleton_iff_exists_affine_open_isFinite_restrict γ.val
      (genericPoint A) (by rw [genericPoints_eq_singleton]; exact Set.mem_singleton _)).mp atGeneric
  have ne : ((γ.val ⁻¹ᵁ V.val : A.Opens) : Set A).Nonempty := by
    obtain ⟨z, hz⟩ := γ.val.surjective (genericPoint A)
    exact ⟨z, show γ.val z ∈ V.val from hz.symm ▸ hV⟩
  obtain ⟨_, mem, x, hx, rfl⟩ :=
    (dense_setOf_exists_section_of_isAlgClosed f).inter_open_nonempty _
      (γ.val ⁻¹ᵁ V.val).isOpen ne
  have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  let o := IsLocalRing.closedPoint K
  let y : V.val.toScheme := ⟨γ.val (x o), mem⟩
  obtain ⟨i, inj, eq⟩ := embed_kernel L γ (fun t a b ↦ hγ t a b) ⟨x, hx⟩
  have fiber (w : L.endKer γ) : γ.val (i w) = y.val := by
    rw [← Scheme.Hom.comp_apply, eq, Scheme.Hom.comp_apply,
      Subsingleton.elim (L.endKerStr γ w) o]
    rfl
  have F : (Set.range i).Finite := by
    have hf := (γ.val ∣_ V.val).finite_preimage_singleton y
    apply (hf.image (γ.val ⁻¹ᵁ V.val).ι).subset
    rintro _ ⟨w, rfl⟩
    have hw : i w ∈ γ.val ⁻¹ᵁ V.val := by
      change γ.val (i w) ∈ V.val
      rw [fiber]
      exact y.property
    refine ⟨⟨i w, hw⟩, ?_, rfl⟩
    exact Subtype.ext ((morphismRestrict_base_coe γ.val V.val ⟨i w, hw⟩).trans (fiber w))
  have : Finite (Set.range i) := F.to_subtype
  have : Finite (L.endKer γ) := Finite.of_injective_finite_range inj
  have : IsProper (L.endKerStr γ) :=
    inferInstanceAs (IsProper (pullback.snd γ.val (L.one (𝟙 _)).val))
  have : LocallyQuasiFinite (L.endKerStr γ) :=
    LocallyQuasiFinite.of_finite_preimage_singleton _ fun _ ↦ Set.toFinite _
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

end GoodReductionJacobian.RelativeGroupLaw
