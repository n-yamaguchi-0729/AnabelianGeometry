/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveOpensHomCompEq
import Nyll.SchemeTheory.LocalGeometry.RationalSectionFieldPoints
import Nyll.SchemeTheory.Divisors.IsIntegralSubschemeVanishingIdeal
import StacksFrontier.AlgebraicGeometry.Algebraization.CurveThroughPoints
import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme

/-! # Propagation of a condition on points by curves in affine neighbourhoods -/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

private theorem affine_curve_through_sections
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsAffine X] [IsIntegral X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (p q : Spec (.of k) ⟶ X) (hp : p ≫ f = 𝟙 _) (hq : q ≫ f = 𝟙 _) (hne : p ≠ q) :
    ∃ (Z : Scheme.{u}) (_ : IsAffine Z) (_ : IsIntegral Z) (j : Z ⟶ X),
      IsClosedImmersion j ∧ topologicalKrullDim Z = 1 ∧
      ∃ a b : Spec (.of k) ⟶ Z, a ≫ j = p ∧ b ≫ j = q := by
  let t := IsLocalRing.closedPoint k
  let W : IrreducibleCloseds X :=
    { carrier := Set.univ, isIrreducible' := IrreducibleSpace.isIrreducible_univ X,
      isClosed' := isClosed_univ }
  have : QuasiCompact f := (quasiCompact_iff_compactSpace f).mpr inferInstance
  have diff : p t ≠ q t := fun e => hne (ext_of_apply_closedPoint_eq f hp hq e)
  obtain ⟨D, dim, left, right⟩ :=
    Stacks.Algebraization.CurveThroughPoints.exists_dim_one_of_mem f W
      (show p t ∈ (W : Set X) from trivial) (show q t ∈ (W : Set X) from trivial)
      ((pointEquivClosedPoint f) ⟨p, hp⟩).property ((pointEquivClosedPoint f) ⟨q, hq⟩).property diff
  let T : Closeds X := ⟨D, D.isClosed⟩
  let I := Scheme.IdealSheafData.vanishingIdeal T
  have lift (a : Spec (.of k) ⟶ X) (ha : a t ∈ T) :
      ∃ b : Spec (.of k) ⟶ I.subscheme, b ≫ I.subschemeι = a := by
    apply (I.exists_lift_subschemeι_iff_range_subset_support a).mpr
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rintro _ ⟨x, rfl⟩
    exact (Subsingleton.elim t x) ▸ ha
  obtain ⟨a, ha⟩ := lift p left
  obtain ⟨b, hb⟩ := lift q right
  refine ⟨I.subscheme, isAffine_of_isAffineHom I.subschemeι,
    Scheme.isIntegral_subscheme_vanishingIdeal T D.isIrreducible, I.subschemeι,
    inferInstance, ?_, a, b, ha, hb⟩
  have e := IsHomeomorph.topologicalKrullDim_eq _
    I.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal] at e
  exact e.trans dim

theorem mem_of_isSeparated_of_forall_smoothProperCurve_opens_mem
    {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k))
    [IsSeparated y] [LocallyOfFiniteType y] [IsIntegral Y]
    (S : Set (Spec (CommRingCat.of k) ⟶ Y))
    (y₀ : Spec (CommRingCat.of k) ⟶ Y) (hy₀ : y₀ ≫ y = 𝟙 _) (h₀ : y₀ ∈ S)
    (hS : ∀ (C : Scheme.{u}) (c : C ⟶ Spec (CommRingCat.of k)) [IsProper c]
      [SmoothOfRelativeDimension 1 c] [IsIntegral C] (U : C.Opens) (ψ : (U : Scheme.{u}) ⟶ Y),
      ψ ≫ y = U.ι ≫ c →
      ∀ p q : Spec (CommRingCat.of k) ⟶ (U : Scheme.{u}), p ≫ U.ι ≫ c = 𝟙 _ → q ≫ U.ι ≫ c = 𝟙 _ →
        p ≫ ψ ∈ S → q ≫ ψ ∈ S)
    (y₁ : Spec (CommRingCat.of k) ⟶ Y) (hy₁ : y₁ ≫ y = 𝟙 _) : y₁ ∈ S := by
  let t := IsLocalRing.closedPoint k
  have propagate (U : Y.Opens) (aff : IsAffineOpen U) (p q : Spec (.of k) ⟶ Y)
      (hp : p ≫ y = 𝟙 _) (hq : q ≫ y = 𝟙 _) (hpU : p t ∈ U) (hqU : q t ∈ U)
      (good : p ∈ S) : q ∈ S := by
    by_cases eq : p = q
    · exact eq ▸ good
    have : Nonempty U := ⟨⟨_, hpU⟩⟩
    have : IsAffine (U : Scheme.{u}) := aff
    have : IsIntegral (U : Scheme.{u}) := isIntegral_of_isOpenImmersion U.ι
    have lift (r : Spec (.of k) ⟶ Y) (h : r t ∈ U) :
        ∃ a : Spec (.of k) ⟶ (U : Scheme.{u}), a ≫ U.ι = r := by
      have sub : Set.range r ⊆ Set.range U.ι := by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨x, rfl⟩
        exact (Subsingleton.elim t x) ▸ h
      exact ⟨_, IsOpenImmersion.lift_fac U.ι r sub⟩
    obtain ⟨p', hp'⟩ := lift p hpU
    obtain ⟨q', hq'⟩ := lift q hqU
    obtain ⟨Z, affine, integral, j, closed, dim, a, b, ha, hb⟩ :=
      affine_curve_through_sections (U.ι ≫ y) p' q'
        (by rw [← Category.assoc, hp', hp]) (by rw [← Category.assoc, hq', hq])
        (fun e => eq (hp'.symm.trans ((congrArg (· ≫ U.ι) e).trans hq')))
    let φ := Z.isoSpec.inv ≫ j ≫ U.ι
    let ρ := Spec.preimage (φ ≫ y)
    let : Algebra k Γ(Z, ⊤) := ρ.hom.toAlgebra
    have baseEq : φ ≫ y = Spec.map (CommRingCat.ofHom (algebraMap k Γ(Z, ⊤))) :=
      (Spec.map_preimage _).symm
    have : Algebra.FiniteType k Γ(Z, ⊤) := by
      have ft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k Γ(Z, ⊤)))) := by
        rw [← baseEq]
        infer_instance
      exact RingHom.finiteType_algebraMap.mp
        ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ft)
    have rank : ringKrullDim Γ(Z, ⊤) = 1 := by
      rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
      exact (IsHomeomorph.topologicalKrullDim_eq _ Z.isoSpec.hom.homeomorph.isHomeomorph).symm.trans
        dim
    obtain ⟨C, c, proper, smooth, intC, V, ψ, base, lifts⟩ :=
      exists_smoothProperCurve_opens_hom_comp_eq_of_ringKrullDim_eq_one y _ rank φ baseEq
    have get (r : Spec (.of k) ⟶ Z) (hr : (r ≫ j ≫ U.ι) ≫ y = 𝟙 _) :
        ∃ u : Spec (.of k) ⟶ (V : Scheme.{u}), u ≫ V.ι ≫ c = 𝟙 _ ∧ u ≫ ψ = r ≫ j ≫ U.ι := by
      have h : (r ≫ Z.isoSpec.hom) ≫ φ = r ≫ j ≫ U.ι := by
        unfold φ
        rw [Category.assoc, Iso.hom_inv_id_assoc]
      obtain ⟨u, hu, e⟩ := lifts (r ≫ Z.isoSpec.hom) (by rw [← baseEq, ← Category.assoc, h, hr])
      exact ⟨u, hu, e.trans h⟩
    obtain ⟨u, hu, eu⟩ := get a (by rw [← Category.assoc a, ha, hp', hp])
    obtain ⟨v, hv, ev⟩ := get b (by rw [← Category.assoc b, hb, hq', hq])
    rw [← Category.assoc, ha, hp'] at eu
    rw [← Category.assoc, hb, hq'] at ev
    exact ev ▸ hS C c V ψ base u v hu hv (eu.symm ▸ good)
  let U := (Y.affineCover.f (Y.affineCover.idx (y₀ t))).opensRange
  let V := (Y.affineCover.f (Y.affineCover.idx (y₁ t))).opensRange
  have left : y₀ t ∈ U := Y.affineCover.covers _
  have right : y₁ t ∈ V := Y.affineCover.covers _
  obtain ⟨_, ⟨hu, hv⟩, r, hr, rfl⟩ :=
    (dense_setOf_exists_section_of_isAlgClosed y).inter_open_nonempty _ (U.isOpen.inter V.isOpen)
      (nonempty_preirreducible_inter U.isOpen V.isOpen ⟨_, left⟩ ⟨_, right⟩)
  exact propagate V (isAffineOpen_opensRange _) r y₁ hr hy₁ hv right
    (propagate U (isAffineOpen_opensRange _) y₀ r hy₀ hr left hu h₀)

end AlgebraicGeometry
