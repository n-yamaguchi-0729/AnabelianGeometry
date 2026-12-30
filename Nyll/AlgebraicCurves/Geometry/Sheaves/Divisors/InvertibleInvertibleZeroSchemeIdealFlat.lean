/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleComap
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleCoeffIdealLeIdealZeroSchemeIdealEq
public import Nyll.SchemeTheory.FunctionFields.ModuleFlatMemNonZeroDivisorsFlatQuotientSpan
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap
import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.EffectiveCartierInvertibility
import Nyll.SchemeTheory.Modules.Sections.AffineRestriction
import Nyll.SchemeTheory.Morphisms.AppLECongr
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Tactic.Algebraize

/-! # Regular equations detected on geometric fibres -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct nonZeroDivisors

namespace AlgebraicGeometry

variable {X T : Scheme.{u}}

private theorem regular_tensor {R B K D : CommRingCat.{u}} {u : R ⟶ B} {v : R ⟶ K}
    {i : B ⟶ D} {j : K ⟶ D} (sq : IsPushout u v i j)
    (a : B) (reg : i a ∈ nonZeroDivisors D) :
    let _ := u.hom.toAlgebra
    let _ := v.hom.toAlgebra
    a ⊗ₜ[R] (1 : K) ∈ nonZeroDivisors (B ⊗[R] K) := by
  algebraize [u.hom, v.hom, i.hom, j.hom, i.hom.comp u.hom]
  have : IsScalarTower R K D := .of_algebraMap_eq'
    (show i.hom.comp u.hom = j.hom.comp v.hom from congrArg CommRingCat.Hom.hom sq.w)
  have : Algebra.IsPushout R B K D := CommRingCat.isPushout_iff_isPushout.mp sq
  let e := Algebra.IsPushout.equiv R B K D
  have image : e (a ⊗ₜ[R] (1 : K)) = i a := by
    unfold e
    rw [Algebra.IsPushout.equiv_tmul, map_one, mul_one]
    rfl
  rw [← image] at reg
  exact mem_nonZeroDivisors_iff_right.mpr fun x hx => e.injective (by
    rw [map_zero]
    exact mem_nonZeroDivisors_iff_right.mp reg _ (by rw [← map_mul, hx, map_zero]))

private theorem fibre_equation (q : X ⟶ T) (I : X.IdealSheafData)
    (V : T.affineOpens) (U : X.affineOpens) (sub : U.val ≤ q ⁻¹ᵁ V.val)
    (a : Γ(X, U)) (eq : I.ideal U = Ideal.span {a})
    (K : Type u) [Field K] [Algebra Γ(T, V) K]
    (line : (I.comap (pullback.fst q
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(T, V) K)) ≫ V.property.fromSpec))).IsInvertible) :
    let _ := (q.appLE V U sub).hom.toAlgebra
    a ⊗ₜ[Γ(T, V)] (1 : K) ∈ nonZeroDivisors (Γ(X, U) ⊗[Γ(T, V)] K) := by
  let k := CommRingCat.of K
  let v : Γ(T, V) ⟶ k := CommRingCat.ofHom (algebraMap Γ(T, V) K)
  let y := Spec.map v ≫ V.property.fromSpec
  have full : ⊤ ≤ y ⁻¹ᵁ V.val := by
    rw [show y = Spec.map v ≫ V.property.fromSpec from rfl, Scheme.Hom.comp_preimage,
      V.property.fromSpec_preimage_self]
    exact le_rfl
  have scalar : y.appLE V ⊤ full ≫ (Scheme.ΓSpecIso k).hom = v := by
    erw [← Scheme.Hom.appLE_comp_appLE (Spec.map v) V.property.fromSpec V ⊤ ⊤
      V.property.fromSpec_preimage_self.ge le_top, Scheme.Modules.fromSpec_appLE_top,
      Scheme.Hom.appLE_top_eq_appTop, Category.assoc, Scheme.ΓSpecIso_naturality,
      Iso.inv_hom_id_assoc]
  let p := pullback.fst q y
  let r := pullback.snd q y
  let W := p ⁻¹ᵁ U.val ⊓ r ⁻¹ᵁ ⊤
  have square := IsPullback.of_hasPullback q y
  have affine : IsAffineOpen W := by
    have : IsAffine U.val.toScheme := U.property
    have : IsAffine (⊤ : (Spec k).Opens).toScheme := isAffineOpen_top _
    exact .of_isIso (Scheme.Hom.isPullback_resLE square full sub (UY := W) rfl).isoPullback.hom
  let l := p.appLE U W inf_le_left
  let m := r.appLE ⊤ W inf_le_right
  have po : IsPushout (q.appLE V U sub) (y.appLE V ⊤ full) l m :=
    (isIso_pushoutSection_iff square full sub (UY := W) rfl).mp
      (isIso_pushoutSection_of_isAffineOpen square full sub rfl V.property
        (isAffineOpen_top _) U.property)
  have fieldSquare : IsPushout (q.appLE V U sub) v l ((Scheme.ΓSpecIso k).inv ≫ m) := by
    refine po.of_iso (Iso.refl _) (Iso.refl _) (Scheme.ΓSpecIso k) (Iso.refl _) ?_ ?_ ?_ ?_
    all_goals simp only [Iso.refl_hom, Category.id_comp, Category.comp_id, scalar,
      Iso.hom_inv_id_assoc]
  have reg : l a ∈ nonZeroDivisors Γ(pullback q y, W) := by
    apply line.generator_regular ⟨W, affine⟩
    rw [Stacks.IdealSheaf.ideal_comap_appLE I p U ⟨W, affine⟩ inf_le_left,
      eq, Ideal.map_span, Set.image_singleton]
  have result := regular_tensor fieldSquare a reg
  have alg : v.hom.toAlgebra = (inferInstance : Algebra Γ(T, V) K) := toAlgebra_algebraMap
  rw [alg] at result
  exact result

private theorem quotient_flat (I : X.IdealSheafData) (U : X.affineOpens)
    {A : CommRingCat.{u}} (f : A ⟶ Γ(X, U))
    (flat : ((Ideal.Quotient.mk (I.ideal U)).comp f.hom).Flat) :
    (f ≫ I.subschemeι.app U).hom.Flat := by
  let p := (I.subschemeι.app U).hom
  let e := RingHom.quotientKerEquivOfSurjective
    (show Function.Surjective p from I.subschemeι_app_surjective U)
  rw [← I.ker_subschemeι_app U] at flat
  have fac : p = e.toRingHom.comp (Ideal.Quotient.mk (RingHom.ker p)) := by
    ext x
    rfl
  change (p.comp f.hom).Flat
  rw [fac, RingHom.comp_assoc]
  exact (RingHom.Flat.comp_iff_of_bijective_left e.bijective).mpr flat

theorem _root_.AlgebraicGeometry.Scheme.Modules.IsInvertible.isInvertible_zeroSchemeIdeal_and_flat
    {X T : Scheme.{u}} (q : X ⟶ T) [Flat q] [LocallyOfFiniteType q] [IsLocallyNoetherian T]
    {M : X.Modules} (hM : Scheme.Modules.IsInvertible M) (s : 𝟙_ X.Modules ⟶ M)
    (hfib : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ T),
      ((Scheme.Modules.zeroSchemeIdeal s).comap (pullback.fst q x)).IsInvertible) :
    (Scheme.Modules.zeroSchemeIdeal s).IsInvertible ∧
      Flat ((Scheme.Modules.zeroSchemeIdeal s).subschemeι ≫ q) := by
  let I := Scheme.Modules.zeroSchemeIdeal s
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  have localData (x : X) : ∃ (V : T.affineOpens) (U : X.affineOpens)
      (h : U.val ≤ q ⁻¹ᵁ V.val), x ∈ U.val ∧
      (∃ a ∈ nonZeroDivisors Γ(X, U), I.ideal U = Ideal.span {a}) ∧
      (q.appLE V U h ≫ I.subschemeι.app U).hom.Flat := by
    obtain ⟨_, ⟨W, aff, rfl⟩, mem, _⟩ :=
      T.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (q x)) isOpen_univ
    let V : T.affineOpens := ⟨W, aff⟩
    obtain ⟨U, hx, h, ⟨e⟩⟩ := hM.exists_restrict_iso (V := q ⁻¹ᵁ W) (x := x) mem
    let a := Scheme.Modules.coeff s U.val e.hom
    have eq : I.ideal U = Ideal.span {a} :=
      ((hM.coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq s).2 U e).1
    let f := q.appLE V U h
    let : Algebra Γ(T, V) Γ(X, U) := f.hom.toAlgebra
    have : Module.Flat Γ(T, V) Γ(X, U) :=
      show f.hom.Flat from HasRingHomProperty.appLE (P := @Flat) (f := q) inferInstance V U h
    have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
    obtain ⟨reg, fl⟩ :=
      Module.Flat.mem_nonZeroDivisors_and_flat_quotient_span_of_forall_isAlgClosed (A := Γ(T, V)) a
        (fun K _ _ _ => fibre_equation q I V U h a eq K (hfib K _))
    refine ⟨V, U, h, hx, ⟨a, reg, eq⟩, quotient_flat I U f ?_⟩
    rw [eq]
    have result : (algebraMap Γ(T, V) (Γ(X, U) ⧸ Ideal.span {a})).Flat :=
      RingHom.flat_algebraMap_iff.mpr fl
    exact result
  constructor
  · apply Scheme.IdealSheafData.IsEffectiveCartier.isInvertible
    intro x
    obtain ⟨_, U, _, hx, ⟨a, reg, eq⟩, _⟩ := localData x
    exact ⟨U, hx, a, isRegular_iff_mem_nonZeroDivisors.mpr reg, eq⟩
  · rw [HasRingHomProperty.iff_exists_appLE (P := @Flat)
      (RingHom.Flat.stableUnderComposition.stableUnderCompositionWithLocalizationAway
        RingHom.Flat.holdsForLocalizationAway).left]
    intro z
    obtain ⟨V, U, h, hz, _, fl⟩ := localData (I.subschemeι z)
    refine ⟨V, ⟨_, U.property.preimage I.subschemeι⟩, hz, fun _ h' => h h', ?_⟩
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE] at fl
    exact fl

end AlgebraicGeometry
