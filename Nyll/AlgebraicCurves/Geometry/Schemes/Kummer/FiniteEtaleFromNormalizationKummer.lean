/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

public import Nyll.SchemeTheory.RingTheory.Etale.IntegrallyClosedIntegralClosureEqAdjoinEtaleFinite
import StacksFrontier.AlgebraicGeometry.Properties.Normal

public import Nyll.SchemeTheory.Normalization.FiniteSeparable
public import Nyll.AlgebraicCurves.Geometry.Schemes.Sections.UniqueSectionAlgebraMapGermEq
import Nyll.SchemeTheory.FiniteEtale.Basic

/-! # Étale Kummer normalizations

Choose one affine neighbourhood of each base point. The local unit and
its inverse are supplied by the same regular-representative criterion.
Apply finite étale descent as one property on this affine cover.
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

private theorem finiteEtale_chart {X Y : Scheme.{u}} (q : Y ⟶ X)
    [QuasiCompact q] [QuasiSeparated q] {V : X.Opens} (aff : IsAffineOpen V)
    (cert : let := (q.app V).hom.toAlgebra
      (algebraMap Γ(X, V) (integralClosure Γ(X, V) Γ(Y, q ⁻¹ᵁ V))).FiniteEtale) :
    IsAffine (q.fromNormalization ⁻¹ᵁ V).toScheme ∧
      (q.fromNormalization ∣_ V).appTop.hom.FiniteEtale := by
  let f := q.fromNormalization
  refine ⟨aff.preimage f, ?_⟩
  have eq := RingHom.FiniteEtale.respectsIso.arrow_mk_iso_iff
    (arrowResLEAppIso f V (f ⁻¹ᵁ V) le_rfl)
  change (f.resLE V (f ⁻¹ᵁ V) le_rfl).appTop.hom.FiniteEtale ↔
    (f.appLE V (f ⁻¹ᵁ V) le_rfl).hom.FiniteEtale at eq
  rw [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appLE_eq_app] at eq
  apply eq.mpr
  rw [show f = q.fromNormalization from rfl, q.fromNormalization_app aff]
  exact (RingHom.FiniteEtale.respectsIso.cancel_right_isIso _ _).mpr cert

theorem isFinite_and_etale_fromNormalization_kummer_of_isIntegrallyClosed
    {R : Type u} [CommRing R]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of R))
    (hnorm : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (k : ℕ) (hk : IsUnit ((k : ℕ) : R))
    (g : X.functionField) (hg : g ≠ 0)
    (r : ℕ) (U : Fin r → X.Opens) (hU : (⨆ a, U a) = ⊤) (h : Fin r → X.functionField) (hh : ∀ a, h
      a ≠ 0)
    (hdiv : ∀ a (x : X), x ∈ U a →
      g / h a ^ k ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range ∧
      h a ^ k / g ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range) :
    let π := (Spec.map (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ k
      - Polynomial.C g : Polynomial X.functionField)))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization
    IsFinite π ∧ AlgebraicGeometry.Etale π := by
  intro π
  classical
  let L := AdjoinRoot (Polynomial.X ^ k - Polynomial.C g : Polynomial X.functionField)
  let q := X.genericExtensionMorphism L
  have charts (x : X) : ∃ (i : Fin r) (V : X.affineOpens), x ∈ V.val ∧ V.val ≤ U i := by
    obtain ⟨i, mem⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show x ∈ ⨆ i, U i by rw [hU]; trivial)
    obtain ⟨V, aff, inside, sub⟩ := exists_isAffineOpen_mem_and_subset mem
    exact ⟨i, ⟨V, aff⟩, inside, sub⟩
  choose i V mem sub using charts
  have full : ⨆ x, (V x).val = ⊤ :=
    top_unique fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, mem x⟩
  change IsFinite q.fromNormalization ∧ Etale q.fromNormalization
  apply (isFiniteEtale_iff q.fromNormalization).mp
  apply (HasAffineProperty.iff_of_iSup_eq_top (P := @IsFiniteEtale)
    (Q := affineAnd RingHom.FiniteEtale) V full).mpr
  intro x
  let W := (V x).val
  have : Nonempty W := ⟨⟨x, mem x⟩⟩
  have : IsDomain Γ(X, W) := IsIntegral.component_integral W
  have : IsFractionRing Γ(X, W) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X W (V x).property
  have normal : IsNormal X := ⟨fun _ => inferInstance, hnorm⟩
  have : IsIntegrallyClosed Γ(X, W) :=
    (isNormal_iff_forall_affineOpen_normal X).mp normal (V x) inferInstance
  let b := h (i x)
  have nz : b ^ k ≠ 0 := pow_ne_zero _ (hh _)
  obtain ⟨u, value, unit⟩ := Scheme.exists_unit_section_algebraMap_germ_eq W (g / b ^ k)
    (div_ne_zero hg nz) (fun y hy => (hdiv (i x) y (sub x hy)).1)
      (fun y hy => by rw [inv_div]; exact (hdiv (i x) y (sub x hy)).2)
  have fact : g = algebraMap Γ(X, W) X.functionField u * b ^ k := by
    unfold Scheme.RepresentsOn at value
    have eval := value x (mem x)
    rw [X.algebraMap_germ_eq_germToFunctionField (mem x)] at eval
    exact ((eq_div_iff nz).mp eval).symm
  have invertible : IsUnit (k : Γ(X, W)) := by
    let a := (Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ W le_top
    simpa only [map_natCast] using hk.map a.hom
  obtain ⟨_, et, fin⟩ :=
    IsIntegrallyClosed.integralClosure_eq_adjoin_and_etale_and_finite_of_eq_mul_pow
      k invertible u unit b (hh _) g fact
  refine finiteEtale_chart (V := W) q (V x).property ?_
  intro alg
  let e : Γ(Spec (.of L), q ⁻¹ᵁ W) ≃ₐ[Γ(X, W)] L :=
    AlgEquiv.ofCommutes
      (e := (X.genericExtensionSectionsIso L W).commRingCatIsoToRingEquiv)
      (X.genericExtensionSectionsIso_hom_app L W)
  let E := e.mapIntegralClosure.symm
  exact RingHom.finiteEtale_algebraMap_iff.mpr
    ⟨Algebra.Etale.of_equiv E, Module.Finite.equiv E.toLinearEquiv⟩

end AlgebraicGeometry
