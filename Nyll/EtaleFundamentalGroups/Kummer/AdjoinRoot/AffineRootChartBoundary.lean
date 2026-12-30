/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.AffineRootChartSmooth
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.ReducedSectionBoundary
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.RootChartProductBoundary
public import Mathlib.RingTheory.Etale.Pi
import StacksFrontier.RingTheory.Smooth.Reduced

/-! # The reduced section on affine root charts -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial
open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

universe u

private theorem etale_quotient_over_section
    {B R A : Type u} [CommRing B] [CommRing R] [CommRing A]
    [Algebra B R] [Algebra R A] [Algebra B A] [IsScalarTower B R A] [Algebra.Etale R A]
    (I : Ideal R) (e : (R ⧸ I) ≃ₐ[B] B) :
    Algebra.Etale B (A ⧸ I.map (algebraMap R A)) := by
  let f := algebraMap R A
  let J := I.map f
  let q : (R ⧸ I) →+* (A ⧸ J) := Ideal.quotientMap J f Ideal.le_comap_map
  have hf : Etale (Spec.map (CommRingCat.ofHom f)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have hq : q.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    (MorphismProperty.of_isPullback (P := @Etale)
      (Stacks.Flatness.isPullback_SpecMap_quotient (CommRingCat.ofHom f) I) hf)
  have hcomp : q.comp e.symm.toRingHom = algebraMap B (A ⧸ J) := by
    apply RingHom.ext
    intro b
    change q (e.symm b) = _
    have hb : e.symm b = algebraMap B (R ⧸ I) b := e.symm.commutes b
    rw [hb, Ideal.quotientMap_algebraMap, ← IsScalarTower.algebraMap_apply B R A]
    rfl
  apply RingHom.etale_algebraMap.mp
  change (algebraMap B (A ⧸ J)).Etale
  rw [← hcomp]
  exact RingHom.Etale.respectsIso.2 q e.symm.toRingEquiv hq

private theorem etale_reducedBoundary_of_rootCharts
    (B A W : Type u) [CommRing B] [IsDomain B] [IsNoetherianRing B] [CommRing A] [CommRing W]
    [Algebra B A] [Algebra A W] [Algebra B W] [IsScalarTower B A W]
    (a : A) [Algebra.Etale B (A ⧸ Ideal.span {a})]
    {I : Type u} [Finite I] (m : I → ℕ) (n : ℕ) (hn : 0 < n)
    (hm : ∀ i, 0 < m i ∧ m i ∣ n)
    (e : W ≃ₐ[A] ((i : I) → AdjoinRoot (Polynomial.X ^ m i - C a))) :
    Algebra.Etale B (W ⧸ (Ideal.span {algebraMap A W a}).radical) := by
  let D (i : I) := AdjoinRoot (Polynomial.X ^ m i - C a)
  let P := (i : I) → D i
  let Q := A ⧸ Ideal.span {a}
  let : IsReduced Q := Algebra.isReduced_of_smooth B _
  obtain ⟨f⟩ := exists_rootChartProduct_reducedBoundaryAlgEquiv A a m n hn hm
  let J : Ideal W := Ideal.span {algebraMap A W a}
  let J' : Ideal P := Ideal.span {algebraMap A P a}
  have hMap : J.radical.map e.toRingHom = J'.radical := by
    have hker : RingHom.ker e.toRingHom ≤ J := by
      rw [(RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective]
      exact bot_le
    rw [Ideal.map_radical_of_surjective e.surjective hker]
    congr 1
    change (Ideal.span {algebraMap A W a}).map e.toRingHom = _
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun z : P ↦ Ideal.span {z}) (e.commutes a)
  let quotientEquiv : (W ⧸ J.radical) ≃ₐ[A] (P ⧸ J'.radical) :=
    Ideal.quotientEquivAlg J.radical J'.radical e hMap.symm
  let : Algebra.FormallyEtale B (I → Q) := (Algebra.FormallyEtale.pi_iff (fun _ : I ↦ Q)).mpr
    (fun _ ↦ inferInstance)
  have hft : Algebra.FiniteType B (I → Q) :=
    Algebra.FiniteType.trans (S := Q) inferInstance inferInstance
  let : Algebra.FinitePresentation B (I → Q) := Algebra.FinitePresentation.of_finiteType.mp hft
  let : Algebra.Etale B (I → Q) := ⟨inferInstance, inferInstance⟩
  exact Algebra.Etale.of_equiv ((quotientEquiv.trans f).symm.restrictScalars B)

/-- On an actual affine root-chart neighborhood of a section, the reduced
inverse image of the section is étale over the original base. -/
theorem etale_reducedBoundary_of_affine_rootCharts
    (B R N : Type u) [CommRing B] [IsDomain B] [IsNoetherianRing B] [CommRing R] [CommRing N]
    [Algebra B R] [Algebra R N] (V : (Spec (CommRingCat.of R)).Etale) [IsAffine V.left]
    (a : R) (s : R →ₐ[B] B) (hs : RingHom.ker s.toRingHom = Ideal.span {a})
    {I : Type u} [Finite I] (m : I → ℕ) (n : ℕ) (hn : 0 < n)
    (hm : ∀ i, 0 < m i ∧ m i ∣ n) :
    let A := Γ(V.left, ⊤)
    let f := (((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ V.hom.appTop).hom)
    let : Algebra R A := f.toAlgebra
    let : Algebra B A := (f.comp (algebraMap B R)).toAlgebra
    let W := A ⊗[R] N
    let b := algebraMap R A a
    Nonempty (W ≃ₐ[A] ((i : I) → AdjoinRoot (Polynomial.X ^ m i - C b))) →
    Algebra.Etale B (W ⧸ (Ideal.span {algebraMap A W b}).radical) := by
  intro A f hRA hBA W b
  rintro ⟨e⟩
  let : IsScalarTower B R A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hf : f.Etale := affineEtaleNeighborhood_structureMap_etale V
  let : Algebra.Etale R A := hf
  let K : Ideal R := Ideal.span {a}
  have hsurj : Function.Surjective s := fun x ↦ ⟨algebraMap B R x, s.commutes x⟩
  let e₀ : (R ⧸ K) ≃ₐ[B] B := (Ideal.quotientEquivAlgOfEq B hs.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj)
  have hK : K.map (algebraMap R A) = Ideal.span {b} := by
    change (Ideal.span {a}).map (algebraMap R A) = _
    rw [Ideal.map_span, Set.image_singleton]
  let : Algebra.Etale B (A ⧸ Ideal.span {b}) := hK ▸ etale_quotient_over_section K e₀
  exact etale_reducedBoundary_of_rootCharts B A W b m n hn hm e

end EtaleFundamentalGroups.Kummer
