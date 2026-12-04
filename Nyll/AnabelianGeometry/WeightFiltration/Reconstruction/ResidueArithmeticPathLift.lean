/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Tactic.Group
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricAbelianCoefficientAction
public import Nyll.GaloisCohomology.Topology.FiniteFieldAbelian
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.EtaleFundamentalGroups.GeometricFiber.RelativeCoefficientSpecialization

/-! # Arithmetic lifts of the actual coefficient action on closed curves -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- Every comparison path for the same coefficient action has an arithmetic
lift with the same label, since changing the path changes only geometric conjugation. -/
theorem exists_arithmeticLift_of_coefficientPath
    (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
    {X : Scheme} [CompactSpace X] [QuasiSeparatedSpace X] (f : X ⟶ Spec (.of k))
    [ConnectedSpace (pullback (Spec.algebraMap k K) f : Scheme)]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k K) f)
    (θ : pullback (Spec.algebraMap k K) f ⟶ pullback (Spec.algebraMap k K) f)
    (t₀ t : fiber (x ≫ θ) ≅ fiber x) :
    let p := pullback.snd (Spec.algebraMap k K) f
    let π := arithmeticFundamentalGroupHom k K f (x ≫ p)
    let b := fundamentalGroupHom p x
    ∀ g : π₁ᵉᵗ(x ≫ p),
      (∀ v : π₁ᵉᵗ(x), b (t₀.conjAut (fundamentalGroupHom θ x v)) = g * b v * g⁻¹) →
      ∃ a : π₁ᵉᵗ(x ≫ p), π a = π g ∧
        ∀ v : π₁ᵉᵗ(x), b (t.conjAut (fundamentalGroupHom θ x v)) = a * b v * a⁻¹ := by
  intro p π b g hg
  let h := t₀.symm ≪≫ t
  let z : π₁ᵉᵗ(x) := Aut.of h
  have hcomp : t₀ ≪≫ h = t := Iso.self_symm_id_assoc t₀ t
  have hinner (v : π₁ᵉᵗ(x)) : h.conjAut v = z * v * z⁻¹ := by
    apply Aut.ext
    apply Iso.ext
    rfl
  let a := b z * g
  have hz : π (b z) = 1 := (geometricFundamentalGroupKernelEquiv k K X f x z).property
  refine ⟨a, ?_, fun v => ?_⟩
  · change π (b z * g) = π g
    rw [map_mul, hz, one_mul]
  · have ht (u : π₁ᵉᵗ(x ≫ θ)) : t.conjAut u = z * t₀.conjAut u * z⁻¹ := by
      calc
        _ = (t₀ ≪≫ h).conjAut u := congrArg (fun s => s.conjAut u) hcomp.symm
        _ = h.conjAut (t₀.conjAut u) := Iso.trans_conjAut t₀ h u
        _ = _ := hinner _
    rw [ht, map_mul, map_mul, map_inv, hg]
    dsimp only [a]
    group

open AnabelianGeometry.WeightFiltration

/-- Over a finite field, the lift of any comparison path for a geometric
coefficient automorphism has its literal inverse arithmetic label. -/
theorem exists_finiteResidue_arithmeticLift_of_coefficientPath
    (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K]
    [IsSepClosure k K] [IsGalois k K] [IsSepClosed K]
    {X : Scheme} [CompactSpace X] [QuasiSeparatedSpace X] (f : X ⟶ Spec (.of k))
    [IsIntegral (pullback (Spec.algebraMap k K) f : Scheme)]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    [Algebra (pullback (Spec.algebraMap k K) f : Scheme).functionField Ω]
    [IsSepClosure (pullback (Spec.algebraMap k K) f : Scheme).functionField Ω]
    (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k K) f)
    (hx : x = (pullback (Spec.algebraMap k K) f : Scheme).genericExtensionMorphism Ω)
    (σ : Gal(K/k)) :
    let p := pullback.snd (Spec.algebraMap k K) f
    let π := arithmeticFundamentalGroupHom k K f (x ≫ p)
    let θ := (coefficientBaseChangeIso k K f σ).hom
    ∀ t : fiber (x ≫ θ) ≅ fiber x,
      ∃ a : π₁ᵉᵗ(x ≫ p), π a = σ⁻¹ ∧
        ∀ v : π₁ᵉᵗ(x),
          fundamentalGroupHom p x (t.conjAut (fundamentalGroupHom θ x v)) =
            a * fundamentalGroupHom p x v * a⁻¹ := by
  intro p π θ t
  let j := pullback.fst (Spec.algebraMap k K) f
  let i := (Spec.preimage (x ≫ j)).hom
  let _ : Algebra K Ω := i.toAlgebra
  let _ : Algebra k Ω := (i.comp (algebraMap k K)).toAlgebra
  let _ : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' rfl
  have hcoef : x ≫ j = ξ K Ω := (Spec.map_preimage (x ≫ j)).symm
  have hbase : (x ≫ p) ≫ f = ξ k Ω := by
    calc
      (x ≫ p) ≫ f = (x ≫ j) ≫ Spec.algebraMap k K := by
        rw [Category.assoc, Category.assoc, Limits.pullback.condition]
      _ = ξ k Ω := hcoef ▸ fieldGeometricPoint_comp k K Ω
  obtain ⟨a, _, hpoint, hlabel⟩ :=
    genericCoefficient_sourceAction_conjugateLabel k K X f Ω x hx hcoef hbase σ
  let e := Scheme.Spec.mapIso a.toCommRingCatIso.op
  have he : e.hom ≫ x = x ≫ θ := hpoint
  have hp : e.hom ≫ (x ≫ p) = x ≫ p := by
    rw [← Category.assoc, he, Category.assoc, coefficientBaseChangeIso_hom_snd]
  have hlabel' : π (Aut.of (fiberSourceIso (x ≫ p) e ≪≫ eqToIso (congrArg fiber hp))) = σ :=
    hlabel.trans (GaloisCohomology.galois_conjugation_eq_of_finite_base k K _ σ)
  obtain ⟨g, hg, t₀, hRel⟩ :=
    exists_coefficientPath_realizes_arithmeticConjugation k K f x σ e he hp hlabel'
  obtain ⟨z, hz, hZ⟩ := exists_arithmeticLift_of_coefficientPath k K f x θ t₀ t g hRel
  exact ⟨z, hz.trans hg, hZ⟩

end AnabelianGeometry.ArithmeticIsomorphisms

open AnabelianGeometry.ArithmeticIsomorphisms

namespace EtaleFundamentalGroups.Tame

/-- The tame arithmetic lift over the original finite residue field gives
the action on the actual completed closed open. -/
theorem exists_finiteResidue_tameArithmeticLift_of_coefficientSquare
    (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K]
    [IsAlgClosure k K] [IsSepClosure k K] [IsGalois k K] [IsSepClosed K]
    {C X U : Scheme} [IsIntegral C] [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (i : X ⟶ C) [IsOpenImmersion i] :
    let f := i ≫ c
    let β := Spec.algebraMap k K
    let V := pullback β f
    let v := pullback.snd β f
    ∀ [IsIntegral V] {Ω : Type} [Field Ω] [IsSepClosed Ω]
      [Algebra V.functionField Ω] [IsSepClosure V.functionField Ω]
      (J : U ≅ V) (x : Spec (.of Ω) ⟶ U),
    let y := x ≫ J.hom
    y = (V : Scheme).genericExtensionMorphism Ω →
    ∀ (σ : Gal(K/k)) (A : U ≅ U),
    let θ := (coefficientBaseChangeIso k K f σ).hom
    A.hom ≫ J.hom = J.hom ≫ θ →
    ∀ (t : fiber (x ≫ A.hom) ≅ fiber x),
    let π := tameArithmeticProjection k K c i (y ≫ v)
    let q := tameProjection c i (y ≫ v)
    let g := q.comp ((fundamentalGroupHom v y).comp (fundamentalGroupHom J.hom x))
    ∃ z : π₁ᵗ(c, i, y ≫ v), π z = σ⁻¹ ∧
      ∀ a : π₁ᵉᵗ(x), g (t.conjAut (fundamentalGroupHom A.hom x a)) =
        z * g a * z⁻¹ := by
  intro f β V v hV Ω hField hSep hAlg hClosure J x y hy σ A θ hComm t π q g
  have hs : (x ≫ A.hom) ≫ J.hom = y ≫ θ := by rw [Category.assoc, hComm, ← Category.assoc]
  let t' := pointedFiberPathMap J.hom (x ≫ A.hom) x (y ≫ θ) y hs rfl t
  have hNat (a : π₁ᵉᵗ(x)) :
      fundamentalGroupHom J.hom x (t.conjAut (fundamentalGroupHom A.hom x a)) =
      t'.conjAut (fundamentalGroupHom θ y (fundamentalGroupHom J.hom x a)) :=
    relativePath_comp_of_commuting_square A.hom θ J.hom J.hom hComm x x t a
  obtain ⟨z, hz, hZ⟩ := exists_finiteResidue_arithmeticLift_of_coefficientPath k K f y hy σ t'
  refine ⟨q z, (tameArithmeticProjection_apply_projection k K c i (y ≫ v) z).trans hz, ?_⟩
  intro a
  change q (fundamentalGroupHom v y
      (fundamentalGroupHom J.hom x (t.conjAut (fundamentalGroupHom A.hom x a)))) = _
  rw [hNat, hZ, map_mul, map_mul, map_inv]
  rfl

end EtaleFundamentalGroups.Tame
