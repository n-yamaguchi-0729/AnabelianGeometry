/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueArithmeticPathLift
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.AlignedConstantCoverKummerLabel
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameGenericMarking

/-! # Arithmetic labels at a marked geometric residue point -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory AnabelianGeometry.WeightFiltration

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- The coefficient action at an actual geometric generic point has the inverse
arithmetic label conjugated by the fixed coefficient-field comparison. -/
theorem exists_residue_arithmeticLift_of_coefficientPath_conjugateLabel
    (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K] [IsSepClosed K]
    {X : Scheme} [CompactSpace X] [QuasiSeparatedSpace X] (f : X ⟶ Spec (.of k))
    [IsIntegral (pullback (Spec.algebraMap k K) f : Scheme)]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    [Algebra (pullback (Spec.algebraMap k K) f : Scheme).functionField Ω]
    [IsSepClosure (pullback (Spec.algebraMap k K) f : Scheme).functionField Ω]
    (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k K) f)
    (hx : x = (pullback (Spec.algebraMap k K) f : Scheme).genericExtensionMorphism Ω)
    (hcoef : x ≫ pullback.fst (Spec.algebraMap k K) f = ξ K Ω)
    (hbase : (x ≫ pullback.snd (Spec.algebraMap k K) f) ≫ f = ξ k Ω)
    (σ : Gal(K/k)) :
    let p := pullback.snd (Spec.algebraMap k K) f
    let π := arithmeticFundamentalGroupHom k K f (x ≫ p)
    let θ := (coefficientBaseChangeIso k K f σ).hom
    let δ := sharedKummerArithmeticLabel k K Ω
    ∀ t : fiber (x ≫ θ) ≅ fiber x,
      ∃ a : π₁ᵉᵗ(x ≫ p), π a = δ * σ⁻¹ * δ⁻¹ ∧
        ∀ v : π₁ᵉᵗ(x),
          fundamentalGroupHom p x (t.conjAut (fundamentalGroupHom θ x v)) =
            a * fundamentalGroupHom p x v * a⁻¹ := by
  intro p π θ δ t
  obtain ⟨a, _, hpoint, hlabel⟩ :=
    genericCoefficient_sourceAction_conjugateLabel k K X f Ω x hx hcoef hbase σ
  let e := Scheme.Spec.mapIso a.toCommRingCatIso.op
  have he : e.hom ≫ x = x ≫ θ := hpoint
  have hp : e.hom ≫ (x ≫ p) = x ≫ p := by
    rw [← Category.assoc, he, Category.assoc, coefficientBaseChangeIso_hom_snd]
  let g : π₁ᵉᵗ(x ≫ p) := Aut.of (fiberSourceIso (x ≫ p) e ≪≫ eqToIso (congrArg fiber hp))
  have hg : π g = δ * σ * δ⁻¹ :=
    hlabel.trans (by rw [coefficientProjectionConjugator_eq_shared_label k K Ω f (x ≫ p) hbase])
  have hInv : π g⁻¹ = δ * σ⁻¹ * δ⁻¹ := by
    rw [map_inv, hg]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  let s := fiberSourceIso x e
  let t₀ : fiber (x ≫ θ) ≅ fiber x := eqToIso (congrArg fiber he.symm) ≪≫ s.symm
  have hAction (v : π₁ᵉᵗ(x)) :
      fundamentalGroupHom p x (t₀.conjAut (fundamentalGroupHom θ x v)) =
        g⁻¹ * fundamentalGroupHom p x v * (g⁻¹)⁻¹ := by
    have hpointed (y : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k K) f) (hy : x ≫ θ = y) :
        pointedFundamentalGroupHom θ x y hy v =
          (eqToIso (congrArg fiber hy)).conjAut (fundamentalGroupHom θ x v) := by
      subst y
      rfl
    have h := fundamentalGroupHom_sourceDeck_conjugate x e p θ
      (coefficientBaseChangeIso_hom_snd k K f σ) he v
    change fundamentalGroupHom p x
        (s.symm.conjAut (pointedFundamentalGroupHom θ x (e.hom ≫ x) he.symm v)) =
          g⁻¹ * fundamentalGroupHom p x v * g at h
    simpa only [t₀, Iso.trans_conjAut, hpointed _ he.symm, inv_inv] using h
  obtain ⟨z, hz, hZ⟩ := exists_arithmeticLift_of_coefficientPath k K f x θ t₀ t g⁻¹ hAction
  exact ⟨z, hz.trans hInv, hZ⟩

end AnabelianGeometry.ArithmeticIsomorphisms

open AnabelianGeometry.ArithmeticIsomorphisms

namespace EtaleFundamentalGroups.Tame

/-- The actual closed-open coefficient action lifts to the tame arithmetic
group with the same inverse coefficient label. -/
theorem exists_residue_tameArithmeticLift_of_coefficientSquare_conjugateLabel
    (k K : Type) [Field k] [Field K] [Algebra k K]
    [IsAlgClosure k K] [IsSepClosure k K] [IsSepClosed K]
    {C X U : Scheme} [IsIntegral C] [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (i : X ⟶ C) [IsOpenImmersion i] :
    let f := i ≫ c
    let β := Spec.algebraMap k K
    let V := pullback β f
    let v := pullback.snd β f
    ∀ [IsIntegral V] {Ω : Type} [Field Ω] [IsSepClosed Ω]
      [Algebra V.functionField Ω] [IsSepClosure V.functionField Ω]
      [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
      (J : U ≅ V) (x : Spec (.of Ω) ⟶ U),
    let y := x ≫ J.hom
    y = (V : Scheme).genericExtensionMorphism Ω →
    y ≫ pullback.fst β f = ξ K Ω → (y ≫ v) ≫ f = ξ k Ω →
    ∀ (σ : Gal(K/k)) (A : U ≅ U),
    let θ := (coefficientBaseChangeIso k K f σ).hom
    A.hom ≫ J.hom = J.hom ≫ θ →
    ∀ (t : fiber (x ≫ A.hom) ≅ fiber x),
    let π := tameArithmeticProjection k K c i (y ≫ v)
    let q := tameProjection c i (y ≫ v)
    let g := q.comp ((fundamentalGroupHom v y).comp (fundamentalGroupHom J.hom x))
    let δ := sharedKummerArithmeticLabel k K Ω
    ∃ z : π₁ᵗ(c, i, y ≫ v), π z = δ * σ⁻¹ * δ⁻¹ ∧
      ∀ a : π₁ᵉᵗ(x), g (t.conjAut (fundamentalGroupHom A.hom x a)) =
        z * g a * z⁻¹ := by
  intro f β V v hV Ω hField hSep hAlg hClosure hKΩ hkΩ hTower
    J x y hy hcoef hbase σ A θ hComm t π q g δ
  have hs : (x ≫ A.hom) ≫ J.hom = y ≫ θ := by rw [Category.assoc, hComm, ← Category.assoc]
  let t' := pointedFiberPathMap J.hom (x ≫ A.hom) x (y ≫ θ) y hs rfl t
  have hNat (a : π₁ᵉᵗ(x)) :
      fundamentalGroupHom J.hom x (t.conjAut (fundamentalGroupHom A.hom x a)) =
      t'.conjAut (fundamentalGroupHom θ y (fundamentalGroupHom J.hom x a)) :=
    relativePath_comp_of_commuting_square A.hom θ J.hom J.hom hComm x x t a
  obtain ⟨z, hz, hZ⟩ :=
    exists_residue_arithmeticLift_of_coefficientPath_conjugateLabel k K f y hy hcoef hbase σ t'
  refine ⟨q z, (tameArithmeticProjection_apply_projection k K c i (y ≫ v) z).trans hz, ?_⟩
  intro a
  change q (fundamentalGroupHom v y
      (fundamentalGroupHom J.hom x (t.conjAut (fundamentalGroupHom A.hom x a)))) = _
  rw [hNat, hZ, map_mul, map_mul, map_inv]
  rfl

/-- The actual coefficient embedding supplied by an aligned generic marking
makes the arithmetic conjugator the identity. -/
theorem TameGenericMarking.sharedCoefficientLabel_eq_one
    (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K] [IsSepClosed K]
    {X : Scheme} [IsIntegral X] (f : X ⟶ Spec (.of k))
    [IsIntegral (pullback (Spec.algebraMap k K) f : Scheme)]
    (M : TameGenericMarking k K f) :
    let Ω := SeparableClosure X.functionField
    let _ : Algebra k Ω := M.baseAlgebra
    let _ : Algebra K Ω := M.geometricAlgebra
    let _ : IsScalarTower k K Ω := M.coefficientTower
    sharedKummerArithmeticLabel k K Ω = 1 := by
  intro Ω hBase hGeometric hTower
  let x := X.genericExtensionMorphism Ω
  have hShared := coefficientProjectionConjugator_eq_shared_label k K Ω f x M.overBase
  have hOne := coefficientProjectionConjugator_eq_one_of_aligned k K Ω f x M.overBase M.aligned
  exact hShared.symm.trans hOne

end EtaleFundamentalGroups.Tame
