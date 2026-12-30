/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module


public import Nyll.AnabelianGeometry.WeightFiltration.AlignedBoundaryGeometricGaloisAction

/-! # Literal coefficient action on split boundary places -/

@[expose] public section

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicCurve
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open SchemeTheory EtaleFundamentalGroups.Inertia ProCGroups.Abelian NeronModelInfra
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AlgebraicGeometry

universe u

/-- A point coming from an original rational section is fixed by the
semilinear action given by the actual coefficient and projection squares. -/
theorem descendedBoundarySection_semilinearFixed
    {k K : Type u} [Field k] [Field K] [Algebra k K] {C X : Scheme.{u}}
    (c : C ⟶ Spec (.of k)) (d : X ⟶ Spec (.of K))
    (e : X ≅ Limits.pullback c (Spec.algebraMap k K))
    (he : e.hom ≫ Limits.pullback.snd c (Spec.algebraMap k K) = d)
    (mark : SchemeHomOver (𝟙 (Spec (.of k))) c)
    (x : SchemeHomOver (𝟙 (Spec (.of K))) d)
    (hx : x.val ≫ e.hom ≫ Limits.pullback.fst c (Spec.algebraMap k K) =
      Spec.algebraMap k K ≫ mark.val)
    (σ : K ≃ₐ[k] K) (θ : X ≅ X)
    (hθ : θ.hom ≫ e.hom ≫ Limits.pullback.fst c (Spec.algebraMap k K) =
      e.hom ≫ Limits.pullback.fst c (Spec.algebraMap k K))
    (hθBase : θ.hom ≫ d = d ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)) :
    x.val ≫ θ.hom = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.val := by
  let σS := Spec.map (CommRingCat.ofHom σ.toRingHom)
  have hσ : σS ≫ Spec.algebraMap k K = Spec.algebraMap k K := by
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k K)) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f : k →+* K => Spec.map (CommRingCat.ofHom f))
      (RingHom.ext σ.commutes)
  apply (cancel_mono e.hom).mp
  apply Limits.pullback.hom_ext
  · simp only [Category.assoc, hθ, hx]
    exact ((Category.assoc σS (Spec.algebraMap k K) mark.val).symm.trans
      (congrArg (· ≫ mark.val) hσ)).symm
  · simp only [Category.assoc, he, hθBase, x.property, Category.comp_id]
    change x.val ≫ d ≫ σS = σS
    rw [← Category.assoc, x.property, Category.id_comp]

end AlgebraicGeometry

namespace AnabelianGeometry.WeightFiltration

variable
    (k K : Type) [Field k] [Field K] [CharZero K] [IsAlgClosed K]
    [Algebra k K] [IsSepClosure k K]
    {C U : Scheme} [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of k)) (i : U ⟶ C)


variable
    [IsIntegral (Limits.pullback (specMap k K) (i ≫ c))] [CompactSpace ↑(Limits.pullback (specMap
      k K) (i ≫ c))]
    {F : Type} [Field F] [Algebra K F]
    (M : CurveModel K F)
    (eC : M.C ≅ pullback c (specMap k K))
    (heC : eC.hom ≫ pullback.snd c (specMap k K) = M.toBase)
    (j : (Limits.pullback (specMap k K) (i ≫ c)) ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hproj : j ≫ eC.hom ≫ pullback.fst c (specMap k K) = pullback.snd (specMap k K) (i ≫ c) ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (specMap k K) (i ≫ c))
    [Algebra F (Limits.pullback (specMap k K) (i ≫ c)).functionField]
    (hfield : algebraMap F (Limits.pullback (specMap k K) (i ≫ c)).functionField =
      (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra (Limits.pullback (specMap k K) (i ≫ c)).functionField Ω]
      [Algebra F Ω]
    [IsScalarTower F (Limits.pullback (specMap k K) (i ≫ c)).functionField Ω]
    [IsSepClosed Ω] [IsSepClosure (Limits.pullback (specMap k K) (i ≫ c)).functionField Ω]
      [IsSepClosure F Ω]
    [∀ p : M.openBoundaryPlaces j, Algebra p.val.toValuationSubring Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower p.val.toValuationSubring F Ω]
    [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower K p.val.toValuationSubring Ω]
    (Q : ∀ p : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω))
    [∀ p, (Q p).IsMaximal]

include eC heC hproj hbase in
/-- The corrected arithmetic action on each split cusp agrees with the
coefficient action on its boundary roots. -/
theorem splitBoundary_geometric_root_action_conjugateLabel :
    let η := Spec.map (CommRingCat.ofHom (algebraMap (Limits.pullback (specMap k K) (i ≫
      c)).functionField Ω))
    let xi := η ≫ (Limits.pullback (specMap k K) (i ≫ c)).fromSpecStalk (genericPoint
      (↑(Limits.pullback (specMap k K) (i ≫ c)) : Type))
    ∀ (_hcoef : xi ≫ pullback.fst (specMap k K) (i ≫ c) = ξ K Ω)
      (hactualBase : (xi ≫ pullback.snd (specMap k K) (i ≫ c)) ≫ (i ≫ c) = ξ k Ω),
    (∀ p : M.openBoundaryPlaces j,
      ∃ (mark : SchemeHomOver (𝟙 (Spec (.of k))) c)
        (x : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase),
        M.pointEquivPlace x = p.val ∧
        x.val ≫ eC.hom ≫ pullback.fst c (specMap k K) = specMap k K ≫ mark.val) →
    let δ := coefficientProjectionConjugator k K Ω (i ≫ c)
      (xi ≫ pullback.snd (specMap k K) (i ≫ c)) hactualBase
    ∀ (σ : K ≃ₐ[k] K) (p : M.openBoundaryPlaces j)
      (t : (primeToRootsSystem K K).inverseLimit),
      geometricAbelianGaloisAction k K U (i ≫ c) xi (δ * σ * δ⁻¹)
        (boundaryPlaceInertiaHom M j hj hfield Q p t) =
      boundaryPlaceInertiaHom M j hj hfield Q p
        (primeToRootsCoefficientMap K K σ.toRingHom t) := by
  intro η xi hcoef hactualBase hsplit δ σ p t
  obtain ⟨θ, g, hθproj, hθbase, _, hθpoint, hS, haction⟩ :=
    boundary_geometric_root_action_conjugateLabel
      k K c i M eC heC j hj hproj hbase hfield Q hcoef hactualBase σ
  obtain ⟨mark, x, hxPlace, hxProj⟩ := hsplit p
  have hx := AlgebraicGeometry.descendedBoundarySection_semilinearFixed
    c M.toBase eC heC mark x hxProj σ θ hθproj hθbase
  have hp : p.val = g • p.val := by
    simpa only [hxPlace] using hθpoint x x hx
  have hlabel : (⟨g • p.val, (hS p.val).mp p.property⟩ : M.openBoundaryPlaces j) = p :=
    Subtype.ext hp.symm
  rw [haction, hlabel]

include eC heC hproj hbase in
/-- The action on each actual split cusp agrees with the coefficient action on
its boundary roots. -/
theorem splitBoundary_geometric_root_action_of_alignedComparison :
    let η := Spec.map (CommRingCat.ofHom (algebraMap (Limits.pullback (specMap k K) (i ≫
      c)).functionField Ω))
    let xi := η ≫ (Limits.pullback (specMap k K) (i ≫ c)).fromSpecStalk (genericPoint
      (↑(Limits.pullback (specMap k K) (i ≫ c)) : Type))
    ∀ (_hcoef : xi ≫ pullback.fst (specMap k K) (i ≫ c) = ξ K Ω)
      (hactualBase : (xi ≫ pullback.snd (specMap k K) (i ≫ c)) ≫ (i ≫ c) = ξ k Ω)
      (_halign : fieldFiberExtensionIso k K Ω ≪≫
        (eqToIso (congrArg fiber hactualBase)).symm =
          ((nonempty_fiber_iso
            ((xi ≫ pullback.snd (specMap k K) (i ≫ c)) ≫ (i ≫ c))
            (ξ k K)).some).symm),
    (∀ p : M.openBoundaryPlaces j,
      ∃ (mark : SchemeHomOver (𝟙 (Spec (.of k))) c)
        (x : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase),
        M.pointEquivPlace x = p.val ∧
        x.val ≫ eC.hom ≫ pullback.fst c (specMap k K) = specMap k K ≫ mark.val) →
    ∀ (σ : K ≃ₐ[k] K) (p : M.openBoundaryPlaces j)
      (t : (primeToRootsSystem K K).inverseLimit),
      geometricAbelianGaloisAction k K U (i ≫ c) xi σ
        (boundaryPlaceInertiaHom M j hj hfield Q p t) =
      boundaryPlaceInertiaHom M j hj hfield Q p
        (primeToRootsCoefficientMap K K σ.toRingHom t) := by
  intro η xi hcoef hactualBase halign hsplit σ p t
  let p₀ := pullback.snd (specMap k K) (i ≫ c)
  have H := splitBoundary_geometric_root_action_conjugateLabel
    k K c i M eC heC j hj hproj hbase hfield Q hcoef hactualBase hsplit σ p t
  have hδ := coefficientProjectionConjugator_eq_one_of_aligned k K Ω
    (i ≫ c) (xi ≫ p₀) hactualBase halign
  dsimp only [p₀, xi, η] at hδ
  simpa only [hδ, _root_.one_mul, inv_one, _root_.mul_one] using H

end AnabelianGeometry.WeightFiltration
