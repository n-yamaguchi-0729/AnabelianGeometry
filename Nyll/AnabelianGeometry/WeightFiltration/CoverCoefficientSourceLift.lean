/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FunctionFields.GenericPointNaturality

public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoefficientBaseChangeIso
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Nyll.SchemeTheory.FunctionFields.GenericSourceIso
public import Nyll.EtaleFundamentalGroups.GeometricFiber.SourceIsoConjugation
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceConjugation
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticCoverGeometricComponent
public import Nyll.EtaleFundamentalGroups.Inertia.GenericGaloisMapComparison
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AnabelianGeometry.WeightFiltration.ArithmeticAlignedCoefficientEmbedding

/-! # One coefficient lift at the generic points of a curve and its cover -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EtaleFundamentalGroups AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Inertia AlgebraicCurve KummerTheory

namespace AnabelianGeometry.WeightFiltration

/-- The same coefficient automorphism lifts at both original generic
points, with their actual field embeddings into the common closure.
On the original covering scheme it fixes the chosen arithmetic point. -/
theorem exists_coefficientSourceLift_of_cover
    (k κ : Type) [Field k] [Field κ] [Algebra k κ]
    {X V : Scheme} (f : X ⟶ Spec (.of k)) (p : V ⟶ X)
    [IsIntegral (pullback (Spec.algebraMap k κ) f : Scheme)]
    [IsIntegral (pullback (Spec.algebraMap k κ) (p ≫ f) : Scheme)]
    (Ω : Type) [Field Ω] [Algebra κ Ω]
    [Algebra (pullback (Spec.algebraMap k κ) f : Scheme).functionField Ω]
    [Algebra (pullback (Spec.algebraMap k κ) (p ≫ f) : Scheme).functionField Ω]
    [IsSepClosure (pullback (Spec.algebraMap k κ) (p ≫ f) : Scheme).functionField Ω] :
    let c := Spec.algebraMap k κ
    let Y := (pullback c f : Scheme)
    let W := (pullback c (p ≫ f) : Scheme)
    let y := Y.genericExtensionMorphism Ω
    let w := W.genericExtensionMorphism Ω
    ∀ (_ : w ≫ coefficientModelMap c f p = y)
      (_ : y ≫ pullback.fst c f = ξ κ Ω) (σ : Gal(κ/k)),
    let θ := coefficientBaseChangeIso k κ f σ
    let Θ := coefficientBaseChangeIso k κ (p ≫ f) σ
    ∃ a : Ω ≃+* Ω,
      (∀ x : Y.functionField, a (algebraMap Y.functionField Ω x) = algebraMap Y.functionField Ω
        (θ.hom.functionFieldRingEquivOfIsOpenImmersion x)) ∧
      (∀ x : W.functionField, a (algebraMap W.functionField Ω x) = algebraMap W.functionField Ω
        (Θ.hom.functionFieldRingEquivOfIsOpenImmersion x)) ∧
      a.toRingHom.comp (algebraMap κ Ω) = (algebraMap κ Ω).comp σ.toRingHom ∧
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ y = y ≫ θ.hom ∧
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ (w ≫ pullback.snd c (p ≫ f)) =
        w ≫ pullback.snd c (p ≫ f) := by
  intro c Y W y w hproj hcoef σ θ Θ
  let d := coefficientModelMap c f p
  let z := Spec.map (CommRingCat.ofHom σ.toRingHom)
  have hd₁ : d ≫ pullback.fst c f = pullback.fst c (p ≫ f) := pullback.lift_fst _ _ _
  have hd₂ : d ≫ pullback.snd c f = pullback.snd c (p ≫ f) ≫ p := pullback.lift_snd _ _ _
  have hθ₁ : θ.hom ≫ pullback.fst c f = pullback.fst c f ≫ z :=
    coefficientBaseChangeIso_hom_fst k κ f σ
  have hθ₂ : θ.hom ≫ pullback.snd c f = pullback.snd c f :=
    coefficientBaseChangeIso_hom_snd k κ f σ
  have hΘ₁ : Θ.hom ≫ pullback.fst c (p ≫ f) = pullback.fst c (p ≫ f) ≫ z :=
    coefficientBaseChangeIso_hom_fst k κ (p ≫ f) σ
  have hΘ₂ : Θ.hom ≫ pullback.snd c (p ≫ f) = pullback.snd c (p ≫ f) :=
    coefficientBaseChangeIso_hom_snd k κ (p ≫ f) σ
  have hd : Θ.hom ≫ d = d ≫ θ.hom := by
    apply pullback.hom_ext
    · calc
        (Θ.hom ≫ d) ≫ pullback.fst c f = pullback.fst c (p ≫ f) ≫ z := by
          rw [Category.assoc, hd₁, hΘ₁]
        _ = (d ≫ θ.hom) ≫ pullback.fst c f := by
          rw [Category.assoc, hθ₁, ← Category.assoc, hd₁]
    · calc
        (Θ.hom ≫ d) ≫ pullback.snd c f = pullback.snd c (p ≫ f) ≫ p := by
          rw [Category.assoc, hd₂, ← Category.assoc, hΘ₂]
        _ = (d ≫ θ.hom) ≫ pullback.snd c f := by
          rw [Category.assoc, hθ₂, hd₂]
  obtain ⟨a, hw, hpointW⟩ := exists_genericPoint_sourceIso Θ Ω
  let b := Spec.map (CommRingCat.ofHom a.toRingHom)
  have hw' : b ≫ w = w ≫ Θ.hom := hpointW
  have hy : w ≫ d = y := hproj
  have hpoint : b ≫ y = y ≫ θ.hom := by
    rw [← hy, ← Category.assoc, hw', Category.assoc, hd, ← Category.assoc]
  have hbase : b ≫ (w ≫ pullback.snd c (p ≫ f)) = w ≫ pullback.snd c (p ≫ f) := by
    rw [← Category.assoc, hw', Category.assoc, hΘ₂]
  let qY := Y.fromSpecStalk (genericPoint Y)
  let eF := θ.hom.functionFieldRingEquivOfIsOpenImmersion
  have hgen : Spec.map (CommRingCat.ofHom eF.toRingHom) ≫ qY = qY ≫ θ.hom :=
    EtaleFundamentalGroups.Spec_functionFieldMap_fromSpecStalk θ.hom
      θ.hom.homeomorph.surjective.denseRange
  have hcoeff : a.toRingHom.comp (algebraMap κ Ω) = (algebraMap κ Ω).comp σ.toRingHom := by
    have he := congrArg (fun h => h ≫ pullback.fst c f) hpoint
    rw [Category.assoc, hcoef, Category.assoc, hθ₁,
      ← Category.assoc, hcoef] at he
    have hs : Spec.map (CommRingCat.ofHom (a.toRingHom.comp (algebraMap κ Ω))) =
        Spec.map (CommRingCat.ofHom ((algebraMap κ Ω).comp σ.toRingHom)) := by
      rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp]
      exact he
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hs)
  have hY : a.toRingHom.comp (algebraMap Y.functionField Ω) =
      (algebraMap Y.functionField Ω).comp eF.toRingHom := by
    have hs : Spec.map (CommRingCat.ofHom (a.toRingHom.comp (algebraMap Y.functionField Ω))) =
        Spec.map (CommRingCat.ofHom ((algebraMap Y.functionField Ω).comp eF.toRingHom)) := by
      apply (cancel_mono qY).mp
      rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
        Category.assoc, Category.assoc, hgen, ← Category.assoc]
      exact hpoint
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hs)
  exact ⟨a, fun x => DFunLike.congr_fun hY x, hw, hcoeff, hpoint, hbase⟩

/-- A source lift that fixes the actual chosen covering point belongs to
the point stabilizer defining the original arithmetic cover. -/
theorem coefficientSourceLift_mem_coverStabilizer
    {X : Scheme} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X) (W : FiniteEtale X)
    (z : Spec (.of Ω) ⟶ W.left) (hz : z ≫ W.hom = x)
    (e : Spec (.of Ω) ≅ Spec (.of Ω)) (he : e.hom ≫ z = z) :
    let heξ : e.hom ≫ x = x :=
      (congrArg (e.hom ≫ ·) hz).symm.trans
        ((Category.assoc e.hom z W.hom).symm.trans
          ((congrArg (· ≫ W.hom) he).trans hz))
    let γ := Aut.of (fiberSourceIso x e ≪≫ eqToIso (congrArg fiber heξ))
    let w := (fiberObjEquivHom x W).symm (Over.homMk z hz)
    γ ∈ MulAction.stabilizer π₁ᵉᵗ(x) w := by
  intro heξ γ w
  apply MulAction.mem_stabilizer_iff.mpr
  apply (fiberObjEquivHom x W).injective
  apply Over.OverMorphism.ext
  have hw : (fiberObjEquivHom x W w).left = z :=
    congrArg (fun q => q.left) ((fiberObjEquivHom x W).apply_symm_apply (Over.homMk z hz))
  exact (fiberSourceIso_aut_point x e heξ W w).trans
    ((congrArg (e.hom ≫ ·) hw).trans (he.trans hw.symm))

/-- Compatible ambient actions give the semilinear automorphism of the
original function field with the specified coefficient label. -/
def semilinearAut_of_coefficientSource
    {κ L Ω : Type} [Field κ] [Field L] [Field Ω]
    [Algebra κ L] [Algebra L Ω] [Algebra κ Ω] [IsScalarTower κ L Ω]
    (σ : κ ≃+* κ) (g : L ≃+* L) (a : Ω ≃+* Ω)
    (hg : ∀ x : L, a (algebraMap L Ω x) = algebraMap L Ω (g x))
    (ha : a.toRingHom.comp (algebraMap κ Ω) = (algebraMap κ Ω).comp σ.toRingHom) :
    SemilinearAut κ L := by
  refine ⟨⟨g, σ⟩, ?_⟩
  intro c
  change g (algebraMap κ L c) = algebraMap κ L (σ c)
  apply (algebraMap L Ω).injective
  calc
    algebraMap L Ω (g (algebraMap κ L c)) = a (algebraMap L Ω (algebraMap κ L c)) := (hg _).symm
    _ = a (algebraMap κ Ω c) := congrArg a (IsScalarTower.algebraMap_apply κ L Ω c).symm
    _ = algebraMap κ Ω (σ c) := DFunLike.congr_fun ha c
    _ = algebraMap L Ω (algebraMap κ L (σ c)) := IsScalarTower.algebraMap_apply κ L Ω (σ c)

/-- The same source lift conjugates the literal absolute geometric map
inside the arithmetic group, before passing to a retained quotient. -/
theorem absoluteGenericGalois_source_conjugation
    {Y X : Scheme} [IsIntegral Y] (d : Y ⟶ X)
    {Ω : Type} [Field Ω] [Algebra Y.functionField Ω]
    [IsSepClosure Y.functionField Ω] [IsSepClosed Ω]
    (f : Y.functionField ≃+* Y.functionField) (a : Ω ≃+* Ω)
    (hf : ∀ t : Y.functionField,
      a (algebraMap Y.functionField Ω t) = algebraMap Y.functionField Ω (f t))
    (hsource : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ (Y.genericExtensionMorphism Ω ≫ d) =
      Y.genericExtensionMorphism Ω ≫ d) :
    let y := Y.genericExtensionMorphism Ω
    let x := y ≫ d
    let e := Scheme.Spec.mapIso a.toCommRingCatIso.op
    let γ := Aut.of (fiberSourceIso x e ≪≫ eqToIso (congrArg fiber hsource))
    let q := (fundamentalGroupHom d y).toMonoidHom.comp
      (absoluteGenericGaloisToFundamentalGroup Y Ω)
    ∀ ρ : Gal(Ω/Y.functionField),
      q (semilinearGaloisConjugateEquiv f a hf ρ) = γ * q ρ * γ⁻¹ := by
  intro y x e γ q ρ
  let p := Y.fromSpecStalk (genericPoint Y)
  have hq : q = (fundamentalGroupHom d y).toMonoidHom.comp
      (fieldSourceAbsoluteGaloisHom Y.functionField Ω p).toMonoidHom :=
    congrArg ((fundamentalGroupHom d y).toMonoidHom.comp)
      (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom Y Ω)
  rw [hq]
  exact fundamentalGroupHom_semilinear_conjugate p d f a hf hsource ρ

/-- The stabilizer of the same pointed geometric pullback is the
geometric preimage of the original arithmetic cover stabilizer. -/
theorem pullback_cover_stabilizer_eq_comap
    {Y X : Scheme} [ConnectedSpace Y] [ConnectedSpace X]
    (d : Y ⟶ X) {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ Y) (W : FiniteEtale X)
    (w : (fiber (y ≫ d)).obj W) :
    let e := (pullbackFiberIso d y).app W
    let z : (fiber y).obj ((FiniteEtale.pullback d).obj W) := e.inv w
    MulAction.stabilizer π₁ᵉᵗ(y) z =
      (MulAction.stabilizer π₁ᵉᵗ(y ≫ d) w).comap (fundamentalGroupHom d y).toMonoidHom := by
  intro e z
  have hw : e.hom z = w := ConcreteCategory.congr_hom e.inv_hom_id w
  let t := (functorToContActionCompIso (FiniteEtale.pullback d) (pullbackFiberIso d y)).app W
  have h (a : π₁ᵉᵗ(y)) : e.hom (a • z) = fundamentalGroupHom d y a • w := by
    have he := ConcreteCategory.congr_hom (t.hom.hom.comm a) z
    change e.hom (a • z) = fundamentalGroupHom d y a • e.hom z at he
    exact he.trans (congrArg (fundamentalGroupHom d y a • ·) hw)
  ext a
  change a ∈ MulAction.stabilizer _ z ↔
    fundamentalGroupHom d y a ∈ MulAction.stabilizer _ w
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff]
  exact ⟨fun he => (h a).symm.trans ((congrArg e.hom he).trans hw),
    fun he => (ConcreteCategory.bijective_of_isIso e.hom).injective
      ((h a).trans (he.trans hw.symm))⟩

/-- At a fixed point of an arithmetic cover the source automorphism
lies in the covering subgroup and projects to its coefficient action. -/
theorem coefficientSourceLift_cover_arithmetic_label
    (k κ Ω : Type) [Field k] [Field κ] [Field Ω]
    [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsSepClosed Ω]
    [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
    {X : Scheme} (f : X ⟶ Spec (.of k)) (V : FiniteEtale X)
    (x : Spec (.of Ω) ⟶ X) (z : Spec (.of Ω) ⟶ V.left) (hz : z ≫ V.hom = x)
    (hbase : x ≫ f = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hbase)).symm =
      ((nonempty_fiber_iso (x ≫ f) (ξ k κ)).some).symm)
    (a : Ω ≃+* Ω) (σ : Gal(κ/k))
    (haκ : a.toRingHom.comp (algebraMap κ Ω) = (algebraMap κ Ω).comp σ.toRingHom)
    (hzfix : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ z = z)
    (hxfix : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ x = x) :
    let e := Scheme.Spec.mapIso a.toCommRingCatIso.op
    let γ := Aut.of (fiberSourceIso x e ≪≫ eqToIso (congrArg fiber hxfix))
    let w := (fiberObjEquivHom x V).symm (Over.homMk z hz)
    γ ∈ MulAction.stabilizer π₁ᵉᵗ(x) w ∧ arithmeticFundamentalGroupHom k κ f x γ = σ := by
  intro e γ w
  have he : e.hom = Spec.map (CommRingCat.ofHom a.toRingHom) := rfl
  exact ⟨coefficientSourceLift_mem_coverStabilizer x V z hz e hzfix,
    arithmeticFundamentalGroupHom_sourceAction_of_alignedComparison k κ Ω f x hbase halign
      e a.toRingHom he σ haκ hxfix⟩

end AnabelianGeometry.WeightFiltration
