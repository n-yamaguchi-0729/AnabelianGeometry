/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Sheaves.IdealSheafComap
public import Nyll.SchemeTheory.Divisors.FlatPullback
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.IsTensorProduct
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleInvertibleZeroSchemeIdealFlat
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIsoInvModuleZeroSchemeIdeal
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.EffectiveCartierIdeal
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.EffectiveCartierInvertibility

/-! # Geometric tests for the zero locus of a section -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

open AlgebraicGeometry

namespace AlgebraicCurves.RelativeDivisors.Proofs
namespace RelEffCartierDiv_exists_I_eq_zeroSchemeIdeal.ZDHeadG

theorem isInvertible_comap_of_isIso {X Y : Scheme.{u}} {J : Y.IdealSheafData}
    (hJ : J.IsInvertible) (e : X ⟶ Y) [IsIso e] : (J.comap e).IsInvertible :=
  (hJ.isEffectiveCartier.comap_of_flat e).isInvertible

end RelEffCartierDiv_exists_I_eq_zeroSchemeIdeal.ZDHeadG
end AlgebraicCurves.RelativeDivisors.Proofs

namespace AlgebraicGeometry.RelEffCartierDiv

/-- Check a predicate on the underlying space after lifting to geometric points. -/
theorem checkOnGeometricPoints {T : Scheme.{u}} (P : T → Prop)
    (test : ∀ (K : Type u) [Field K] [IsAlgClosed K] (x : Spec (CommRingCat.of K) ⟶ T)
      (b : Spec (CommRingCat.of K)), P (x b)) (t : T) : P t := by
  let L := AlgebraicClosure (T.residueField t)
  let a := CommRingCat.ofHom (algebraMap (T.residueField t) L)
  have lifted := test L (Spec.map a ≫ T.fromSpecResidueField t) (IsLocalRing.closedPoint L)
  erw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at lifted
  exact lifted

/-- No common degree is needed for the zero locus to be finite and flat. -/
theorem finiteFlatZeros {C S T : Scheme.{u}} {f : C ⟶ S} [IsProper f] [Flat f]
    {g : T ⟶ S} [IsLocallyNoetherian T] {M : (pullback f g).Modules}
    (hM : Scheme.Modules.IsInvertible M) (s : 𝟙_ (pullback f g).Modules ⟶ M)
    (test : ∀ (K : Type u) [Field K] [IsAlgClosed K] (x : Spec (CommRingCat.of K) ⟶ T),
      let J := (Scheme.Modules.zeroSchemeIdeal s).comap (mapOnProdOver f x rfl)
      J.IsInvertible ∧ IsFinite (J.subschemeι ≫ pullback.snd f (x ≫ g))) :
    let Z := Scheme.Modules.zeroSchemeIdeal s
    Z.IsInvertible ∧ Flat (Z.subschemeι ≫ pullback.snd f g) ∧
      IsFinite (Z.subschemeι ≫ pullback.snd f g) := by
  let Z := Scheme.Modules.zeroSchemeIdeal s
  let q := Z.subschemeι ≫ pullback.snd f g
  obtain ⟨inv, flat⟩ := hM.isInvertible_zeroSchemeIdeal_and_flat (pullback.snd f g) s (by
    intro K _ _ x
    have square := isPullback_mapOnProdOver f (g' := g) x rfl
    rw [← square.isoPullback_inv_fst, Scheme.IdealSheafData.comap_comp]
    exact ((test K x).1.isEffectiveCartier.comap_of_flat square.isoPullback.inv).isInvertible)
  refine ⟨inv, flat, ?_⟩
  have : LocallyQuasiFinite q := by
    apply LocallyQuasiFinite.of_finite_preimage_singleton
    refine checkOnGeometricPoints (fun t => (q ⁻¹' {t}).Finite) ?_
    intro K _ _ x b
    let J := Z.comap (mapOnProdOver f x rfl)
    let p := J.subschemeι ≫ pullback.snd f (x ≫ g)
    have : IsFinite p := (test K x).2
    refine ((p.finite_preimage_singleton b).image (comapSubschemeMapOver Z x rfl)).subset ?_
    intro z hz
    obtain ⟨w, hw⟩ := Stacks.Hilbert.exists_preimage_of_isPullback
      (isPullback_comap_snd_over Z x rfl) z b hz
    exact ⟨w, Subsingleton.elim (p w) b, hw⟩
  exact IsFinite.of_isProper_of_locallyQuasiFinite q

/-- A common geometric degree determines the Hilbert functor component. -/
theorem zerosOfInvertibleFibres
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsProper f] [Flat f]
    {T : Scheme.{u}} {g : T ⟶ S} [IsLocallyNoetherian T]
    {M : (pullback f g).Modules} (hM : Scheme.Modules.IsInvertible M)
    (s : 𝟙_ (pullback f g).Modules ⟶ M) (r : ℕ)
    (hfib : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ T),
      ∃ Dx : RelEffCartierDiv f r (x ≫ g),
        Dx.I = (Scheme.Modules.zeroSchemeIdeal s).comap (mapOnProdOver f x rfl) ∧
          Dx.I.IsInvertible) :
    ∃ D : RelEffCartierDiv f r g,
      D.I = Scheme.Modules.zeroSchemeIdeal s ∧
        ∃ e : M ≅ D.lineBundle, s ≫ e.hom = D.I.invModuleSection := by
  let Z := Scheme.Modules.zeroSchemeIdeal s
  let q := Z.subschemeι ≫ pullback.snd f g
  obtain ⟨inv, flat, fin⟩ := finiteFlatZeros hM s (by
    intro K _ _ x
    obtain ⟨D, eq, h⟩ := hfib K x
    dsimp only
    rw [← eq]
    exact ⟨h, D.isFinite⟩)
  have rank : Stacks.Morphisms.IsFiniteLocallyFreeOfRank q r := by
    apply (Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq q r).mpr
    refine checkOnGeometricPoints (fun t => q.finrank t = r) ?_
    intro K _ _ x b
    obtain ⟨D, eq, _⟩ := hfib K x
    refine (Scheme.Hom.finrank_of_isPullback _ _ _ _
      (isPullback_comap_snd_over Z x rfl) b).symm.trans ?_
    have h := D.finrank_eq b
    rw [eq] at h
    exact h
  obtain ⟨e, he⟩ := hM.exists_iso_invModule_zeroSchemeIdeal s inv
  exact ⟨ofFiniteLocallyFreeOfRank f g Z r rank, rfl, e, he⟩

theorem exists_I_eq_zeroSchemeIdeal
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsProper f] [SmoothOfRelativeDimension 1 f]
    {T : Scheme.{u}} {g : T ⟶ S} [IsLocallyNoetherian T]
    {M : (pullback f g).Modules} (hM : Scheme.Modules.IsInvertible M)
    (s : 𝟙_ (pullback f g).Modules ⟶ M) (r : ℕ)
    (hfib : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ T),
      ∃ Dx : RelEffCartierDiv f r (x ≫ g),
        Dx.I = (Scheme.Modules.zeroSchemeIdeal s).comap (mapOnProdOver f x rfl)) :
    ∃ D : RelEffCartierDiv f r g,
      D.I = Scheme.Modules.zeroSchemeIdeal s ∧
        ∃ e : M ≅ D.lineBundle, s ≫ e.hom = D.I.invModuleSection := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  apply zerosOfInvertibleFibres hM s r
  intro K _ _ x
  obtain ⟨D, eq⟩ := hfib K x
  exact ⟨D, eq, D.isInvertible_I⟩

end AlgebraicGeometry.RelEffCartierDiv
