/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.Affine.ClosedBaseChangeSections
public import Nyll.AlgebraicCurves.Geometry.Picard.GroupLaw.RelativeGroupLawGrpObj

import StacksFrontier.AlgebraicGeometry.GroupScheme.KernelOfReduction
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Properties

/-! # Prime-to-characteristic powers on infinitesimal points -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj

namespace GoodReductionJacobian.RelativeGroupLaw

/-- Stacks identifies multiplication in the reduction kernel with addition
of differences on the stalk. No smoothness is needed for injectivity. -/
private theorem kernelPower {S : Scheme.{u}} [IsAffine S] (X : Over S) [GrpObj X]
    (s : S) (hs : ∀ z : S, z ⤳ s) {T₀ T : Over S} (i : T₀ ⟶ T)
    (surj : Function.Surjective i.left.base)
    (square : ∀ c d : Γ(T.left, ⊤), i.left.appTop.hom c = 0 →
      i.left.appTop.hom d = 0 → c * d = 0)
    (n : ℕ) (hn : IsUnit (n : Γ(T.left, ⊤)))
    (a : T ⟶ X) (ha : i ≫ a = 1) (pow : a ^ n = 1) : a = 1 := by
  let res : (T ⟶ X) →* (T₀ ⟶ X) :=
    MonoidHom.mk' (fun x => i ≫ x) (fun x y => MonObj.comp_mul i x y)
  let e := AlgebraicGeometry.GrpObj.unitSection X
  have he := AlgebraicGeometry.GrpObj.specializes_unitSection X s hs
  have spec (x : res.ker) : ∀ t : T.left, x.val.left.base t ⤳ e.base s :=
    AlgebraicGeometry.GrpObj.specializes_of_comp_eq_one X s hs i surj (a := x.val) x.property
  let D (x : res.ker) := Scheme.Hom.stalkDiff T.hom e _ he x.val.left (spec x)
  have add (x y : res.ker) : D (x * y) = D x + D y :=
    AlgebraicGeometry.GrpObj.stalkDiff_mul X s hs i surj square x.val y.val x.property y.property
  have zero : D 1 = 0 := by
    have h := add 1 1
    rw [_root_.one_mul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  let x : res.ker := ⟨a, ha⟩
  have scale (m : ℕ) : D (x ^ m) = m • D x := by
    induction m with
    | zero => rw [pow_zero, zero_smul, zero]
    | succ m ih => rw [pow_succ, add, ih, succ_nsmul]
  have xp : x ^ n = 1 := Subtype.ext pow
  have eq : D x = D 1 := by
    funext b
    apply hn.mul_left_cancel
    have h := congrFun (scale n).symm b
    rw [xp, Pi.smul_apply, nsmul_eq_mul] at h
    rw [h, zero, Pi.zero_apply, mul_zero]
  apply Over.OverMorphism.ext
  exact Scheme.Hom.eq_of_stalkDiff_eq T.hom e _ he (spec x) (spec 1) eq

private theorem thickening {B C : CommRingCat.{u}} (φ : B ⟶ C) (hs : Function.Surjective φ)
    (hsq : RingHom.ker φ.hom ^ 2 = ⊥) :
    Function.Surjective (Spec.map φ).base ∧
    ∀ x y : Γ(Spec B, ⊤), (Spec.map φ).appTop.hom x = 0 →
      (Spec.map φ).appTop.hom y = 0 → x * y = 0 := by
  constructor
  · change Function.Surjective (PrimeSpectrum.comap φ.hom)
    rw [← Set.range_eq_univ, _root_.range_comap_of_surjective _ _ hs,
      ← PrimeSpectrum.zeroLocus_pow (RingHom.ker φ.hom) (by decide : (2 : ℕ) ≠ 0),
      hsq, PrimeSpectrum.zeroLocus_bot]
  · intro x y hx hy
    let I := RingHom.ker (Spec.map φ).appTop.hom
    have h : I ^ 2 = ⊥ := by
      unfold I
      rw [Scheme.ker_Spec_map_appTop, ← Ideal.map_pow, hsq, Ideal.map_bot]
    have mem : x * y ∈ I * I := Ideal.mul_mem_mul (show x ∈ I from hx) (show y ∈ I from hy)
    rwa [← pow_two, h, Ideal.mem_bot] at mem

theorem eq_one_of_sqZero_of_nsmul_eq_one_of_isUnit_of_isLocalRing
    {R : Type u} [CommRing R] [IsLocalRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) (n : ℕ) (hn : IsUnit (n : R))
    (R' S' : CommRingCat.{u}) (φ : R' ⟶ S') (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ.hom ^ 2 = ⊥)
    (t : Spec R' ⟶ Spec (CommRingCat.of R)) (k : SchemeHomOver t f)
    (hk : schemeHomOverComp (Spec.map φ) rfl k = G.one (Spec.map φ ≫ t))
    (hnk : G.nsmul t n k = G.one t) :
    k = G.one t := by
  let := G.grpObjOverMk
  let a := schemeHomOverToOverHom k
  let i : Over.mk (Spec.map φ ≫ t) ⟶ Over.mk t := Over.homMk (Spec.map φ) rfl
  obtain ⟨surj, square⟩ := thickening φ hφ hker
  have hu : IsUnit (n : Γ(Spec R', ⊤)) := by
    simpa only [map_natCast] using hn.map ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop).hom
  have red : i ≫ a = 1 := by
    apply overHomToSchemeHomOver_injective
    exact hk.trans (G.overHomToSchemeHomOver_one _).symm
  have power : a ^ n = 1 := by
    let := G.pointGroup (Over.mk t).hom
    apply (overHomEquivSchemeHomOver (Over.mk t) f).injective
    exact (map_pow (G.evalPoint (Over.mk t)) a n).trans
      (hnk.trans (G.overHomToSchemeHomOver_one t).symm)
  have eq := kernelPower (Over.mk f) (IsLocalRing.closedPoint R)
    (fun z => IsLocalRing.specializes_closedPoint z) i surj square n hu a red power
  exact (congrArg overHomToSchemeHomOver eq).trans (G.overHomToSchemeHomOver_one t)

theorem formallyUnramified_schemeNsmul_of_forall_sqZero
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      G.mul t x y = G.mul t y x)
    (n : ℕ)
    (hTF : ∀ (R' S' : CommRingCat.{u}) (φ : R' ⟶ S'), Function.Surjective φ →
      RingHom.ker φ.hom ^ 2 = ⊥ →
      ∀ (t : Spec R' ⟶ Spec (CommRingCat.of R)) (k : SchemeHomOver t f),
        schemeHomOverComp (Spec.map φ) rfl k = G.one (Spec.map φ ≫ t) →
        G.nsmul t n k = G.one t → k = G.one t) :
    FormallyUnramified (G.schemeNsmul n) := by
  apply FormallyUnramified.of_hom_ext
  intro B C φ surj sq a b red product
  have base : b ≫ f = a ≫ f := by
    simpa only [Category.assoc, G.schemeNsmul_over] using congrArg (· ≫ f) product.symm
  let x : SchemeHomOver (a ≫ f) f := ⟨a, rfl⟩
  let y : SchemeHomOver (a ≫ f) f := ⟨b, base⟩
  let : CommGroup (SchemeHomOver (a ≫ f) f) := { G.pointGroup _ with mul_comm := hcomm _ }
  let := G.pointGroup (Spec.map φ ≫ a ≫ f)
  let ρ := G.restrictionHom (a ≫ f) (Spec.map φ ≫ a ≫ f) (Spec.map φ) rfl
  have hρ : ρ x = ρ y := Subtype.ext red
  have same : x ^ n = y ^ n :=
    Subtype.ext ((G.nsmul_point_coe n x).trans (product.trans (G.nsmul_point_coe n y).symm))
  have eq : x * y⁻¹ = 1 := by
    apply hTF B C φ surj sq (a ≫ f)
    · change ρ (x * y⁻¹) = 1
      rw [map_mul, map_inv, hρ, _root_.mul_inv_cancel]
    · change (x * y⁻¹) ^ n = 1
      rw [mul_pow, inv_pow, same, _root_.mul_inv_cancel]
  exact congrArg Subtype.val (mul_inv_eq_one.mp eq)

theorem formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing
    {R : Type u} [CommRing R] [IsLocalRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      G.mul t x y = G.mul t y x)
    (n : ℕ) (hn : IsUnit (n : R)) :
    FormallyUnramified (G.schemeNsmul n) :=
  G.formallyUnramified_schemeNsmul_of_forall_sqZero hcomm n
    (G.eq_one_of_sqZero_of_nsmul_eq_one_of_isUnit_of_isLocalRing n hn)

theorem eq_one_of_sqZero_of_nsmul_eq_one_of_isUnit
    {R : Type u} [Field R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) (n : ℕ) (hn : IsUnit (n : R))
    (R' S' : CommRingCat.{u}) (φ : R' ⟶ S') (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ.hom ^ 2 = ⊥)
    (t : Spec R' ⟶ Spec (CommRingCat.of R)) (k : SchemeHomOver t f)
    (hk : schemeHomOverComp (Spec.map φ) rfl k = G.one (Spec.map φ ≫ t))
    (hnk : G.nsmul t n k = G.one t) :
    k = G.one t :=
  G.eq_one_of_sqZero_of_nsmul_eq_one_of_isUnit_of_isLocalRing n hn R' S' φ hφ hker t k hk hnk

theorem locallyQuasiFinite_schemeNsmul_of_isUnit
    {R : Type u} [Field R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    [LocallyOfFiniteType f] (G : RelativeGroupLaw R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      G.mul t x y = G.mul t y x)
    (n : ℕ) (hn : IsUnit (n : R)) :
    LocallyQuasiFinite (G.schemeNsmul n) := by
  have : LocallyOfFiniteType (G.schemeNsmul n ≫ f) := by
    rw [G.schemeNsmul_over]
    infer_instance
  have : AlgebraicGeometry.Unramified (G.schemeNsmul n) :=
    (unramified_iff_locallyOfFiniteType_and_formallyUnramified _).mpr
      ⟨locallyOfFiniteType_of_comp _ f,
        G.formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing hcomm n hn⟩
  exact locallyQuasiFinite_of_unramified _

end GoodReductionJacobian.RelativeGroupLaw

namespace AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
namespace RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing
namespace GoodReductionJacobian.RelativeGroupLaw

open _root_.GoodReductionJacobian

theorem nsmul_coe_eq_comp_schemeNsmul {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (.of R)} (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    {t : T ⟶ Spec (.of R)} (n : ℕ) (x : SchemeHomOver t f) :
    (G.nsmul t n x).val = x.val ≫ G.schemeNsmul n :=
  G.nsmul_point_coe n x

end GoodReductionJacobian.RelativeGroupLaw
end RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing
end AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
