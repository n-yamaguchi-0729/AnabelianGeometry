/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Data.DFinsupp.Defs
public import Mathlib.Data.Finset.SDiff
public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModule
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModulePresentationFiniteH
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverOf
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechTwist
public import Nyll.SchemeTheory.ProjectiveSpace.Basic

import StacksFrontier.AlgebraicGeometry.ProjectiveCohomology.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Nyll.SchemeTheory.HomologicalAlgebra.LinearCochainEquiv
public import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheafBaseScalars
import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafConstructions

import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheafLocalization
import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafCoherence

/-!
# Cohomology of a projective closed subscheme

Dehomogenize using the Stacks chart homomorphism at each variable.
Its values satisfy a single cross multiplication identity on every
subopen of a coordinate intersection. On an affine chart a zero section
is killed by a power of the product of the coordinates. Taking a uniform
power over the finitely many charts gives the homogeneous kernel.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization Filter
open AlgebraicGeometry.ProjSpace AlgebraicGeometry.Scheme.Modules.GlueOfCocycle
open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one)
open ProjSpaceCech

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicCurves.Cohomology.Cech.Proofs
namespace OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj
namespace AlgebraicGeometry.ProjSpace.ClosedImmCech

variable {A : Type u} [CommRing A] {n : ℕ} {W : Scheme.{u}}

local notation "Vtx" => Fin (n + 1)
local notation "Poly" => MvPolynomial Vtx A
local notation "𝒜" => homogeneousSubmodule Vtx A
local notation "F" => GradedModule.free A n
local notation "P" => Proj 𝒜

variable (ι : W ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A))

/-- Identify ordered pullback indices with ordered coordinate indices. -/
def idxEquiv [IsAffineHom ι] (i : ℕ) :
    (stdCoverPullback ι).Idx i ≃ Idx n i :=
  ⟨fun s => ⟨ULift.down ∘ s.val, fun _ _ h => s.property h⟩,
    fun t => ⟨ULift.up ∘ t.val, fun _ _ h => t.property h⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- Product of the coordinates in a finite set. -/
abbrev product (I : Finset Vtx) : Poly := ∏ i ∈ I, X i
/-- Preimage of a standard projective chart. -/
abbrev chart (j : Vtx) : W.Opens := ι ⁻¹ᵁ standardOpen A n j
/-- Intersection chart defined by a product of coordinates. -/
abbrev domain (I : Finset Vtx) : W.Opens := ι ⁻¹ᵁ Proj.basicOpen 𝒜 (product I)
/-- Coordinate monomial with prescribed exponents. -/
abbrev monomialOf (a : Vtx → ℕ) : Poly := ∏ i, X i ^ a i

theorem prodX_mem (I : Finset Vtx) : product I ∈ 𝒜 I.card := by
  simpa only [Finset.sum_const, smul_eq_mul, mul_one] using!
    (IsHomogeneous.prod I (fun j => (X j : Poly)) (fun _ => 1)
      fun j _ => isHomogeneous_X A j)

theorem altOpen_eq [IsAffineHom ι] (i : ℕ) (s : (stdCoverPullback ι).Idx i) :
    (stdCoverPullback ι).inter s = domain ι (Idx.img n (idxEquiv ι i s)) := by
  unfold domain product
  rw [← Stacks.ProjectiveCohomology.biInf_basicOpen_eq_basicOpen_prod 𝒜
      (ProjSpaceCech.Idx.img n (idxEquiv ι i s))
      (fun j => (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) A)),
    Stacks.ProjectiveCohomology.preimage_biInf]
  change
    (⨅ k, ι ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (X ((idxEquiv ι i s).val k))) =
      ⨅ j ∈ Finset.univ.image (idxEquiv ι i s).val, ι ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (X j)
  rw [Finset.iInf_finset_image]
  simp only [Finset.mem_univ, iInf_true]

theorem altImg_nonempty {i : ℕ} (s : Idx n i) : (Idx.img n s).Nonempty :=
  ⟨s.val 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩

theorem part {I : Finset Vtx} {i : Vtx} (hi : i ∈ I) : domain ι I ≤ chart ι i := by
  exact ι.preimage_mono (Proj.basicOpen_mono 𝒜 _ _
    (Finset.dvd_prod_of_mem (fun k => (MvPolynomial.X k : Poly)) hi))

/-- Simultaneous substitution of the dehomogenized coordinates. -/
def ev (j : Vtx) : Poly →+* Γ(W, chart ι j) :=
  (ι.app (standardOpen A n j)).hom.comp
    ((Proj.awayToSection 𝒜 (X j)).hom.comp (aeval (ratio A n j)).toRingHom)

/-- Restrict a homogeneous ratio to the given chart. -/
def testAt (d : ℕ) (j : Vtx) (m : 𝒜 d) : Γ(W, chart ι j) :=
  ι.app (standardOpen A n j) (homogeneousRatioSection A n d m j)

theorem evaluate (d : ℕ) (j : Vtx) (m : 𝒜 d) :
    ev ι j m.val = testAt ι d j m :=
  congrArg (ι.app (standardOpen A n j)).hom (congrArg (Proj.awayToSection 𝒜 (X j)).hom
    (Stacks.SymmetricAway.toChartFull_eq_mkChart j d m.val m.property))

private theorem variable_image (j i : Vtx) :
    ev ι j (X i) = ι.app (standardOpen A n j) (coordinateRatioSection A n j i) := by
  exact congrArg (ι.app (standardOpen A n j)).hom
    (congrArg (Proj.awayToSection 𝒜 (X j)).hom (MvPolynomial.aeval_X (ratio A n j) i))

/-- Homogeneous forms vanishing on every pullback chart. -/
def vanishes (d : ℕ) : Submodule A (𝒜 d) where
  carrier := {m | ∀ j, testAt ι d j m = 0}
  zero_mem' := fun j => (evaluate ι d j 0).symm.trans (map_zero _)
  add_mem' := by
    intro x y hx hy j
    rw [← evaluate, Submodule.coe_add, map_add, evaluate, evaluate, hx j, hy j, add_zero]
  smul_mem' := by
    intro r x hx j
    rw [← evaluate, SetLike.val_smul, smul_eq_C_mul, map_mul, evaluate, hx j, mul_zero]

/-- The sum of the homogeneous pieces of the chartwise kernel. -/
def J : Submodule A (F).M :=
  ⨆ d, (vanishes ι d).map (𝒜 d).subtype

private theorem criterion {d : ℕ} {p : Poly} (hp : p ∈ 𝒜 d) :
    p ∈ J ι ↔ ∀ j, ev ι j p = 0 := by
  constructor
  · intro h j
    let project (q : Poly) : Poly := (DirectSum.decompose 𝒜 q d).val
    have closed : ev ι j (project p) = 0 := by
      refine Submodule.iSup_induction (motive := fun q => ev ι j (project q) = 0)
        _ h ?_ ?_ ?_
      · rintro e _ ⟨m, hm, rfl⟩
        change ev ι j (DirectSum.decompose 𝒜 m.val d).val = 0
        by_cases he : e = d
        · subst e
          rw [DirectSum.decompose_of_mem_same 𝒜 m.property, evaluate]
          exact hm j
        rw [DirectSum.decompose_of_mem_ne 𝒜 m.property he, map_zero]
      · simp only [project, DirectSum.decompose_zero, DFinsupp.zero_apply, ZeroMemClass.coe_zero,
          map_zero]
      · intro q r hq hr
        change ev ι j (project (q + r)) = 0
        have e : project (q + r) = project q + project r := by
          unfold project
          rw [DirectSum.decompose_add]; rfl
        rw [e, map_add, hq, hr, add_zero]
    exact (congrArg (ev ι j) (DirectSum.decompose_of_mem_same 𝒜 hp).symm).trans closed
  · intro h
    unfold J
    apply le_iSup (fun e => (vanishes ι e).map (𝒜 e).subtype) d
    exact ⟨⟨p, hp⟩,
      fun j => (evaluate ι d j ⟨p, hp⟩).symm.trans (h j), rfl⟩

theorem stable (j : Vtx) : J ι ≤ (J ι).comap ((F).xMul j) := by
  unfold J
  apply iSup_le
  rintro d _ ⟨m, hm, rfl⟩
  change X j * m.val ∈ J ι
  apply (criterion ι (SetLike.mul_mem_graded (X_mem_one A n j) m.property)).mpr
  intro i
  rw [map_mul, evaluate ι d i m, hm i, mul_zero]

/-- Quotient graded module of the closed subscheme. -/
abbrev Dι : GradedModule A n := (F).quot (J ι) (fun j _ h => stable ι j h)

/-- Canonical map to the quotient by vanishing forms. -/
def mkQHom : GradedModule.Hom F (Dι ι) where
  toLinearMap := (J ι).mkQ
  mem_grade _ p h := ⟨p, h, rfl⟩
  xMul_comm _ := LinearMap.ext fun _ => rfl

/-- Constant exponent on the given support and zero elsewhere. -/
def uniform (I : Finset Vtx) (e : ℕ) : Vtx → ℕ := fun j => if j ∈ I then e else 0

private theorem uniform_product (I : Finset Vtx) (e : ℕ) :
    monomialOf (uniform I e) = (product I : Poly) ^ e := by
  unfold monomialOf product
  rw [← Finset.prod_pow]
  refine (Finset.prod_subset (Finset.subset_univ I) ?_).symm.trans ?_
  · intro j _ h
    rw [uniform, ite_eq_right h, pow_zero]
  · exact Finset.prod_congr rfl fun j hj => by rw [uniform, ite_eq_left hj]

theorem prodXpow_eq_monMul (I : Finset Vtx) (e : ℕ) (p : Poly) :
    (product I : Poly) ^ e * p = (F).monMul (fun j => if j ∈ I then e else 0) p :=
  (congrArg (· * p) (uniform_product I e).symm).trans (GradedModule.free_monMul_apply _ _).symm

/-- Exponents completing a monomial to a power of the coordinate product. -/
def pad (I : Finset Vtx) (a : Vtx → ℕ) : Vtx → ℕ := uniform I (∑ j, a j) - a

theorem pad_add_supp (I : Finset Vtx) (a : Vtx → ℕ) (ha : ∀ j ∉ I, a j = 0) (j : Vtx) :
    pad I a j + a j = if j ∈ I then ∑ k, a k else 0 := by
  change (if j ∈ I then ∑ k, a k else 0) - a j + a j = _
  apply Nat.sub_add_cancel
  by_cases h : j ∈ I
  · rw [ite_eq_left h]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  · rw [ha j h]
    exact Nat.zero_le _

private theorem uniform_weight (I : Finset Vtx) (k : ℕ) : ∑ j, uniform I k j = k * I.card := by
  simp only [uniform, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    smul_eq_mul, mul_comm]

private theorem degree {I : Finset Vtx} (x : (F).Frac I) :
    x.num ∈ 𝒜 (∑ j, x.denExp j) := by
  have h : x.num ∈ GradedModule.freeGrade A n (∑ j, (x.denExp j : ℤ)) := x.hnum
  rw [GradedModule.freeGrade_of_nonneg A n (by positivity), ← Nat.cast_sum,
    Int.toNat_natCast] at h
  exact h

private theorem mono_degree (a : Vtx → ℕ) : monomialOf a ∈ 𝒜 (∑ j, a j) :=
  (mem_homogeneousSubmodule _ _).mpr (GradedModule.isHomogeneous_prod_X_pow a)

theorem padded {I : Finset Vtx} (x : (F).Frac I) :
    (F).monMul (pad I x.denExp) x.num ∈ 𝒜 ((∑ j, x.denExp j) • I.card) := by
  have e : pad I x.denExp + x.denExp = uniform I (∑ j, x.denExp j) :=
    funext (pad_add_supp I _ x.hden)
  rw [nsmul_eq_mul, Nat.cast_id, ← uniform_weight, ← e]
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  erw [GradedModule.free_monMul_apply]
  have mul := SetLike.mul_mem_graded (mono_degree (A := A) (pad I x.denExp))
    (show (show Poly from x.num) ∈ 𝒜 (∑ j, x.denExp j) from degree x)
  exact mul

/-- Evaluation on the product open, using a single denominator. -/
def secAux (I : Finset Vtx) (x : (F).Frac I) : Γ(W, domain ι I) :=
  ι.app (Proj.basicOpen 𝒜 (product I)) (Proj.awayToSection 𝒜 (product I)
    (Away.mk 𝒜 (prodX_mem I) (∑ j, x.denExp j) _ (padded x)))

private theorem natural {U V : (P).Opens} (h : V ≤ U) (x : Γ(P, U)) :
    rO (ι.preimage_mono h) (ι.app U x) = ι.app V (rO h x) :=
  (congrArg (fun f : Γ(P, U) ⟶ Γ(W, ι ⁻¹ᵁ V) => f.hom x)
    (ι.naturality (homOfLE h).op)).symm

private theorem fraction_on_proj {I : Finset Vtx} {d k : ℕ} (j : Vtx)
    {g p t : Poly} (hg : g ∈ 𝒜 d) (hp : p ∈ 𝒜 d) (ht : t ∈ 𝒜 (k • I.card))
    (eq : g * t = p * product I ^ k) :
    let U := standardOpen A n j
    let B := Proj.basicOpen 𝒜 (product I)
    let ij : U ⊓ B ≤ U := inf_le_left
    let ib : U ⊓ B ≤ B := inf_le_right
    let y := Proj.awayToSection 𝒜 (product I) (Away.mk 𝒜 (prodX_mem I) k t ht)
    rO ij (homogeneousRatioSection A n d ⟨g, hg⟩ j) * rO ib y =
      rO ij (homogeneousRatioSection A n d ⟨p, hp⟩ j) := by
    intro U B ij ib y
    apply Subtype.ext
    funext x
    have : x.val.asHomogeneousIdeal.toIdeal.IsPrime :=
      (show ProjectiveSpectrum 𝒜 from x.val).isPrime
    have hx : (X j : Poly) ∈ x.val.asHomogeneousIdeal.toIdeal.primeCompl := x.property.1
    have hb : (product I : Poly) ∈ x.val.asHomogeneousIdeal.toIdeal.primeCompl := x.property.2
    apply HomogeneousLocalization.val_injective
    change (HomogeneousLocalization.mapId 𝒜 (Submonoid.powers_le.mpr hx)
        (Away.mk 𝒜 (X_mem_one A n j) d g (by simpa only [nsmul_eq_mul, Nat.cast_id,
          mul_one] using hg)) *
      HomogeneousLocalization.mapId 𝒜 (Submonoid.powers_le.mpr hb)
        (Away.mk 𝒜 (prodX_mem I) k t ht)).val = _
    rw [HomogeneousLocalization.val_mul]
    change Localization.mk g ⟨X j ^ d, pow_mem hx d⟩ *
        Localization.mk t ⟨product I ^ k, pow_mem hb k⟩ =
      Localization.mk p ⟨X j ^ d, pow_mem hx d⟩
    rw [Localization.mk_mul, eq]
    refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
    simp only [Submonoid.coe_mul, mul_assoc, mul_comm]

private theorem pull_product {U B : (P).Opens} {V : W.Opens}
    (hu : V ≤ ι ⁻¹ᵁ U) (hb : V ≤ ι ⁻¹ᵁ B) (a b : Γ(P, U)) (c : Γ(P, B))
    (eq : rO (inf_le_left : U ⊓ B ≤ U) a * rO (inf_le_right : U ⊓ B ≤ B) c =
      rO inf_le_left b) :
    rO hu (ι.app U a) * rO hb (ι.app B c) = rO hu (ι.app U b) := by
  have inc : V ≤ ι ⁻¹ᵁ (U ⊓ B) := by
    rw [Scheme.Hom.preimage_inf]
    exact le_inf hu hb
  have h := congrArg (fun z => rO inc (ι.app (U ⊓ B) z)) eq
  simp only [map_mul, ← natural, rO_rO] at h
  exact h

/-- It suffices to check a denominator identity in the polynomial ring. -/
private theorem fraction_rule {I : Finset Vtx} {d k : ℕ} (j : Vtx)
    {g p t : Poly} (hg : g ∈ 𝒜 d) (hp : p ∈ 𝒜 d) (ht : t ∈ 𝒜 (k • I.card))
    (eq : g * t = p * product I ^ k) {V : W.Opens}
    (hj : V ≤ chart ι j) (hI : V ≤ domain ι I) :
    rO hj (ev ι j g) * rO hI
      (ι.app (Proj.basicOpen 𝒜 (product I))
        (Proj.awayToSection 𝒜 (product I) (Away.mk 𝒜 (prodX_mem I) k t ht))) =
      rO hj (ev ι j p) := by
  have hg' : ev ι j g = testAt ι d j ⟨g, hg⟩ := evaluate ι d j ⟨g, hg⟩
  have hp' : ev ι j p = testAt ι d j ⟨p, hp⟩ := evaluate ι d j ⟨p, hp⟩
  rw [hg', hp']
  exact pull_product ι (U := standardOpen A n j) (B := Proj.basicOpen 𝒜 (product I))
    hj hI _ _ _ (fraction_on_proj (I := I) (k := k) j hg hp ht eq)

private theorem denominator {I : Finset Vtx} (x : (F).Frac I) {j : Vtx} {V : W.Opens}
    (hj : V ≤ chart ι j) (hI : V ≤ domain ι I) :
    rO hj (ev ι j (monomialOf x.denExp)) * rO hI (secAux ι I x) = rO hj (ev ι j x.num) := by
  refine fraction_rule ι j (mono_degree x.denExp)
    (degree x) (padded x) ?_ hj hI
  have factors : monomialOf x.denExp * (monomialOf (pad I x.denExp) : Poly) =
      product I ^ (∑ j, x.denExp j) := by
    rw [← uniform_product]
    unfold monomialOf
    rw [mul_comm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by
      rw [← pow_add, pad_add_supp I _ x.hden]; rfl
  erw [GradedModule.free_monMul_apply]
  change monomialOf x.denExp * ((monomialOf (pad I x.denExp) : Poly) * (show Poly from x.num)) = _
  rw [← mul_assoc, factors, mul_comm]

private theorem variable_open (j i : Vtx) :
    W.basicOpen (ev ι j (X i)) = chart ι j ⊓ chart ι i := by
  rw [variable_image, ← Scheme.preimage_basicOpen, coordinateRatioSection_basicOpen,
    Scheme.Hom.preimage_inf]

private theorem basic_product (I : Finset Vtx) (j : Vtx) :
    W.basicOpen (ev ι j (product I)) = chart ι j ⊓ domain ι I := by
  unfold domain product
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, map_one, W.basicOpen_of_isUnit isUnit_one, Proj.basicOpen_one,
      Scheme.Hom.preimage_top, inf_top_eq]
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, map_mul, Scheme.basicOpen_mul, variable_open, ih,
      Proj.basicOpen_mul, Scheme.Hom.preimage_inf]
    change (_ ⊓ _ : W.Opens) ⊓ (_ ⊓ _) = chart ι j ⊓ (chart ι i ⊓ _)
    exact le_antisymm
      (le_inf (inf_le_left.trans inf_le_left)
        (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)))
      (le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
        (le_inf inf_le_left (inf_le_right.trans inf_le_right)))

theorem regular {I : Finset Vtx} {a : Vtx → ℕ} (ha : ∀ i ∉ I, a i = 0)
    {j : Vtx} {V : W.Opens} (hj : V ≤ chart ι j) (hI : V ≤ domain ι I) :
    IsUnit (rO hj (ev ι j (monomialOf a))) := by
  simp only [monomialOf, map_prod, map_pow]
  apply IsUnit.prod_univ_iff.mpr
  intro i
  by_cases hi : i ∈ I
  · have sub : V ≤ W.basicOpen (ev ι j (X i)) := by
      rw [variable_open]
      exact le_inf hj (hI.trans (part ι hi))
    apply IsUnit.pow
    have u : IsUnit (rO (W.basicOpen_le (ev ι j (X i))) (ev ι j (X i))) :=
      RingedSpace.isUnit_res_basicOpen W.toRingedSpace _
    simpa only [rO_rO] using u.map (rO sub)
  rw [ha i hi, pow_zero]
  exact isUnit_one

theorem on_domain {I : Finset Vtx} (x : (F).Frac I) {j : Vtx} (hj : j ∈ I) :
    rO (part ι hj) (ev ι j (monomialOf x.denExp)) * secAux ι I x =
      rO (part ι hj) (ev ι j x.num) := by
  simpa only [rO_refl] using denominator ι x (part ι hj) le_rfl

theorem sound {I : Finset Vtx} (hI : I.Nonempty) (x y : (F).Frac I)
    (eq : GradedModule.Frac.Rel F I x y) : secAux ι I x = secAux ι I y := by
  obtain ⟨j, hj⟩ := hI
  obtain ⟨a, ha, e⟩ := eq
  have cross := GradedModule.free_monMul_injective a
    (show (F).monMul a ((F).monMul y.denExp x.num) = (F).monMul a ((F).monMul x.denExp y.num) by
      rw [← GradedModule.monMul_add_apply, ← GradedModule.monMul_add_apply]; exact e)
  apply (regular ι x.hden (part ι hj) le_rfl).mul_left_cancel
  apply (regular ι y.hden (part ι hj) le_rfl).mul_left_cancel
  rw [on_domain ι x hj, mul_left_comm _ _ (secAux ι I y), on_domain ι y hj]
  erw [GradedModule.free_monMul_apply, GradedModule.free_monMul_apply] at cross
  exact (map_mul ((rO (part ι hj)).comp (ev ι j)) _ _).symm.trans
    ((congrArg ((rO (part ι hj)).comp (ev ι j)) cross).trans (map_mul _ _ _))

theorem additive {I : Finset Vtx} (hI : I.Nonempty) (x y : (F).Frac I) :
    secAux ι I (GradedModule.Frac.addRep F I x y) = secAux ι I x + secAux ι I y := by
  obtain ⟨j, hj⟩ := hI
  let z := GradedModule.Frac.addRep F I x y
  apply (regular ι z.hden (part ι hj) le_rfl).mul_left_cancel
  rw [on_domain ι z hj]
  have den : monomialOf z.denExp = (monomialOf x.denExp : Poly) * monomialOf y.denExp := by
    simp only [z, monomialOf, Pi.add_apply, pow_add,
      Finset.prod_mul_distrib]
  have num : (show Poly from z.num) = (monomialOf y.denExp : Poly) * (show Poly from x.num) +
      monomialOf x.denExp * (show Poly from y.num) :=
    congrArg₂ (· + ·) (GradedModule.free_monMul_apply _ _) (GradedModule.free_monMul_apply _ _)
  rw [den]
  refine (congrArg (fun p => rO (part ι hj) (ev ι j p)) num).trans ?_
  simp only [map_mul, map_add, mul_add]
  rw [mul_assoc _ _ (secAux ι I x), mul_left_comm _ _ (secAux ι I x), on_domain ι x hj,
    mul_assoc _ _ (secAux ι I y), on_domain ι y hj]
  exact congrArg₂ (· + ·) (map_mul ((rO (part ι hj)).comp (ev ι j)) _ _)
    (map_mul ((rO (part ι hj)).comp (ev ι j)) _ _)

local notation "baseM" => (ι ≫ ProjSpace.π A n)
local notation "unitO" => OModulePresheaf.unit baseM

theorem constants (j : Vtx) (r : A) :
    ev ι j (C r) = ((baseM).constToPresheaf.app (Opposite.op (chart ι j))).hom r := by
  have equation := congrArg (fun f => CommRingCat.Hom.hom f r)
    (projectiveChart_constToPresheaf A n j)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at equation
  change (ι.app (standardOpen A n j)).hom
    ((Proj.awayToSection 𝒜 (X j)).hom (aeval (ratio A n j) (C r))) = _
  rw [aeval_C, ← equation, Scheme.Hom.app_eq_appLE]
  exact OModulePresheaf.appLE_algebraMap (π := ProjSpace.π A n) ι _ r

/-- Evaluate a degree-zero fraction on the product chart. -/
def freeSec (I : Finset Vtx) (hI : I.Nonempty) :
    (F).sec I →ₗ[A] (unitO).obj (domain ι I) where
  toFun := Quotient.lift (secAux ι I) (sound ι hI)
  map_add' := by rintro ⟨x⟩ ⟨y⟩; exact additive ι hI x y
  map_smul' := by
    rintro r ⟨x⟩
    obtain ⟨j, hj⟩ := hI
    let y : (F).Frac I := ⟨x.denExp, x.hden, r • x.num, Submodule.smul_mem _ r x.hnum⟩
    let := Scheme.TwoAffineOpenCover.algebraOfHom baseM (chart ι j)
    let := Scheme.TwoAffineOpenCover.algebraOfHom baseM (domain ι I)
    have coeff : rO (part ι hj) (ev ι j (C r)) = algebraMap A Γ(W, domain ι I) r := by
      rw [constants]
      exact (Scheme.TwoAffineOpenCover.restrictAlgHom baseM (part ι hj)).commutes r
    change secAux ι I y = algebraMap A Γ(W, domain ι I) r * secAux ι I x
    apply (regular ι x.hden (part ι hj) le_rfl).mul_left_cancel
    have num : (show Poly from y.num) = C r * (show Poly from x.num) := smul_eq_C_mul _ _
    rw [on_domain ι y hj]
    refine (congrArg (fun p => rO (part ι hj) (ev ι j p)) num).trans ?_
    rw [map_mul, map_mul, coeff, mul_left_comm _ _ (secAux ι I x),
      on_domain ι x hj]

theorem secAux_face {I I' : Finset Vtx} (hII' : I ⊆ I') (hI : I.Nonempty) (y : (F).Frac I) :
    secAux ι I' ⟨y.denExp, fun j hj => y.hden j (fun h => hj (hII' h)), y.num, y.hnum⟩ =
      (unitO).res (ι.preimage_mono (coordinateIntersection_mono A n hII'))
        (secAux ι I y) := by
  obtain ⟨j, hj⟩ := hI
  have sub : domain ι I' ≤ domain ι I := ι.preimage_mono (coordinateIntersection_mono A n hII')
  let z : (F).Frac I' := ⟨y.denExp, fun k hk => y.hden k (fun h => hk (hII' h)), y.num, y.hnum⟩
  apply (regular ι y.hden (part ι (hII' hj)) sub).mul_left_cancel
  exact (on_domain ι z (hII' hj)).trans (denominator ι y (part ι (hII' hj)) sub).symm

variable [IsClosedImmersion ι]

theorem freeSec_surjective (I : Finset Vtx) (hI : I.Nonempty) :
    Function.Surjective (freeSec ι I hI) := by
  let U := Proj.basicOpen 𝒜 (product I)
  let e := Proj.basicOpenIsoAway 𝒜 _ (prodX_mem (A := A) I) (Finset.card_pos.mpr hI)
  intro s
  obtain ⟨z, rfl⟩ := ι.app_surjective U
    (Proj.isAffineOpen_basicOpen 𝒜 _ (prodX_mem I) (Finset.card_pos.mpr hI)) s
  obtain ⟨k, p, hp, he⟩ := Away.mk_surjective 𝒜 (prodX_mem I) (e.inv z)
  have original : Proj.awayToSection 𝒜 (product I)
      (Away.mk 𝒜 (prodX_mem I) k p hp) = z :=
    (congrArg e.hom.hom he).trans (congrArg (fun f => CommRingCat.Hom.hom f z) e.inv_hom_id)
  have ok : p ∈ (F).grade (∑ j, (uniform I k j : ℤ)) := by
    change p ∈ GradedModule.freeGrade A n _
    rw [← Nat.cast_sum, uniform_weight, GradedModule.freeGrade_of_nonneg A n
      (Int.natCast_nonneg _), Int.toNat_natCast]
    simpa only [nsmul_eq_mul, Nat.cast_id] using hp
  let x : (F).Frac I := ⟨uniform I k, fun _ h => ite_eq_right h, p, ok⟩
  refine ⟨GradedModule.sec.mk F I x, ?_⟩
  change secAux ι I x = ι.app U z
  obtain ⟨j, hj⟩ := hI
  apply (regular ι x.hden (part ι hj) le_rfl).mul_left_cancel
  rw [on_domain ι x hj, ← original]
  have rule := fraction_rule ι j (mono_degree x.denExp) (degree x)
    hp (by change monomialOf (uniform I k) * p = p * product I ^ k; rw [uniform_product, mul_comm])
    (part ι hj) le_rfl
  rw [rO_refl] at rule
  exact rule.symm

/-- A single product power can be chosen before testing all charts. -/
private theorem clearDenominators {I : Finset Vtx} (x : (F).Frac I) (zero : secAux ι I x = 0) :
    ∃ k : ℕ, (product I : Poly) ^ k * (show Poly from x.num) ∈ J ι := by
  have localBound (j : Vtx) : ∀ᶠ k : ℕ in atTop,
      ev ι j (product I) ^ k * ev ι j x.num = 0 := by
    have aff : IsAffineOpen (chart ι j) :=
      (Proj.isAffineOpen_basicOpen 𝒜 (X j) (X_mem_one A n j) one_pos).preimage ι
    have inside := (basic_product ι I j).le.trans inf_le_right
    have vanish := denominator ι x (W.basicOpen_le (ev ι j (product I))) inside
    rw [zero, map_zero, mul_zero] at vanish
    exact OModulePresheaf.eventually_killed (OModulePresheaf.isQuasicoherent_unit baseM)
      ⟨_, aff⟩ (ev ι j (product I)) (ev ι j x.num) vanish.symm
  obtain ⟨k, test⟩ := (eventually_all.mpr localBound).exists
  refine ⟨k, (criterion ι (SetLike.mul_mem_graded (SetLike.pow_mem_graded k (prodX_mem I))
    (degree x))).mpr fun j => ?_⟩
  erw [map_mul, map_pow, test]

theorem freeSec_ker_le (I : Finset Vtx) (hI : I.Nonempty) :
    LinearMap.ker (freeSec ι I hI) ≤ LinearMap.ker ((mkQHom ι).secMap I) := by
  rintro ⟨x⟩ hx
  obtain ⟨k, hk⟩ := clearDenominators ι x hx
  rw [prodXpow_eq_monMul] at hk
  refine (GradedModule.sec_mk_eq (Dι ι) I).mpr
    ⟨uniform I k, fun _ h => ite_eq_right h, ?_⟩
  have killed : (mkQHom ι).toLinearMap ((F).monMul (uniform I k) x.num) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hk
  rw [GradedModule.Hom.map_monMul] at killed
  simp only [add_zero, map_zero]
  exact killed

omit [IsClosedImmersion ι] in
private theorem opposite (I : Finset Vtx) (hI : I.Nonempty) :
    LinearMap.ker ((mkQHom ι).secMap I) ≤ LinearMap.ker (freeSec ι I hI) := by
  rintro ⟨x⟩ hx
  obtain ⟨a, ha, eq⟩ := (GradedModule.sec_mk_eq (Dι ι) I).mp hx
  simp only [map_zero, add_zero] at eq
  have killed : (F).monMul a x.num ∈ J ι :=
    (Submodule.Quotient.mk_eq_zero _).mp (((mkQHom ι).map_monMul a x.num).trans eq)
  erw [GradedModule.free_monMul_apply] at killed
  obtain ⟨j, hj⟩ := hI
  have zero := (criterion ι (SetLike.mul_mem_graded (mono_degree a) (degree x))).mp killed j
  change secAux ι I x = 0
  apply (regular ι x.hden (part ι hj) le_rfl).mul_left_cancel
  rw [on_domain ι x hj, mul_zero]
  apply (regular ι ha (part ι hj) le_rfl).mul_left_cancel
  erw [← map_mul, ← map_mul, zero, map_zero, mul_zero]

omit [IsClosedImmersion ι] in
private theorem onto (I : Finset Vtx) : Function.Surjective ((mkQHom ι).secMap I) := by
  rintro ⟨⟨a, ha, p, hp⟩⟩
  obtain ⟨q, hq, rfl⟩ := hp
  exact ⟨GradedModule.sec.mk F I ⟨a, ha, q, hq⟩, rfl⟩

private theorem compare_surjections {L M N : Type u}
    [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
    [Module A L] [Module A M] [Module A N]
    (f : L →ₗ[A] M) (g : L →ₗ[A] N)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : LinearMap.ker f = LinearMap.ker g) :
    ∃ e : M ≃ₗ[A] N, ∀ x, e (f x) = g x := by
  let a := LinearMap.quotKerEquivOfSurjective f hf
  let b := LinearMap.quotKerEquivOfSurjective g hg
  let c := Submodule.quotEquivOfEq _ _ h
  refine ⟨(a.symm.trans c).trans b, fun x => ?_⟩
  change b (c (a.symm (f x))) = _
  unfold a b c
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

private theorem identify (I : Finset Vtx) (h : I.Nonempty) :
    ∃ e : (Dι ι).sec I ≃ₗ[A] (unitO).obj (domain ι I), ∀ x,
      e ((mkQHom ι).secMap I x) = freeSec ι I h x :=
  compare_surjections _ _ (onto ι I) (freeSec_surjective ι I h)
    (le_antisymm (opposite ι I h) (freeSec_ker_le ι I h))

private theorem compare_face {I J : Finset Vtx} (h : I ⊆ J) (hi : I.Nonempty)
    (z : (Dι ι).sec I) :
    (identify ι J (hi.mono h)).choose ((Dι ι).secIncl h z) =
      (unitO).res (ι.preimage_mono (coordinateIntersection_mono A n h))
        ((identify ι I hi).choose z) := by
  obtain ⟨x, rfl⟩ := onto ι I z
  have move := LinearMap.congr_fun ((mkQHom ι).secMap_incl h) x
  simp only [LinearMap.comp_apply] at move
  rw [move, (identify ι J (hi.mono h)).choose_spec, (identify ι I hi).choose_spec]
  clear move
  obtain ⟨y⟩ := x
  exact secAux_face ι h hi y

omit [IsClosedImmersion ι] in
/-- The image of the constant polynomial generates the quotient in degree zero. -/
private theorem cyclic : GradedModule.IsFG (Dι ι) := by
  let gener : GradedModule.Hom (GradedModule.pi (fun _ : Fin 1 => GradedModule.FD A n 0))
      (Dι ι) :=
    { toLinearMap := (J ι).mkQ.comp (LinearMap.proj 0)
      xMul_comm := fun _ => LinearMap.ext fun _ => rfl
      mem_grade := fun d x h => ⟨x 0, (add_zero d) ▸ h 0 (Set.mem_univ _), rfl⟩ }
  refine ⟨{ J := Fin 1, d₀ := fun _ => 0, hom := gener, surj := ?_ }⟩
  rintro d _ ⟨y, hy, rfl⟩
  refine ⟨fun _ => y, fun _ _ => ?_, rfl⟩
  change y ∈ (F).grade (d + 0)
  rwa [add_zero]

local notation "K" => stdCoverPullback ι

private def chains (q : ℕ) :
    (Dι ι).cochain q ≃ₗ[A] (unitO).cochain K q :=
  let changeIndex := LinearEquiv.piCongrLeft' A
    (fun t : Idx n q => (Dι ι).sec (Idx.img n t)) (idxEquiv ι q).symm
  changeIndex.trans (LinearEquiv.piCongrRight fun s =>
    (identify ι (Idx.img n (idxEquiv ι q s)) (altImg_nonempty _)).choose.trans
      (Scheme.OrderedAffineCoverOf.resEquivOfEq baseM (altOpen_eq ι q s)))

private theorem component (q : ℕ) (c : (Dι ι).cochain q) (s : (K).Idx q) :
    chains ι q c s = (unitO).res (altOpen_eq ι q s).le
      ((identify ι (Idx.img n (idxEquiv ι q s)) (altImg_nonempty _)).choose
        (c (idxEquiv ι q s))) := rfl

private theorem compatible (q : ℕ) (c : (Dι ι).cochain q) :
    chains ι (q + 1) ((Dι ι).d q c) = (unitO).d K q (chains ι q c) := by
  funext s
  simp only [component, GradedModule.d_apply, OModulePresheaf.d_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (-1 : A) ^ j.val = (((-1 : ℤ) ^ j.val : ℤ) : A) by
    rw [Int.cast_pow, Int.cast_neg, Int.cast_one], Int.cast_smul_eq_zsmul]
  refine congrArg (fun z => ((-1 : ℤ) ^ j.val) • z) ?_
  let t := idxEquiv ι (q + 1) s
  have face := compare_face ι (Idx.img_face_subset n t j) (altImg_nonempty _)
    (c (Idx.face n t j))
  refine (congrArg ((unitO).res (altOpen_eq ι (q + 1) s).le) face).trans ?_
  erw [OModulePresheaf.res_res, OModulePresheaf.res_res]; rfl

theorem _root_.AlgebraicGeometry.OModulePresheaf.cechFinite_unit_of_isClosedImmersion_proj
    [IsNoetherianRing A] : (unitO).CechFinite K := by
  have fin := GradedModule.finite_cohomology_of_isFG (Dι ι) (cyclic ι)
  have : Module.Finite A (LinearMap.ker ((Dι ι).d 0)) := fin 0
  refine ⟨Module.Finite.equiv (LinearEquiv.cochainKernelEquiv (Dι ι).d
    ((unitO).d K) (chains ι) (compatible ι) 0), fun q => ?_⟩
  have := fin (q + 1)
  exact Module.Finite.equiv (R := A) (M := (Dι ι).H (q + 1))
    (LinearEquiv.cochainQuotientEquiv (Dι ι).d ((unitO).d K) (chains ι) (compatible ι) q)

end AlgebraicGeometry.ProjSpace.ClosedImmCech
end OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj
end AlgebraicCurves.Cohomology.Cech.Proofs
end

attribute [-instance] ProjSpaceCech.GradedModule.H.module
  ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd
  ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.acg
  ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR
  ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup
  ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ
  ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module
  ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup
  ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq
  ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec
  ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq
  ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec
  ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec
  ProjSpaceCech.GradedModule.Hom.mk.injEq
