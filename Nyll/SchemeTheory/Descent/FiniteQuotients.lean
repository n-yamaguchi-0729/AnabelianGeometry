/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Tactic.Abel
public import StacksFrontier.AlgebraicGeometry.Divisors.Norm.NonvanishingLocus
public import StacksFrontier.AlgebraicGeometry.GroupScheme.Relations.PreRelations
import StacksFrontier.AlgebraicGeometry.Properties.FiniteSetInBasicOpen
public import Nyll.SchemeTheory.Descent.AffineFiniteLocallyFreeQuotient
public import Nyll.SchemeTheory.Descent.FiniteFlatAffine
public import Nyll.SchemeTheory.Descent.FiniteLocallyFreeQuotientBaseChange
public import Nyll.SchemeTheory.Descent.QuotientOverlapCocycle

public import Nyll.SchemeTheory.Descent.TwoOpenGluing
public import StacksFrontier.AlgebraicGeometry.Descent.GlueDataOverBase
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FpqcDescent

/-!
# Finite quotients and invariant affine neighborhoods

Descend the transition maps by effective epimorphisms. Test their compatibility
on the original source by lifting maps to the local quotient charts. The Stacks
gluing construction over the terminal scheme assembles the quotient.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace SchemeTheory.Descent.InvariantAffineDescent.AlgebraicGeometry.Scheme.InvariantAffineImage

variable {X R Y : Scheme.{u}} (s t : R ⟶ X) (p : X ⟶ Y)

theorem mem_of_apply_eq (hR : IsPullback s t p p) (W : X.Opens) (hinv : s ⁻¹ᵁ W = t ⁻¹ᵁ W)
    {x w : X} (hw : w ∈ W) (h : p x = p w) : x ∈ W := by
  obtain ⟨r, rfl, rfl⟩ := Scheme.exists_preimage_of_isPullback hR x w h
  change r ∈ s ⁻¹ᵁ W
  rw [hinv]
  exact hw

end SchemeTheory.Descent.InvariantAffineDescent.AlgebraicGeometry.Scheme.InvariantAffineImage

namespace SchemeTheory.Descent.QuotientGluing.AlgebraicGeometry.Scheme.QuotGlue

noncomputable section

section Restriction

variable {X Y R : Scheme.{u}} {s t : R ⟶ X} {p : X ⟶ Y}

open SchemeTheory.Descent.InvariantAffineDescent.AlgebraicGeometry.Scheme in
lemma preimage_image_eq (hR : IsPullback s t p p) (O : X.Opens) (hO : s ⁻¹ᵁ O = t ⁻¹ᵁ O) :
    p ⁻¹' (p '' (O : Set X)) = O := by
  ext x
  constructor
  · rintro ⟨w, hw, e⟩
    exact InvariantAffineImage.mem_of_apply_eq
      s t p hR O hO hw e.symm
  · exact fun h => ⟨x, h, rfl⟩

/-- Saturate an open by the images of all its points. -/
def imageOpens [Flat p] [LocallyOfFinitePresentation p] (O : X.Opens) : Y.Opens :=
  ⟨p '' (O : Set X), p.isOpenMap _ O.isOpen⟩

theorem preimage_imageOpens (hR : IsPullback s t p p) [Flat p] [LocallyOfFinitePresentation p]
    (O : X.Opens) (hO : s ⁻¹ᵁ O = t ⁻¹ᵁ O) : p ⁻¹ᵁ imageOpens (p := p) O = O :=
  TopologicalSpace.Opens.ext (preimage_image_eq hR O hO)

/-- Restricting a quotient to an open preserves its kernel pair and its colimit. -/
def tRes (w : s ≫ p = t ≫ p) (U : Y.Opens) :
    (s ⁻¹ᵁ (p ⁻¹ᵁ U)).toScheme ⟶ (p ⁻¹ᵁ U).toScheme :=
  t.resLE (p ⁻¹ᵁ U) (s ⁻¹ᵁ (p ⁻¹ᵁ U)) (le_of_eq (congrArg (fun q : R ⟶ Y => q ⁻¹ᵁ U) w))

@[reassoc]
theorem tRes_ι (w : s ≫ p = t ≫ p) (U : Y.Opens) :
    tRes w U ≫ (p ⁻¹ᵁ U).ι = (s ⁻¹ᵁ (p ⁻¹ᵁ U)).ι ≫ t :=
  Scheme.Hom.resLE_comp_ι _ _

lemma sRes_w (hw : s ≫ p = t ≫ p) (U : Y.Opens) :
    (s ∣_ (p ⁻¹ᵁ U)) ≫ (p ∣_ U) = tRes hw U ≫ (p ∣_ U) := by
  apply (cancel_mono U.ι).mp
  simp only [Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc, tRes_ι_assoc, hw]

open _root_.SchemeTheory.Descent.QuotientGluing.AlgebraicGeometry.Scheme in
theorem restrict_pkg (hw : s ≫ p = t ≫ p) [QuasiCompact p] [Flat p] [LocallyOfFinitePresentation p]
    [Surjective p] (hR : IsPullback s t p p) (U : Y.Opens) :
    QuasiCompact (p ∣_ U) ∧ Flat (p ∣_ U) ∧ LocallyOfFinitePresentation (p ∣_ U) ∧
      Surjective (p ∣_ U) ∧ IsPullback (s ∣_ (p ⁻¹ᵁ U)) (tRes hw U) (p ∣_ U) (p ∣_ U) ∧
      Nonempty (IsColimit (Cofork.ofπ (p ∣_ U) (sRes_w hw U))) :=
  quotient_baseChange_of_fppf_of_isPullback
    hR (isPullback_morphismRestrict p U).flip (isPullback_morphismRestrict s _).flip
    (tRes_ι hw U).symm (sRes_w hw U)

end Restriction

section Comparison

variable {R₁ X₁ Y₁ R₂ X₂ Y₂ : Scheme.{u}} {s₁ t₁ : R₁ ⟶ X₁} {s₂ t₂ : R₂ ⟶ X₂}
  {p₁ : X₁ ⟶ Y₁} {p₂ : X₂ ⟶ Y₂} {w₁ : s₁ ≫ p₁ = t₁ ≫ p₁} {w₂ : s₂ ≫ p₂ = t₂ ≫ p₂}

/-- Transport a coequalizer through an isomorphism of parallel pairs. -/
noncomputable def quotIso (h₁ : IsColimit (Cofork.ofπ p₁ w₁)) (h₂ : IsColimit (Cofork.ofπ p₂ w₂))
    (eR : R₁ ≅ R₂) (eX : X₁ ≅ X₂) (hs : s₁ ≫ eX.hom = eR.hom ≫ s₂) (ht : t₁ ≫ eX.hom = eR.hom ≫ t₂)
      :
    Y₁ ≅ Y₂ :=
  h₁.coconePointsIsoOfNatIso h₂ (parallelPair.ext eR eX hs ht)

@[reassoc]
lemma π_quotIso_hom (h₁ : IsColimit (Cofork.ofπ p₁ w₁)) (h₂ : IsColimit (Cofork.ofπ p₂ w₂))
    (eR : R₁ ≅ R₂) (eX : X₁ ≅ X₂) (hs : s₁ ≫ eX.hom = eR.hom ≫ s₂) (ht : t₁ ≫ eX.hom = eR.hom ≫ t₂)
      :
    p₁ ≫ (quotIso h₁ h₂ eR eX hs ht).hom = eX.hom ≫ p₂ := by
  exact h₁.comp_coconePointsIsoOfNatIso_hom h₂ (parallelPair.ext eR eX hs ht)
    WalkingParallelPair.one

end Comparison

variable {X R : Scheme.{u}} (s t : R ⟶ X) (W : X → X.Opens) (hxW : ∀ x, x ∈ W x)
  (hinv : ∀ x, s ⁻¹ᵁ W x = t ⁻¹ᵁ W x)

/-- Target of the relation on a chart. -/
noncomputable abbrev tW (x : X) : (s ⁻¹ᵁ W x : Scheme.{u}) ⟶ (W x : Scheme.{u}) :=
  (R.isoOfEq (hinv x)).hom ≫ (t ∣_ W x)

@[reassoc]
lemma tW_ι (x : X) : tW s t W hinv x ≫ (W x).ι = (s ⁻¹ᵁ W x).ι ≫ t := by
  exact (Category.assoc _ _ _).trans
    ((congrArg ((R.isoOfEq (hinv x)).hom ≫ ·) (morphismRestrict_ι t (W x))).trans
      (Scheme.isoOfEq_hom_ι_assoc _ _ _))

variable (loc : ∀ x, ∃ (Y : Scheme.{u}) (p : (W x).toScheme ⟶ Y),
      (s ∣_ W x) ≫ p = ((R.isoOfEq (hinv x)).hom ≫ (t ∣_ W x)) ≫ p ∧
      QuasiCompact p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
      IsPullback (s ∣_ W x) ((R.isoOfEq (hinv x)).hom ≫ (t ∣_ W x)) p p)

/-- Local targets and quotient arrows selected from the existence hypothesis. -/
def Yloc (x : X) := Classical.choose (loc x)

/-- The chosen quotient map on a neighborhood. -/
def ploc (x : X) : (W x).toScheme ⟶ Yloc s t W hinv loc x :=
  Classical.choose (Exists.choose_spec (loc x))

lemma ploc_spec (x : X) :
    (s ∣_ W x) ≫ ploc s t W hinv loc x = tW s t W hinv x ≫ ploc s t W hinv loc x ∧
      QuasiCompact (ploc s t W hinv loc x) ∧ Flat (ploc s t W hinv loc x) ∧
      LocallyOfFinitePresentation (ploc s t W hinv loc x) ∧ Surjective (ploc s t W hinv loc x) ∧
      IsPullback (s ∣_ W x) (tW s t W hinv x) (ploc s t W hinv loc x) (ploc s t W hinv loc x) :=
  Exists.choose_spec (Exists.choose_spec (loc x))

variable {s t W hinv}

local notation "Y" => Yloc s t W hinv loc
local notation "q" => ploc s t W hinv loc

scoped instance (x : X) : QuasiCompact (q x) := (ploc_spec s t W hinv loc x).2.1
scoped instance (x : X) : Flat (q x) := (ploc_spec s t W hinv loc x).2.2.1
scoped instance (x : X) : LocallyOfFinitePresentation (q x) :=
  (ploc_spec s t W hinv loc x).2.2.2.1
scoped instance (x : X) : Surjective (q x) := (ploc_spec s t W hinv loc x).2.2.2.2.1

theorem localPair (x : X) :
    IsPullback (s ∣_ W x) (tW s t W hinv x) (q x) (q x) :=
  (ploc_spec s t W hinv loc x).2.2.2.2.2

/-- The open on which a second chart is available. -/
def domain (x y : X) : (Y x).Opens :=
  imageOpens (p := q x) ((W x).ι ⁻¹ᵁ W y)

local notation "V" => domain loc

theorem preimage_domain (x y : X) : q x ⁻¹ᵁ V x y = (W x).ι ⁻¹ᵁ W y := by
  apply preimage_imageOpens (localPair loc x)
  have e := congrArg (fun O : R.Opens => (s ⁻¹ᵁ W x).ι ⁻¹ᵁ O) (hinv y)
  change ((s ∣_ W x) ≫ (W x).ι) ⁻¹ᵁ W y = (tW s t W hinv x ≫ (W x).ι) ⁻¹ᵁ W y
  rw [morphismRestrict_ι, tW_ι]
  exact e

theorem domain_self (x : X) : V x x = ⊤ := by
  ext y
  obtain ⟨z, rfl⟩ := (q x).surjective y
  exact iff_of_true ⟨z, z.property, rfl⟩ (Set.mem_univ _)

/-- Changing charts preserves equality in the local quotient. -/
theorem transfer {T : Scheme.{u}} (x y : X)
    (a b : T ⟶ (W x).toScheme) (c d : T ⟶ (W y).toScheme)
    (ha : a ≫ (W x).ι = c ≫ (W y).ι) (hb : b ≫ (W x).ι = d ≫ (W y).ι)
    (e : a ≫ q x = b ≫ q x) : c ≫ q y = d ≫ q y := by
  let r := (localPair loc x).lift a b e
  let u := r ≫ (s ⁻¹ᵁ W x).ι
  have l : c ≫ (W y).ι = u ≫ s := by
    unfold u r
    rw [← ha, Category.assoc, ← morphismRestrict_ι s (W x), ← Category.assoc,
      (localPair loc x).lift_fst]
  have k : d ≫ (W y).ι = u ≫ t := by
    unfold u r
    rw [← hb, Category.assoc, ← tW_ι s t W hinv, ← Category.assoc,
      (localPair loc x).lift_snd]
  have P := isPullback_morphismRestrict s (W y)
  let v := P.lift c u l
  have hv : v ≫ tW s t W hinv y = d := by
    apply (cancel_mono (W y).ι).mp
    unfold v
    rw [Category.assoc, tW_ι, ← Category.assoc, P.lift_snd, k]
  rw [← hv, Category.assoc, ← (localPair loc y).w, ← Category.assoc]
  exact congrArg (· ≫ q y) (P.lift_fst c u l).symm

/-- The preimage of the overlap under the local quotient. -/
abbrev overlap (x y : X) := q x ⁻¹ᵁ V x y
/-- Restrict the local quotient to an overlap. -/
abbrev coverMap (x y : X) := q x ∣_ V x y

scoped instance (x y : X) : EffectiveEpi (coverMap loc x y) := by
  have pkg := restrict_pkg (localPair loc x).w (localPair loc x) (V x y)
  have : QuasiCompact (coverMap loc x y) := pkg.1
  have : Flat (coverMap loc x y) := pkg.2.1
  have : Surjective (coverMap loc x y) := pkg.2.2.2.1
  infer_instance

/-- View the source of the restricted quotient in the other chart. -/
def other (x y : X) : (overlap loc x y).toScheme ⟶ (W y).toScheme :=
  IsOpenImmersion.lift (W y).ι ((overlap loc x y).ι ≫ (W x).ι) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    have hz : z.val ∈ q x ⁻¹ᵁ V x y := z.property
    rw [preimage_domain] at hz
    exact hz)

@[reassoc]
theorem other_ι (x y : X) : other loc x y ≫ (W y).ι = (overlap loc x y).ι ≫ (W x).ι :=
  IsOpenImmersion.lift_fac _ _ _

theorem compatibleChart (x y : X) :
    ∀ {Z : Scheme.{u}} (a b : Z ⟶ (overlap loc x y).toScheme),
      a ≫ coverMap loc x y = b ≫ coverMap loc x y →
      a ≫ other loc x y ≫ q y = b ≫ other loc x y ≫ q y := by
    intro T a b eq
    rw [← Category.assoc, ← Category.assoc]
    apply transfer loc x y (a ≫ (overlap loc x y).ι) (b ≫ (overlap loc x y).ι)
    · rw [Category.assoc, Category.assoc, other_ι]
    · rw [Category.assoc, Category.assoc, other_ι]
    · have h := congrArg (· ≫ (V x y).ι) eq
      simpa only [coverMap, overlap, Category.assoc, morphismRestrict_ι] using h

/-- Descend directly to the second quotient using the kernel-pair test. -/
def changeChart (x y : X) : (V x y).toScheme ⟶ Y y :=
  EffectiveEpi.desc (coverMap loc x y) (other loc x y ≫ q y) (compatibleChart loc x y)

@[reassoc]
theorem cover_change (x y : X) :
    coverMap loc x y ≫ changeChart loc x y = other loc x y ≫ q y :=
  EffectiveEpi.fac _ _ (compatibleChart loc x y)

/-- Transport a representative of a quotient-valued point. -/
theorem move {T : Scheme.{u}} (x y : X) (a : T ⟶ (W x).toScheme)
    (b : T ⟶ (V x y).toScheme) (e : b ≫ (V x y).ι = a ≫ q x) :
    ∃ c : T ⟶ (W y).toScheme, c ≫ (W y).ι = a ≫ (W x).ι ∧
      c ≫ q y = b ≫ changeChart loc x y := by
  have P := isPullback_morphismRestrict (q x) (V x y)
  let u := P.lift b a e
  have l : u ≫ coverMap loc x y = b := P.lift_fst _ _ _
  have r : u ≫ (overlap loc x y).ι = a := P.lift_snd _ _ _
  refine ⟨u ≫ other loc x y, ?_, ?_⟩
  · rw [Category.assoc, other_ι, ← Category.assoc, r]
  · rw [Category.assoc, ← cover_change, ← Category.assoc, l]

/-- Use the second chart coordinate on the given overlap. -/
def transition (x y : X) : (V x y).toScheme ⟶ (V y x).toScheme :=
  IsOpenImmersion.lift (V y x).ι (changeChart loc x y) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    have : Surjective (coverMap loc x y) :=
      (restrict_pkg (localPair loc x).w (localPair loc x) (V x y)).2.2.2.1
    obtain ⟨w, rfl⟩ := (coverMap loc x y).surjective z
    change (coverMap loc x y ≫ changeChart loc x y) w ∈ V y x
    rw [cover_change]
    refine ⟨other loc x y w, ?_, rfl⟩
    change (other loc x y ≫ (W y).ι) w ∈ W x
    rw [other_ι]
    exact ((overlap loc x y).ι w).property)

@[reassoc]
theorem transition_ι (x y : X) :
    transition loc x y ≫ (V y x).ι = changeChart loc x y :=
  IsOpenImmersion.lift_fac _ _ _

theorem transition_self (x : X) : transition loc x x = 𝟙 _ := by
  have eq : other loc x x = (overlap loc x x).ι := (cancel_mono (W x).ι).mp (other_ι loc x x)
  apply (cancel_mono (V x x).ι).mp
  apply (cancel_epi (coverMap loc x x)).mp
  rw [transition_ι, Category.id_comp, cover_change, eq]
  exact (morphismRestrict_ι _ _).symm

/-- The intersection of two chart domains. -/
abbrev intersection (x y z : X) := V x y ⊓ V x z
/-- Project an intersection to its first chart. -/
abbrev firstProjection (x y z : X) : (intersection loc x y z).toScheme ⟶ (V x y).toScheme :=
  (Y x).homOfLE inf_le_left

@[reassoc]
theorem firstProjection_ι (x y z : X) :
    firstProjection loc x y z ≫ (V x y).ι = (intersection loc x y z).ι :=
  (Y x).homOfLE_ι _

/-- A triple overlap transports to the triple overlap in the next chart. -/
def rotate (x y z : X) :
    (intersection loc x y z).toScheme ⟶ (intersection loc y z x).toScheme :=
  IsOpenImmersion.lift (intersection loc y z x).ι (firstProjection loc x y z ≫ changeChart loc x y)
    (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨u, rfl⟩
    obtain ⟨a, ha⟩ := (q x).surjective ((intersection loc x y z).ι u)
    have hv : a ∈ q x ⁻¹ᵁ V x y := by
      change q x a ∈ V x y
      rw [ha]
      exact u.property.1
    have hz : a ∈ (W x).ι ⁻¹ᵁ W z := by
      rw [← preimage_domain loc]
      change q x a ∈ V x z
      rw [ha]
      exact u.property.2
    let w : (overlap loc x y).toScheme := ⟨a, hv⟩
    have eq : coverMap loc x y w = firstProjection loc x y z u := by
      apply (V x y).ι.isOpenEmbedding.injective
      change (coverMap loc x y ≫ (V x y).ι) w = (firstProjection loc x y z ≫ (V x y).ι) u
      rw [firstProjection_ι, morphismRestrict_ι]
      exact ha
    change changeChart loc x y (firstProjection loc x y z u) ∈ intersection loc y z x
    rw [← eq]
    change (coverMap loc x y ≫ changeChart loc x y) w ∈ intersection loc y z x
    rw [cover_change]
    have hz' : (W y).ι (other loc x y w) ∈ W z := by
      change (other loc x y ≫ (W y).ι) w ∈ W z
      rw [other_ι]
      exact hz
    have hx' : (W y).ι (other loc x y w) ∈ W x := by
      change (other loc x y ≫ (W y).ι) w ∈ W x
      rw [other_ι]
      exact a.property
    exact ⟨⟨other loc x y w, hz', rfl⟩, ⟨other loc x y w, hx', rfl⟩⟩)

@[reassoc]
theorem rotate_ι (x y z : X) :
    rotate loc x y z ≫ (intersection loc y z x).ι =
      firstProjection loc x y z ≫ changeChart loc x y :=
  IsOpenImmersion.lift_fac _ _ _

/-- Transport on triple overlaps keeps the same representative in the ambient scheme. -/
theorem step {T : Scheme.{u}} (x y z : X) (a : T ⟶ (W x).toScheme)
    (b : T ⟶ (intersection loc x y z).toScheme)
    (e : b ≫ (intersection loc x y z).ι = a ≫ q x) :
    ∃ c : T ⟶ (W y).toScheme, c ≫ (W y).ι = a ≫ (W x).ι ∧
      (b ≫ rotate loc x y z) ≫ (intersection loc y z x).ι = c ≫ q y := by
  obtain ⟨c, hc, k⟩ := move loc x y a (b ≫ firstProjection loc x y z)
    (by rw [Category.assoc, firstProjection_ι, e])
  exact ⟨c, hc, by rw [Category.assoc, rotate_ι, k, Category.assoc]⟩

theorem rotate_cycle (x y z : X) :
    rotate loc x y z ≫ rotate loc y z x ≫ rotate loc z x y = 𝟙 _ := by
  let U := intersection loc x y z
  let a := (q x ⁻¹ᵁ U).ι
  let b := q x ∣_ U
  have pkg := restrict_pkg (localPair loc x).w (localPair loc x) U
  have : QuasiCompact b := pkg.1
  have : Flat b := pkg.2.1
  have : Surjective b := pkg.2.2.2.1
  have : EffectiveEpi b := inferInstance
  obtain ⟨c, hc, ec⟩ := step loc x y z a b (morphismRestrict_ι _ _)
  obtain ⟨d, hd, ed⟩ := step loc y z x c _ ec
  obtain ⟨f, hf, ef⟩ := step loc z x y d _ ed
  have eq : f = a := (cancel_mono (W x).ι).mp (hf.trans (hd.trans hc))
  apply (cancel_epi b).mp
  apply (cancel_mono U.ι).mp
  rw [eq] at ef
  have endpt : b ≫ U.ι = a ≫ q x := morphismRestrict_ι _ _
  simpa only [Category.assoc, Category.comp_id] using! ef.trans endpt.symm

/-- The compatible local quotients as gluing data over the terminal scheme. -/
def atlas : Scheme.GlueDataOverBase (⊤_ Scheme.{u}) where
  J := X
  obj := Y
  proj _ := terminal.from _
  overlap := V
  overlap_self := domain_self loc
  t := transition loc
  t_over _ _ := terminal.hom_ext _ _
  t_self := transition_self loc
  t' := rotate loc
  t'_fac x y z := by
    apply (cancel_mono (V y x).ι).mp
    rw [Category.assoc, Scheme.homOfLE_ι, rotate_ι, Category.assoc, transition_ι]
  cocycle := rotate_cycle loc

/-- The gluing data of the quotient charts. -/
abbrev D := (atlas loc).toGlueData
/-- The open immersion of a local quotient into the glued scheme. -/
abbrev ιY (x : X) : Y x ⟶ (atlas loc).glued := (atlas loc).ι x

local instance (x : X) : IsOpenImmersion (ιY loc x) :=
  Scheme.GlueData.ι_isOpenImmersion (D loc) x

theorem chart_transition (x y : X) :
    changeChart loc x y ≫ ιY loc y = (V x y).ι ≫ ιY loc x := by
  rw [← transition_ι, Category.assoc]
  exact (atlas loc).t_ι x y

/-- The quotient map on a chart followed by its open immersion. -/
abbrev chart (x : X) := q x ≫ ιY loc x

theorem chart_comp_eq {T : Scheme.{u}} (x y : X) (a : T ⟶ (W x).toScheme)
    (b : T ⟶ (W y).toScheme) (e : a ≫ (W x).ι = b ≫ (W y).ι) :
    a ≫ chart loc x = b ≫ chart loc y := by
  have inside : Set.range (a ≫ q x) ⊆ Set.range (V x y).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    refine ⟨a z, ?_, rfl⟩
    change (a ≫ (W x).ι) z ∈ W y
    rw [e]
    exact (b z).property
  let f := IsOpenImmersion.lift (V x y).ι (a ≫ q x) inside
  have fac : f ≫ (V x y).ι = a ≫ q x := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨c, hc, hq⟩ := move loc x y a f fac
  have cb : c = b := (cancel_mono (W y).ι).mp (hc.trans e)
  rw [cb] at hq
  unfold chart
  rw [← Category.assoc, ← fac, Category.assoc, ← chart_transition,
    ← Category.assoc, ← hq, Category.assoc]

/-- The covering family of the invariant neighborhoods. -/
def coverW : X.OpenCover :=
  Scheme.Cover.mkOfCovers X (fun i => (W i).toScheme) (fun i => (W i).ι)
    (fun i => ⟨i, ⟨i, hxW i⟩, rfl⟩)

/-- The global quotient map obtained by gluing the local maps. -/
def pglued : X ⟶ (atlas loc).glued :=
  (coverW hxW).glueMorphisms (chart loc) (fun i j => chart_comp_eq loc i j _ _ pullback.condition)

theorem ι_pglued (x : X) : (W x).ι ≫ pglued hxW loc = q x ≫ ιY loc x :=
  (coverW hxW).ι_glueMorphisms _ _ x

theorem preimage_chart (x : X) :
    pglued hxW loc ⁻¹ᵁ (ιY loc x).opensRange = (W x).ι.opensRange := by
  rw [Scheme.Opens.opensRange_ι]
  ext z
  let a : (W z).toScheme := ⟨z, hxW z⟩
  have eq : (W z).ι ⁻¹ᵁ (pglued hxW loc ⁻¹ᵁ (ιY loc x).opensRange) = (W z).ι ⁻¹ᵁ W x := by
    change ((W z).ι ≫ pglued hxW loc) ⁻¹ᵁ (ιY loc x).opensRange = _
    rw [ι_pglued]
    change q z ⁻¹ᵁ (ιY loc z ⁻¹ᵁ (ιY loc x).opensRange) = _
    exact (congrArg (fun U => q z ⁻¹ᵁ U) ((atlas loc).preimage_opensRange_ι z x)).trans
      (preimage_domain loc z x)
  exact Iff.of_eq (congrArg (fun U : (W z).toScheme.Opens => a ∈ U) eq)

theorem isPullback_chart (x : X) :
    IsPullback (q x) (W x).ι (ιY loc x) (pglued hxW loc) :=
  IsOpenImmersion.isPullback _ _ _ _ (ι_pglued hxW loc x) (preimage_chart hxW loc x)

/-- Check an arbitrary target-local property against the original projections. -/
theorem property_pglued (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    (h : ∀ i, P (q i)) : P (pglued hxW loc) := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := P) (D loc).openCover).mpr
  intro i
  have square := (isPullback_chart hxW loc i).flip
  have comp : P (square.isoPullback.inv ≫ q i) :=
    MorphismProperty.RespectsIso.precomp (P := P) _ _ (h i)
  rw [square.isoPullback_inv_snd] at comp
  exact comp

theorem quasiCompact_pglued : QuasiCompact (pglued hxW loc) :=
  have : IsZariskiLocalAtTarget (@QuasiCompact : MorphismProperty Scheme.{u}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _
      instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat
  property_pglued hxW loc (@QuasiCompact.{u}) fun x => (ploc_spec s t W hinv loc x).2.1

theorem flat_pglued : Flat (pglued hxW loc) :=
  have := Stacks.Descent.flat_isZariskiLocalAtTarget.{u}
  property_pglued hxW loc (@Flat.{u}) fun x => (ploc_spec s t W hinv loc x).2.2.1

theorem lfp_pglued : LocallyOfFinitePresentation (pglued hxW loc) :=
  have := Stacks.Descent.locallyOfFinitePresentation_isZariskiLocalAtTarget.{u}
  property_pglued hxW loc (@LocallyOfFinitePresentation.{u})
    fun x => (ploc_spec s t W hinv loc x).2.2.2.1

theorem surjective_pglued : Surjective (pglued hxW loc) :=
  property_pglued hxW loc (@Surjective.{u}) fun x => (ploc_spec s t W hinv loc x).2.2.2.2.1

open AlgebraicCurves.Geometry.Schemes.Proofs in
open exists_isPullback_glue_of_isPullback_of_isOpenImmersion.TwoOpenGlue in
theorem isPullback_pglued : IsPullback s t (pglued hxW loc) (pglued hxW loc) := by
  apply Scheme.isPullback_of_openCover _ _ _ _ (coverW hxW)
  intro x
  have localSquare := (localPair loc x).paste_vert (isPullback_chart hxW loc x)
  erw [tW_ι] at localSquare
  exact chart_square (ι_pglued hxW loc x) (isPullback_morphismRestrict s (W x)) localSquare

theorem s_pglued : s ≫ pglued hxW loc = t ≫ pglued hxW loc :=
  (isPullback_pglued hxW loc).w

end

end SchemeTheory.Descent.QuotientGluing.AlgebraicGeometry.Scheme.QuotGlue

namespace AlgebraicGeometry.Scheme

open SchemeTheory.Descent.QuotientGluing.AlgebraicGeometry.Scheme.QuotGlue in
theorem exists_fppf_quotient_of_forall_exists_quotient_restrict
    {X R : Scheme.{u}} (s t : R ⟶ X)
    (W : X → X.Opens) (hxW : ∀ x, x ∈ W x) (hinv : ∀ x, s ⁻¹ᵁ W x = t ⁻¹ᵁ W x)
    (loc : ∀ x, ∃ (Y : Scheme.{u}) (p : (W x).toScheme ⟶ Y),
      (s ∣_ W x) ≫ p = ((R.isoOfEq (hinv x)).hom ≫ (t ∣_ W x)) ≫ p ∧
      Flat p ∧ LocallyOfFinitePresentation p ∧ QuasiCompact p ∧ Surjective p ∧
      IsPullback (s ∣_ W x) ((R.isoOfEq (hinv x)).hom ≫ (t ∣_ W x)) p p) :
    ∃ (Y : Scheme.{u}) (p : X ⟶ Y) (w : s ≫ p = t ≫ p),
      Flat p ∧ LocallyOfFinitePresentation p ∧ QuasiCompact p ∧ Surjective p ∧
      IsPullback s t p p ∧ Nonempty (IsColimit (Cofork.ofπ p w)) := by
  have data : ∀ x, ∃ (Y : Scheme.{u}) (p : (W x).toScheme ⟶ Y),
      (s ∣_ W x) ≫ p = tW s t W hinv x ≫ p ∧ QuasiCompact p ∧ Flat p ∧
      LocallyOfFinitePresentation p ∧ Surjective p ∧ IsPullback (s ∣_ W x) (tW s t W hinv x) p p :=
    fun x => (loc x).imp fun _ h => h.imp fun _ h =>
      ⟨h.1, h.2.2.2.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
  let p := pglued hxW data
  have pair : IsKernelPair p s t := isPullback_pglued hxW data
  have : Flat p := flat_pglued hxW data
  have : QuasiCompact p := quasiCompact_pglued hxW data
  have : Surjective p := surjective_pglued hxW data
  exact ⟨_, p, pair.w, ‹Flat p›, lfp_pglued hxW data, ‹QuasiCompact p›, ‹Surjective p›, pair,
    ⟨pair.toCoequalizer (regularEpiOfEffectiveEpi p)⟩⟩

end AlgebraicGeometry.Scheme

section

namespace SchemeTheory.Descent.InvariantAffineDescent.AlgebraicGeometry.Scheme

namespace InvariantAffineImage

variable {X R Y : Scheme.{u}} (s t : R ⟶ X) (p : X ⟶ Y)

/-- The largest open whose full preimage lies inside the prescribed open. -/
def imageOpen [UniversallyClosed p] (W : X.Opens) : Y.Opens :=
  ⟨{y | ∀ x, p x = y → x ∈ W}, by
    have e : {y | ∀ x, p x = y → x ∈ W} = (p '' (W : Set X)ᶜ)ᶜ := by
      ext y
      constructor
      · rintro h ⟨x, hx, eq⟩
        exact hx (h x eq)
      · intro h x eq
        by_contra hx
        exact h ⟨x, hx, eq⟩
    rw [e]
    exact (p.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩

theorem mem_imageOpen_iff [UniversallyClosed p] (W : X.Opens) (y : Y) :
    y ∈ imageOpen p W ↔ ∀ x : X, p x = y → x ∈ W := Iff.rfl

theorem preimage_imageOpen_eq [UniversallyClosed p] (hR : IsPullback s t p p) (W : X.Opens)
    (hinv : s ⁻¹ᵁ W = t ⁻¹ᵁ W) : p ⁻¹ᵁ imageOpen p W = W := by
  ext x
  exact ⟨fun h => h x rfl, fun hx y e => mem_of_apply_eq s t p hR W hinv hx e⟩

end InvariantAffineImage

/-- Pulling back the first projection restricts an invariant relation.
The second projection is then determined by its composite into the ambient scheme. -/
theorem equivalenceRelation_restrict {X R : Scheme.{u}} (s t : R ⟶ X) (U : X.Opens) (hinv : s ⁻¹ᵁ U
    = t ⁻¹ᵁ U)
    (hmono : ∀ {T : Scheme.{u}} (a b : T ⟶ R), a ≫ s = b ≫ s → a ≫ t = b ≫ t → a = b)
    (hequiv : ∀ T : Scheme.{u},
      _root_.Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y) :
    (∀ {T : Scheme.{u}} (a b : T ⟶ (s ⁻¹ᵁ U).toScheme),
        a ≫ (s ∣_ U) = b ≫ (s ∣_ U) →
        a ≫ ((R.isoOfEq hinv).hom ≫ (t ∣_ U)) = b ≫ ((R.isoOfEq hinv).hom ≫ (t ∣_ U)) → a = b) ∧
    (∀ T : Scheme.{u}, _root_.Equivalence fun x y : T ⟶ U.toScheme =>
        ∃ φ : T ⟶ (s ⁻¹ᵁ U).toScheme, φ ≫ (s ∣_ U) = x ∧ φ ≫ ((R.isoOfEq hinv).hom ≫ (t ∣_ U)) = y)
          := by
  let a := s ∣_ U
  let b := (R.isoOfEq hinv).hom ≫ (t ∣_ U)
  let i := (s ⁻¹ᵁ U).ι
  have ha : a ≫ U.ι = i ≫ s := morphismRestrict_ι _ _
  have hb : b ≫ U.ι = i ≫ t := by
    unfold b
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.isoOfEq_hom_ι]
  have sq : IsPullback a i U.ι s := isPullback_morphismRestrict s U
  constructor
  · intro T x y e d
    apply (cancel_mono i).mp
    apply hmono
    · change x ≫ a = y ≫ a at e
      rw [Category.assoc, Category.assoc, ← ha, ← Category.assoc, ← Category.assoc, e]
    · change x ≫ b = y ≫ b at d
      rw [Category.assoc, Category.assoc, ← hb, ← Category.assoc x b, ← Category.assoc y b, d]
  · intro T
    let E := fun x y : T ⟶ U.toScheme =>
      ∃ r : T ⟶ (s ⁻¹ᵁ U).toScheme, r ≫ a = x ∧ r ≫ b = y
    have up {x y} (h : E x y) :
        ∃ r : T ⟶ R, r ≫ s = x ≫ U.ι ∧ r ≫ t = y ≫ U.ι := by
      obtain ⟨r, rfl, rfl⟩ := h
      exact ⟨r ≫ i, by rw [Category.assoc, Category.assoc, ha],
        by rw [Category.assoc, Category.assoc, hb]⟩
    have down {x y : T ⟶ U.toScheme}
        (h : ∃ r : T ⟶ R, r ≫ s = x ≫ U.ι ∧ r ≫ t = y ≫ U.ι) : E x y := by
      obtain ⟨r, e, d⟩ := h
      refine ⟨sq.lift x r e.symm, sq.lift_fst _ _ _, (cancel_mono U.ι).mp ?_⟩
      rw [Category.assoc, hb, ← Category.assoc, sq.lift_snd, d]
    change _root_.Equivalence E
    exact ⟨fun x => down ((hequiv T).refl _), fun h => down ((hequiv T).symm (up h)),
      fun h k => down ((hequiv T).trans (up h) (up k))⟩

end SchemeTheory.Descent.InvariantAffineDescent.AlgebraicGeometry.Scheme

open SchemeTheory.Descent.InvariantAffineDescent.AlgebraicGeometry.Scheme.InvariantAffineImage

namespace AlgebraicGeometry.Scheme

theorem exists_isAffineOpen_preimage_eq_of_invariant {X R Y : Scheme.{u}} (s t : R ⟶ X)
    [IsFinite s] [Flat s] [LocallyOfFinitePresentation s]
    [IsFinite t] [Flat t] [LocallyOfFinitePresentation t]
    (_hmono : ∀ {T : Scheme.{u}} (a b : T ⟶ R), a ≫ s = b ≫ s → a ≫ t = b ≫ t → a = b)
    (_hequiv : ∀ T : Scheme.{u},
      _root_.Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y)
    (p : X ⟶ Y) (_w : s ≫ p = t ≫ p)
    [IsFinite p] [Flat p] [LocallyOfFinitePresentation p] [Surjective p]
    (hR : IsPullback s t p p) (W : X.Opens) (hW : IsAffineOpen W) (hinv : s ⁻¹ᵁ W = t ⁻¹ᵁ W) :
    ∃ V : Y.Opens, IsAffineOpen V ∧ p ⁻¹ᵁ V = W := by
  have e := preimage_imageOpen_eq s t p hR W hinv
  exact ⟨imageOpen p W, isAffineOpen_of_finite_flat_surjective_preimage p _ (e.symm ▸ hW), e⟩

end AlgebraicGeometry.Scheme

namespace SchemeTheory.Descent.InvariantAffineNeighborhoods.InvariantNeighborhoods

open AlgebraicCurves.Geometry.Schemes.Proofs
open Scheme_exists_affine_quotient_of_finiteLocallyFree_equivalenceRelation.Q1AFF

variable {X R : Scheme.{u}} (s t : R ⟶ X)

/-- Orbit written as the image of a single fiber. -/
def cls (w : X) : Set X := t '' (s ⁻¹' {w})

section points

variable (hequiv : ∀ T : Scheme.{u},
  _root_.Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y)
include hequiv

private theorem classes_equivalence : _root_.Equivalence fun x y : X ↦ y ∈ cls s t x := by
  let P := Over.mk (terminal.from R)
  let U := Over.mk (terminal.from X)
  let a : P ⟶ U := Over.homMk s (terminal.hom_ext _ _)
  let b : P ⟶ U := Over.homMk t (terminal.hom_ext _ _)
  let j : Stacks.Groupoids.PreRelation P U := prod.lift a b
  have l : j.target = a := prod.lift_fst _ _
  have r : j.source = b := prod.lift_snd _ _
  have rel : Stacks.Groupoids.IsPreEquivalenceRelation j := by
    apply pointwise_relation
    rw [l, r]
    exact hequiv
  have h := AlgebraicGeometry.PreRelation.equivalence_sourceTargetRel j rel
  rw [l, r] at h
  exact h

theorem cls_symm {w w' : X} (h : w' ∈ cls s t w) : w ∈ cls s t w' :=
  (classes_equivalence s t hequiv).symm h

theorem mem_cls_self (w : X) : w ∈ cls s t w :=
  (classes_equivalence s t hequiv).refl w

theorem cls_trans {w w' w'' : X} (h : w' ∈ cls s t w) (h' : w'' ∈ cls s t w') : w'' ∈ cls s t w :=
  (classes_equivalence s t hequiv).trans h h'

theorem exists_inv (r : R) : ∃ r' : R, s r' = t r ∧ t r' = s r :=
  cls_symm s t hequiv ⟨r, rfl, rfl⟩

theorem cls_eq_of_mem {w w' : X} (h : w' ∈ cls s t w) : cls s t w' = cls s t w := by
  apply Set.Subset.antisymm
  · exact fun _ => cls_trans s t hequiv h
  · exact fun _ => cls_trans s t hequiv (cls_symm s t hequiv h)

end points

section Interior

variable [IsFinite t] (U : X.Opens)

/-- Require both endpoints of every arrow ending at a point to lie in the open. -/
def W' : X.Opens := imageOpen t (s ⁻¹ᵁ U ⊓ t ⁻¹ᵁ U)

theorem mem_W'_iff (w : X) : w ∈ W' s t U ↔ ∀ z : R, t z = w → s z ∈ U ∧ t z ∈ U := Iff.rfl

variable (hequiv : ∀ T : Scheme.{u},
  _root_.Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y)
include hequiv

theorem mem_W'_iff_cls_subset (w : X) :
    w ∈ W' s t U ↔ cls s t w ⊆ (U : Set X) := by
  constructor
  · intro hw y hy
    obtain ⟨r, hr, e⟩ := cls_symm s t hequiv hy
    change s r = y at hr
    exact hr ▸ (hw r e).1
  · intro h r e
    have hr : s r ∈ cls s t w := cls_symm s t hequiv ⟨r, rfl, e⟩
    refine ⟨h hr, ?_⟩
    change t r ∈ U
    rw [e]
    exact h (mem_cls_self s t hequiv w)

theorem cls_subset_W' {x : X} (hx : cls s t x ⊆ (U : Set X)) : cls s t x ⊆ (W' s t U : Set X) :=
  fun w hw => (mem_W'_iff_cls_subset s t U hequiv w).mpr
    ((cls_eq_of_mem s t hequiv hw).symm ▸ hx)

theorem W'_le : W' s t U ≤ U :=
  fun x hx => (mem_W'_iff_cls_subset s t U hequiv x).mp hx (mem_cls_self s t hequiv x)

theorem preimage_W'_le : s ⁻¹ᵁ W' s t U ≤ t ⁻¹ᵁ U :=
  fun r hr => (mem_W'_iff_cls_subset s t U hequiv (s r)).mp hr ⟨r, rfl, rfl⟩

theorem W'_invariant : s ⁻¹ᵁ W' s t U = t ⁻¹ᵁ W' s t U := by
  ext r
  change s r ∈ W' s t U ↔ t r ∈ W' s t U
  rw [mem_W'_iff_cls_subset s t U hequiv, mem_W'_iff_cls_subset s t U hequiv,
    cls_eq_of_mem s t hequiv (⟨r, rfl, rfl⟩ : t r ∈ cls s t (s r))]

end Interior

section Norm

variable [IsFinite s] [Flat s] [LocallyOfFinitePresentation s]

theorem exists_basicOpen_forall {U : X.Opens} (f : Γ(X, U)) (hD : IsAffineOpen (X.basicOpen f))
    (hVU : s ⁻¹ᵁ X.basicOpen f ≤ t ⁻¹ᵁ U) :
    ∃ g : Γ(X, X.basicOpen f), ∀ w : X, w ∈ X.basicOpen f →
      (w ∈ X.basicOpen g ↔ ∀ r : R, s r = w → t r ∈ X.basicOpen f) := by
  have : Stacks.Morphisms.IsFiniteLocallyFree s :=
    (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation s).mpr
      ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨fin, proj⟩ := finite_projective_app_of_isFiniteLocallyFree s hD
  let D := X.basicOpen f
  let sectionOnFiber := t.appLE U (s ⁻¹ᵁ D) hVU f
  let : Algebra Γ(X, D) Γ(R, s ⁻¹ᵁ D) := (s.app D).hom.toAlgebra
  have : Module.Finite Γ(X, D) Γ(R, s ⁻¹ᵁ D) := fin
  have : Module.Projective Γ(X, D) Γ(R, s ⁻¹ᵁ D) := proj
  refine ⟨Algebra.projectiveNorm Γ(X, D) sectionOnFiber, fun w hw => ?_⟩
  rw [mem_basicOpen_projectiveNorm_iff s hD (hD.preimage s) fin proj sectionOnFiber hw,
    show R.basicOpen sectionOnFiber = s ⁻¹ᵁ D ⊓ t ⁻¹ᵁ D from
      Scheme.basicOpen_appLE t (s ⁻¹ᵁ D) U hVU f]
  exact ⟨fun h r e => (h r e).2, fun h r e => ⟨show s r ∈ D from e.symm ▸ hw, h r e⟩⟩

theorem affine_interior [IsFinite t] (hequiv : ∀ T : Scheme.{u},
    _root_.Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y)
    {U : X.Opens} (f : Γ(X, U)) (hD : IsAffineOpen (X.basicOpen f))
    (h : s ⁻¹ᵁ X.basicOpen f ≤ t ⁻¹ᵁ U) : IsAffineOpen (W' s t (X.basicOpen f)) := by
  obtain ⟨g, hg⟩ := exists_basicOpen_forall s t f hD h
  suffices W' s t (X.basicOpen f) = X.basicOpen g from this.symm ▸ hD.basicOpen g
  ext x
  erw [mem_W'_iff_cls_subset s t _ hequiv]
  constructor
  · intro hx
    exact (hg x (hx (mem_cls_self s t hequiv x))).mpr fun r e => hx ⟨r, e, rfl⟩
  · intro hx y hy
    obtain ⟨r, e, rfl⟩ := hy
    exact (hg x (X.basicOpen_le g hx)).mp hx r e

end Norm

theorem main_finite [IsFinite s] [Flat s] [LocallyOfFinitePresentation s]
    [IsFinite t] [Flat t] [LocallyOfFinitePresentation t]
    (hequiv : ∀ T : Scheme.{u},
      _root_.Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y)
    {S : Set X} (hS : S.Finite) {U : X.Opens} (hU : IsAffineOpen U)
    (hSU : ∀ x ∈ S, ∀ r : R, s r = x → t r ∈ U) :
    ∃ W : X.Opens, IsAffineOpen W ∧ S ⊆ (W : Set X) ∧ W ≤ U ∧ s ⁻¹ᵁ W = t ⁻¹ᵁ W := by
  let E := t '' (s ⁻¹' S)
  have finite : E.Finite := (s.finite_preimage hS).image _
  have all (x : X) (hx : x ∈ S) : cls s t x ⊆ E := by
    rintro _ ⟨r, h, rfl⟩
    change s r = x at h
    exact ⟨r, show s r ∈ S from h.symm ▸ hx, rfl⟩
  have inside : E ⊆ (U : Set X) := by
    rintro _ ⟨r, h, rfl⟩
    exact hSU (s r) h r rfl
  have inner : E ⊆ (W' s t U : Set X) := by
    rintro _ ⟨r, h, rfl⟩
    exact cls_subset_W' s t U hequiv ((all (s r) h).trans inside) ⟨r, rfl, rfl⟩
  obtain ⟨f, cover, small⟩ := hU.exists_basicOpen_subset_of_finite finite inside _ inner
  exact ⟨W' s t (X.basicOpen f), affine_interior s t hequiv f (hU.basicOpen f)
    ((Scheme.Hom.preimage_mono s small).trans (preimage_W'_le s t U hequiv)),
    fun x hx => (mem_W'_iff_cls_subset s t _ hequiv x).mpr ((all x hx).trans cover),
    (W'_le s t _ hequiv).trans (X.basicOpen_le f), W'_invariant s t _ hequiv⟩

end SchemeTheory.Descent.InvariantAffineNeighborhoods.InvariantNeighborhoods

open SchemeTheory.Descent.InvariantAffineNeighborhoods

namespace AlgebraicGeometry.Scheme

theorem exists_invariant_isAffineOpen_of_finite_of_finiteLocallyFree_equivalenceRelation
    {X R : Scheme.{u}} (s t : R ⟶ X)
    [IsFinite s] [Flat s] [LocallyOfFinitePresentation s]
    [IsFinite t] [Flat t] [LocallyOfFinitePresentation t]
    (hequiv : ∀ T : Scheme.{u},
      _root_.Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y)
    {S : Set X} (hS : S.Finite) {U : X.Opens} (hU : IsAffineOpen U)
    (hSU : ∀ x ∈ S, ∀ r : R, s r = x → t r ∈ U) :
    ∃ W : X.Opens, IsAffineOpen W ∧ S ⊆ (W : Set X) ∧ W ≤ U ∧ s ⁻¹ᵁ W = t ⁻¹ᵁ W :=
  InvariantNeighborhoods.main_finite s t hequiv hS hU hSU

end AlgebraicGeometry.Scheme
end
