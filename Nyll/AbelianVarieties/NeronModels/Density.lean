/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeDoubledLineRepresentable
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Nyll.AbelianVarieties.NeronModels.Basic
public import Nyll.AbelianVarieties.NeronModels.GenericFibre
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.HomotopySequenceSteinCover
public import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.LocalGeometry.PuncturedDVR

/-!
# Dense domains for partial group laws

Restrict partial multiplication to dense fibrewise domains, preserve density under base change,
and compare morphisms through the reduced closure of the multiplication graph.
-/

@[expose] public section

section
namespace AbelianVarieties.NOSProofs.AssociativityRestriction


universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
    Topology

namespace PartialMultiplication

section Topo

variable {P : Type*} [TopologicalSpace P]

/-- Density of a subset inside a specified fibre or subspace. -/
def DenseIn (S F : Set P) : Prop := F ⊆ closure (S ∩ F)

theorem denseIn_iff_dense_preimage_val (S F : Set P) :
    DenseIn S F ↔ Dense ((Subtype.val : F → P) ⁻¹' S) := by
  rw [DenseIn, Subtype.dense_iff, Subtype.image_preimage_coe, Set.inter_comm]

theorem denseIn_setOf_iff {p : P → Prop} (S : Set P) :
    DenseIn S {q | p q} ↔ Dense ((Subtype.val : {q // p q} → P) ⁻¹' S) :=
  denseIn_iff_dense_preimage_val S {q | p q}

theorem DenseIn.mono {S S' F : Set P} (h : DenseIn S F) (hS : S ⊆ S') : DenseIn S' F :=
  h.trans (closure_mono (fun _ q => ⟨hS q.1, q.2⟩))

theorem DenseIn.image_iff {W : Type*} [TopologicalSpace W] {φ : W → P} (hφ : IsInducing φ) {F : Set
    P}
    (hd : DenseIn (Set.range φ) F) (S : Set W) :
    DenseIn (φ '' S) F ↔ DenseIn S (φ ⁻¹' F) := by
  have pre : closure (S ∩ φ ⁻¹' F) = φ ⁻¹' closure ((φ '' S) ∩ F) := by
    rw [hφ.closure_eq_preimage_closure_image, Set.image_inter_preimage]
  unfold DenseIn
  rw [pre]
  refine ⟨fun h => Set.preimage_mono h, fun h => hd.trans ?_⟩
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨⟨w, rfl⟩, hw⟩
  exact h (show w ∈ φ ⁻¹' F from hw)

/-- Descend density of an image on a fibre along an inducing map. -/
private theorem restrictDensity {Y X W : Scheme.{u}} {Z : Scheme.{u}}
    (j : W ⟶ Y) [IsOpenImmersion j] (i : Z ⟶ X) [IsOpenImmersion i]
    (g : Y ⟶ X) (h : W ⟶ Z) (comm : j ≫ g = h ≫ i)
    {S : Set Y} {V : Set W} (image : j '' V = S) (x : Z)
    (dense : Dense ((Subtype.val : {q : Y // g q = i x} → Y) ⁻¹' S)) :
    Dense ((Subtype.val : {q : W // h q = x} → W) ⁻¹' V) := by
  rw [← image, ← denseIn_setOf_iff] at dense
  have full := dense.mono (Set.image_subset_range j V)
  have fibre : j ⁻¹' {q : Y | g q = i x} = {q : W | h q = x} := by
    ext q
    change (j ≫ g) q = i x ↔ h q = x
    rw [comm, Scheme.Hom.comp_apply, i.isOpenEmbedding.injective.eq_iff]
  rw [← denseIn_setOf_iff, ← fibre]
  exact (DenseIn.image_iff j.isOpenEmbedding.isInducing full V).mp dense

end Topo

section GenericPoint

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

scoped instance isOpenImmersion_specGenericFibreInclusion : IsOpenImmersion
    (specGenericFibreInclusion R K) :=
  Scheme.isOpenImmersion_SpecMap_fractionField_of_dvr R K

theorem range_specGenericFibreInclusion :
    Set.range (specGenericFibreInclusion R K).base = {q | q ≠ IsLocalRing.closedPoint R} :=
  Scheme.range_SpecMap_fractionField_of_dvr R K

theorem specGenericFibreInclusion_ne_closedPoint (p : Spec (CommRingCat.of K)) :
    (specGenericFibreInclusion R K).base p ≠ IsLocalRing.closedPoint R := by
  have hp := Set.mem_range_self (f := (specGenericFibreInclusion R K).base) p
  rwa [range_specGenericFibreInclusion] at hp

end GenericPoint

section Algebra

variable {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
variable {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
variable (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)

/-- The relation saying that generic-fibre images multiply to the prescribed third point. -/
def MulRel {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (a b τ : SchemeHomOver t f) : Prop :=
  NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f t τ) e =
    LXK.mul (pullback.snd t (specGenericFibreInclusion R K))
      (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f t a) e)
      (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f t b) e)

variable {K LXK f e}

theorem grj_comp_eq {B T' T A : Scheme.{u}} {t : T ⟶ B} {t' : T' ⟶ B} {g : A ⟶ B}
    (ψ : SchemeHomOver t' t) (x : SchemeHomOver t g) :
    GoodReductionJacobian.schemeHomOverComp ψ.val ψ.property x =
      NeronModelInfra.schemeHomOverComp ψ x := rfl

theorem MulRel.comp {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec
    (CommRingCat.of R)}
    {a b τ : SchemeHomOver t f} (h : MulRel K LXK f e a b τ) (ψ : SchemeHomOver t' t) :
    MulRel K LXK f e (NeronModelInfra.schemeHomOverComp ψ a) (NeronModelInfra.schemeHomOverComp ψ b)
      (NeronModelInfra.schemeHomOverComp ψ τ) := by
  unfold MulRel
  simp only [genericFibreRestrict_schemeHomOverComp, schemeHomOverComp_assoc]
  unfold MulRel at h
  rw [h, ← grj_comp_eq _ (LXK.mul _ _ _), LXK.mul_natural]
  rfl

theorem comp_e_injective [IsIso e.val] {S : Scheme.{u}} {s : S ⟶ Spec (.of K)}
    {x y : SchemeHomOver s (pullback.snd f (specGenericFibreInclusion R K))}
    (h : NeronModelInfra.schemeHomOverComp x e = NeronModelInfra.schemeHomOverComp y e) : x = y :=
  Subtype.ext ((cancel_mono e.val).mp (congrArg Subtype.val h))

theorem mulRel_iff_display (U : (pullback f f).Opens) (τ : SchemeHomOver (U.ι ≫ pullback.fst f f ≫
    f) f)
    (c d : SchemeHomOver (pullback.fst f f ≫ f) f) :
    MulRel K LXK f e
      (NeronModelInfra.schemeHomOverComp (⟨U.ι, rfl⟩ : SchemeHomOver (U.ι ≫ pullback.fst f f ≫ f) _)
        c)
      (NeronModelInfra.schemeHomOverComp (⟨U.ι, rfl⟩ : SchemeHomOver (U.ι ≫ pullback.fst f f ≫ f) _)
        d) τ ↔
    (NeronModelInfra.schemeHomOverComp
        (genericFibreRestrict R K f (U.ι ≫ pullback.fst f f ≫ f) τ) e).val =
      pullback.map (U.ι ≫ pullback.fst f f ≫ f) (specGenericFibreInclusion R K)
          (pullback.fst f f ≫ f) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
        (LXK.mul (pullback.snd (pullback.fst f f ≫ f) (specGenericFibreInclusion R K))
          (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f (pullback.fst f f ≫ f) c)
            e)
          (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f (pullback.fst f f ≫ f) d)
            e)).val := by
  let j : SchemeHomOver (U.ι ≫ pullback.fst f f ≫ f) (pullback.fst f f ≫ f) := ⟨U.ι, rfl⟩
  let g := genericFibreRestrict R K _ _ j
  let read (x : SchemeHomOver (pullback.fst f f ≫ f) f) :=
    NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f _ x) e
  have formula := congrArg Subtype.val (LXK.mul_natural _ _ g.val g.property (read c) (read d))
  rw [GoodReductionJacobian.schemeHomOverComp_coe] at formula
  rw [← genericFibreRestrict_coe_eq_pullbackMap (K := K) _ _ j (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)]
  change _ ↔ _ = g.val ≫ (LXK.mul _ (read c) (read d)).val
  rw [formula, MulRel, Subtype.ext_iff]
  simp only [genericFibreRestrict_schemeHomOverComp, schemeHomOverComp_assoc]
  rfl

theorem mulRel_of_display (W : (pullback f f).Opens) (m : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f)
    f)
    (hmK : (NeronModelInfra.schemeHomOverComp
        (genericFibreRestrict R K f (W.ι ≫ pullback.fst f f ≫ f) m) e).val =
      pullback.map (W.ι ≫ pullback.fst f f ≫ f) (specGenericFibreInclusion R K)
          (pullback.fst f f ≫ f) (specGenericFibreInclusion R K) W.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
        (LXK.mul (pullback.snd (pullback.fst f f ≫ f) (specGenericFibreInclusion R K))
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩) e)
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (pullback.fst f f ≫ f)
              ⟨pullback.snd f f, pullback.condition.symm⟩) e)).val)
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (w : SchemeHomOver t (W.ι ≫ pullback.fst f f ≫ f)) (a b τ : SchemeHomOver t f)
    (ha : a.val = w.val ≫ W.ι ≫ pullback.fst f f) (hb : b.val = w.val ≫ W.ι ≫ pullback.snd f f)
    (hτ : τ.val = w.val ≫ m.val) : MulRel K LXK f e a b τ := by
  have rule := (mulRel_iff_display (K := K) (LXK := LXK) (e := e) W m
    ⟨pullback.fst f f, rfl⟩
      ⟨pullback.snd f f, pullback.condition.symm⟩).mpr hmK
  have replacePoint (x : SchemeHomOver t f) (z : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) f)
      (eq : x.val = w.val ≫ z.val) : x = NeronModelInfra.schemeHomOverComp w z := Subtype.ext eq
  rw [replacePoint a ⟨W.ι ≫ pullback.fst f f, Category.assoc _ _ _⟩ ha,
    replacePoint b ⟨W.ι ≫ pullback.snd f f, by rw [Category.assoc, ← pullback.condition]⟩ hb,
    replacePoint τ m hτ]
  exact rule.comp w

end Algebra

theorem range_comp_base {A B C : Scheme.{u}} (φ : A ⟶ B) (ψ : B ⟶ C) :
    Set.range (φ ≫ ψ).base = ψ.base '' Set.range φ.base :=
  Set.range_comp ψ.base φ.base

section AssocFrame

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
variable (D : (pullback y y).Opens) (M : SchemeHomOver (D.ι ≫ pullback.fst y y ≫ y) y)

/-- The space of two composable pairs in the partial multiplication domain. -/
abbrev DD : Scheme.{u} := pullback (D.ι ≫ pullback.snd y y) (D.ι ≫ pullback.fst y y)

/-- The first composable pair. -/
abbrev Q12 : DD y D ⟶ D := pullback.fst (D.ι ≫ pullback.snd y y) (D.ι ≫ pullback.fst y y)

/-- The second composable pair. -/
abbrev Q23 : DD y D ⟶ D := pullback.snd (D.ι ≫ pullback.snd y y) (D.ι ≫ pullback.fst y y)

@[reassoc]
theorem Q12_snd : Q12 y D ≫ D.ι ≫ pullback.snd y y = Q23 y D ≫ D.ι ≫ pullback.fst y y :=
  pullback.condition

/-- Both pairs of coordinates are over the middle entry of the composable pair. -/
def mulFst : DD y D ⟶ pullback y y :=
  pairOverBase (f := y) (g := y) (t := Q23 y D ≫ D.ι ≫ pullback.fst y y ≫ y)
    ⟨Q12 y D ≫ M.val, by rw [Category.assoc, M.property, pullback.condition, Q12_snd_assoc,
      pullback.condition]⟩
    ⟨Q23 y D ≫ D.ι ≫ pullback.snd y y, by
      rw [Category.assoc, Category.assoc, pullback.condition]⟩

/-- Pair the first entry with the product of the last two. -/
def mulSnd : DD y D ⟶ pullback y y :=
  pairOverBase (f := y) (g := y) (t := Q23 y D ≫ D.ι ≫ pullback.fst y y ≫ y)
    ⟨Q12 y D ≫ D.ι ≫ pullback.fst y y, by
      rw [Category.assoc, Category.assoc, pullback.condition, Q12_snd_assoc,
      pullback.condition]⟩
    ⟨Q23 y D ≫ M.val, by rw [Category.assoc, M.property]⟩

@[reassoc (attr := simp)]
theorem mulFst_fst : mulFst y D M ≫ pullback.fst y y = Q12 y D ≫ M.val := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem mulFst_snd : mulFst y D M ≫ pullback.snd y y = Q23 y D ≫ D.ι ≫ pullback.snd y y :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem mulSnd_fst : mulSnd y D M ≫ pullback.fst y y = Q12 y D ≫ D.ι ≫ pullback.fst y y :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem mulSnd_snd : mulSnd y D M ≫ pullback.snd y y = Q23 y D ≫ M.val := pullback.lift_snd _ _ _

/-- The open locus on which both iterated products are defined. -/
def A : (DD y D).Opens := mulFst y D M ⁻¹ᵁ D ⊓ mulSnd y D M ⁻¹ᵁ D

/-- Restrict both candidate pairs simultaneously to the domain of the law. -/
def dF : (A y D M : Scheme.{u}) ⟶ D :=
  (mulFst y D M).resLE D (A y D M) inf_le_left

/-- Restrict the second pair to the domain of multiplication. -/
def dG : (A y D M : Scheme.{u}) ⟶ D :=
  (mulSnd y D M).resLE D (A y D M) inf_le_right

@[reassoc (attr := simp)]
theorem dF_ι : dF y D M ≫ D.ι = (A y D M).ι ≫ mulFst y D M :=
  Scheme.Hom.resLE_comp_ι _ _

@[reassoc (attr := simp)]
theorem dG_ι : dG y D M ≫ D.ι = (A y D M).ι ≫ mulSnd y D M :=
  Scheme.Hom.resLE_comp_ι _ _

/-- The first of the two iterated multiplication maps being compared. -/
def FF : (A y D M : Scheme.{u}) ⟶ Y := dF y D M ≫ M.val

/-- The second of the two iterated multiplication maps being compared. -/
def GG : (A y D M : Scheme.{u}) ⟶ Y := dG y D M ≫ M.val

theorem FF_y : FF y D M ≫ y = (A y D M).ι ≫ Q12 y D ≫ D.ι ≫ pullback.fst y y ≫ y := by
  rw [FF, Category.assoc, M.property, dF_ι_assoc, mulFst_fst_assoc, M.property]

theorem GG_y : GG y D M ≫ y = (A y D M).ι ≫ Q12 y D ≫ D.ι ≫ pullback.fst y y ≫ y := by
  rw [GG, Category.assoc, M.property, dG_ι_assoc, mulSnd_fst_assoc]

theorem assoc_of_FF_eq_GG (hFG : FF y D M = GG y D M)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (u v p q : SchemeHomOver t (D.ι ≫ pullback.fst y y ≫ y))
    (h₁ : u.val ≫ D.ι ≫ pullback.snd y y = v.val ≫ D.ι ≫ pullback.fst y y)
    (h₂ : p.val ≫ D.ι ≫ pullback.fst y y = u.val ≫ M.val)
    (h₃ : p.val ≫ D.ι ≫ pullback.snd y y = v.val ≫ D.ι ≫ pullback.snd y y)
    (h₄ : q.val ≫ D.ι ≫ pullback.fst y y = u.val ≫ D.ι ≫ pullback.fst y y)
    (h₅ : q.val ≫ D.ι ≫ pullback.snd y y = v.val ≫ M.val) :
    p.val ≫ M.val = q.val ≫ M.val := by
  let z : T ⟶ DD y D := pullback.lift u.val v.val h₁
  have l : z ≫ mulFst y D M = p.val ≫ D.ι := by
    apply pullback.hom_ext <;> simp only [Category.assoc, mulFst_fst, mulFst_snd,
      z, Q12, Q23, pullback.lift_fst_assoc, pullback.lift_snd_assoc, h₂, h₃]
  have r : z ≫ mulSnd y D M = q.val ≫ D.ι := by
    apply pullback.hom_ext <;> simp only [Category.assoc, mulSnd_fst, mulSnd_snd,
      z, Q12, Q23, pullback.lift_fst_assoc, pullback.lift_snd_assoc, h₄, h₅]
  have mem (a : DD y D ⟶ pullback y y) (b : T ⟶ D) (h : z ≫ a = b ≫ D.ι) (x : T) :
      a (z x) ∈ D := by
    change (z ≫ a) x ∈ D
    rw [h]
    exact (b x).property
  obtain ⟨w, hw⟩ : ∃ w : T ⟶ A y D M, w ≫ (A y D M).ι = z := by
    have sub : Set.range z ⊆ Set.range (A y D M).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      exact ⟨mem _ _ l x, mem _ _ r x⟩
    exact ⟨_, IsOpenImmersion.lift_fac (A y D M).ι z sub⟩
  have lift (a : DD y D ⟶ pullback y y) (b : T ⟶ D) (c : (A y D M : Scheme.{u}) ⟶ D)
      (h : z ≫ a = b ≫ D.ι) (hc : c ≫ D.ι = (A y D M).ι ≫ a) : w ≫ c = b := by
    rw [← cancel_mono D.ι, Category.assoc, hc, reassoc_of% hw, h]
  simpa only [FF, GG, ← Category.assoc, lift _ _ _ l (dF_ι y D M), lift _ _ _ r (dG_ι y D M)]
    using congrArg (fun k => w ≫ k) hFG

end AssocFrame

section Assoc

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
variable {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
variable [Smooth f] [IsSeparated f]
variable (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsIso e.val]
variable (W : (pullback f f).Opens) (m : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) f)
variable (hmK : (NeronModelInfra.schemeHomOverComp
        (genericFibreRestrict R K f (W.ι ≫ pullback.fst f f ≫ f) m) e).val =
      pullback.map (W.ι ≫ pullback.fst f f ≫ f) (specGenericFibreInclusion R K)
          (pullback.fst f f ≫ f) (specGenericFibreInclusion R K) W.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
        (LXK.mul (pullback.snd (pullback.fst f f ≫ f) (specGenericFibreInclusion R K))
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩) e)
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (pullback.fst f f ≫ f)
              ⟨pullback.snd f f, pullback.condition.symm⟩) e)).val)
omit [IsDiscreteValuationRing R] in
include hmK in
/-- Check associativity before shrinking. The space of composable triples is
flat, so equality of the parenthesizations can be checked over the field. -/
private theorem genericAssoc : FF f W m = GG f W m := by
  let t := (A f W m).ι ≫ Q12 f W ≫ W.ι ≫ pullback.fst f f ≫ f
  let w := W.ι ≫ pullback.fst f f ≫ f
  let x : SchemeHomOver w f := ⟨W.ι ≫ pullback.fst f f, Category.assoc _ _ _⟩
  let y : SchemeHomOver w f :=
    ⟨W.ι ≫ pullback.snd f f, by rw [Category.assoc, ← pullback.condition]⟩
  have rule : MulRel K LXK f e x y m :=
    (mulRel_iff_display W m ⟨pullback.fst f f, rfl⟩
      ⟨pullback.snd f f, pullback.condition.symm⟩).mpr hmK
  let u : SchemeHomOver t w := ⟨(A f W m).ι ≫ Q12 f W, Category.assoc _ _ _⟩
  let v : SchemeHomOver t w := ⟨(A f W m).ι ≫ Q23 f W, by
    unfold t w
    rw [Category.assoc, ← Q12_snd_assoc, ← pullback.condition]⟩
  let p : SchemeHomOver t w := ⟨dF f W m, by
    unfold t w
    rw [dF_ι_assoc, mulFst_fst_assoc, m.property]⟩
  let q : SchemeHomOver t w := ⟨dG f W m, by
    unfold t w
    rw [dG_ι_assoc, mulSnd_fst_assoc]⟩
  have coord (a : SchemeHomOver t w) (b : SchemeHomOver w f)
      (c : SchemeHomOver t w) (d : SchemeHomOver w f) (eq : a.val ≫ b.val = c.val ≫ d.val) :
      NeronModelInfra.schemeHomOverComp a b = NeronModelInfra.schemeHomOverComp c d :=
    Subtype.ext eq
  have mid := coord u y v x (by
    simp only [u,v,x,y, Category.assoc, Q12_snd])
  have l := coord p x u m (by
    simp only [p,x,u,dF_ι_assoc,mulFst_fst, Category.assoc])
  have r := coord p y v y (by
    simp only [p,y,v,dF_ι_assoc,mulFst_snd, Category.assoc])
  have a := coord q x u x (by
    simp only [q,x,u,dG_ι_assoc,mulSnd_fst, Category.assoc])
  have b := coord q y v m (by
    simp only [q,y,v,dG_ι_assoc,mulSnd_snd, Category.assoc])
  have uv := rule.comp u
  have vw := rule.comp v
  have lhs := rule.comp p
  have rhs := rule.comp q
  rw [mid] at uv
  rw [l,r] at lhs
  rw [a,b] at rhs
  suffices NeronModelInfra.schemeHomOverComp p m = NeronModelInfra.schemeHomOverComp q m from
    congrArg Subtype.val this
  have : Smooth t := by unfold t; infer_instance
  apply genericFibreRestrict_injective_of_flat_of_isSeparated R K f t
  apply comp_e_injective (e := e)
  unfold MulRel at uv vw lhs rhs
  rw [lhs, rhs, uv, vw, LXK.mul_assoc]

end Assoc

end PartialMultiplication

end

end AbelianVarieties.NOSProofs.AssociativityRestriction

namespace AbelianVarieties.NOSProofs.TranslationEnlargement.Enlargement

open CategoryTheory AlgebraicGeometry

universe u

/-- Density tested on each topological fibre of a scheme map. -/
abbrev DenseAlong {X Z : Scheme.{u}} (f : X ⟶ Z) (S : Set X) :=
  ∀ z : Z, Dense ((Subtype.val : {x : X // f.base x = z} → X) ⁻¹' S)

end AbelianVarieties.NOSProofs.TranslationEnlargement.Enlargement

namespace NeronModelInfra

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open AbelianVarieties.NOSProofs.AssociativityRestriction.PartialMultiplication

open AbelianVarieties.NOSProofs.TranslationEnlargement.Enlargement (DenseAlong)

/-- Associativity whenever both iterated partial products are defined. -/
abbrev PartialMulAssoc {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (.of R))
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y) : Prop :=
  ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R))
    (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
    u.val ≫ U.ι ≫ pullback.snd y y = v.val ≫ U.ι ≫ pullback.fst y y →
    p.val ≫ U.ι ≫ pullback.fst y y = u.val ≫ m.val →
    p.val ≫ U.ι ≫ pullback.snd y y = v.val ≫ U.ι ≫ pullback.snd y y →
    q.val ≫ U.ι ≫ pullback.fst y y = u.val ≫ U.ι ≫ pullback.fst y y →
    q.val ≫ U.ι ≫ pullback.snd y y = v.val ≫ m.val → p.val ≫ m.val = q.val ≫ m.val

theorem
  exists_forall_dense_preimage_fibre_comp_eq_comp_of_forall_dense_preimage_fibre_of_relativeGroupLaw
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [Smooth f] [IsSeparated f] [QuasiCompact f]
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsIso e.val]
    (W : (pullback f f).Opens) (m : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) f)
    (hmK : (NeronModelInfra.schemeHomOverComp
        (genericFibreRestrict R K f (W.ι ≫ pullback.fst f f ≫ f) m) e).val =
      pullback.map (W.ι ≫ pullback.fst f f ≫ f) (specGenericFibreInclusion R K)
          (pullback.fst f f ≫ f) (specGenericFibreInclusion R K) W.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
        (LXK.mul (pullback.snd (pullback.fst f f ≫ f) (specGenericFibreInclusion R K))
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩) e)
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (pullback.fst f f ≫ f)
              ⟨pullback.snd f f, pullback.condition.symm⟩) e)).val)
    (hΦ : IsOpenImmersion (firstMultiplicationChart f W m))
    (hΨ : IsOpenImmersion (secondMultiplicationChart f W m))
    (X' : X.Opens) (U : (pullback f f).Opens) (hUW : U ≤ W)
    (hU₁ : ∀ q : ↑(pullback f f), (pullback.fst f f ≫ f).base q ≠ IsLocalRing.closedPoint R → q ∈ U)
    (hU₂ : ∀ (q : ↑(pullback f f)) (hq : q ∈ U), (pullback.fst f f) q ∈ X' ∧
      (pullback.snd f f) q ∈ X' ∧ m.val ⟨q, hUW hq⟩ ∈ X')
    (hU₃ : ∀ x : X, x ∈ X' →
      Dense ((Subtype.val : {q // (pullback.fst f f) q = x} → ↑(pullback f f)) ⁻¹' U) ∧
      Dense ((Subtype.val : {q // (pullback.snd f f) q = x} → ↑(pullback f f)) ⁻¹' U) ∧
      Dense ((Subtype.val : {q // (pullback.fst f f) q = x} → ↑(pullback f f)) ⁻¹'
        (firstMultiplicationChart f W m '' {w | W.ι w ∈ U})) ∧
      Dense ((Subtype.val : {q // (pullback.snd f f) q = x} → ↑(pullback f f)) ⁻¹'
        (firstMultiplicationChart f W m '' {w | W.ι w ∈ U})) ∧
      Dense ((Subtype.val : {q // (pullback.fst f f) q = x} → ↑(pullback f f)) ⁻¹'
        (secondMultiplicationChart f W m '' {w | W.ι w ∈ U})) ∧
      Dense ((Subtype.val : {q // (pullback.snd f f) q = x} → ↑(pullback f f)) ⁻¹'
        (secondMultiplicationChart f W m '' {w | W.ι w ∈ U}))) :
    ∃ (UY : (pullback (X'.ι ≫ f) (X'.ι ≫ f)).Opens)
      (mY : SchemeHomOver (UY.ι ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) ≫ (X'.ι ≫ f)) (X'.ι ≫ f)),
      DenseAlong (pullback.fst (X'.ι ≫ f) (X'.ι ≫ f)) UY ∧
      DenseAlong (pullback.snd (X'.ι ≫ f) (X'.ι ≫ f)) UY ∧
      IsOpenImmersion (firstMultiplicationChart (X'.ι ≫ f) UY mY) ∧
      DenseAlong (pullback.fst (X'.ι ≫ f) (X'.ι ≫ f))
        (Set.range (firstMultiplicationChart (X'.ι ≫ f) UY mY)) ∧
      DenseAlong (pullback.snd (X'.ι ≫ f) (X'.ι ≫ f))
        (Set.range (firstMultiplicationChart (X'.ι ≫ f) UY mY)) ∧
      IsOpenImmersion (secondMultiplicationChart (X'.ι ≫ f) UY mY) ∧
      DenseAlong (pullback.fst (X'.ι ≫ f) (X'.ι ≫ f))
        (Set.range (secondMultiplicationChart (X'.ι ≫ f) UY mY)) ∧
      DenseAlong (pullback.snd (X'.ι ≫ f) (X'.ι ≫ f))
        (Set.range (secondMultiplicationChart (X'.ι ≫ f) UY mY)) ∧
      PartialMulAssoc (X'.ι ≫ f) UY mY ∧
      (∀ q : ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f)),
        (pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) ≫ (X'.ι ≫ f)).base q ≠ IsLocalRing.closedPoint R → q ∈
          UY) ∧
      (∀ {T : Scheme.{u}} (w : T ⟶ (U : Scheme.{u})) (a b : T ⟶ (X' : Scheme.{u})),
        a ≫ X'.ι = w ≫ U.ι ≫ pullback.fst f f → b ≫ X'.ι = w ≫ U.ι ≫ pullback.snd f f →
        ∃ v : T ⟶ (UY : Scheme.{u}),
          v ≫ UY.ι ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) = a ∧ v ≫ UY.ι ≫ pullback.snd (X'.ι ≫ f)
            (X'.ι ≫ f) = b ∧
          v ≫ mY.val ≫ X'.ι = w ≫ (pullback f f).homOfLE hUW ≫ m.val) := by
  let y := X'.ι ≫ f
  let j := pullback.map y y f f X'.ι X'.ι (𝟙 _) (Category.comp_id _) (Category.comp_id _)
  have : IsOpenImmersion j :=
    MorphismProperty.pullbackMap (P := @IsOpenImmersion) (f := y) (g := y) (f' := f) (g' := f)
      (i₁ := X'.ι) (i₂ := X'.ι) inferInstance inferInstance rfl rfl
  have jf : j ≫ pullback.fst f f = pullback.fst y y ≫ X'.ι := pullback.lift_fst _ _ _
  have js : j ≫ pullback.snd f f = pullback.snd y y ≫ X'.ι := pullback.lift_snd _ _ _
  -- Embed U into the smaller product using its two coordinates.
  let l := (pullback.fst f f).resLE X' U (fun q h => (hU₂ q h).1)
  let r := (pullback.snd f f).resLE X' U (fun q h => (hU₂ q h).2.1)
  have lx : l ≫ X'.ι = U.ι ≫ pullback.fst f f := Scheme.Hom.resLE_comp_ι _ _
  have rx : r ≫ X'.ι = U.ι ≫ pullback.snd f f := Scheme.Hom.resLE_comp_ι _ _
  let d := pullback.lift (f := y) (g := y) l r (by
    unfold y
    rw [reassoc_of% lx, reassoc_of% rx, pullback.condition])
  have dj : d ≫ j = U.ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, jf, pullback.lift_fst_assoc, lx]
    · rw [Category.assoc, js, pullback.lift_snd_assoc, rx]
  have : IsOpenImmersion (d ≫ j) := by rw [dj]; infer_instance
  have : IsOpenImmersion d := IsOpenImmersion.of_comp _ j
  let D := d.opensRange
  let k := (pullback f f).homOfLE hUW
  let i := d.isoOpensRange.inv ≫ k
  have iw : i ≫ W.ι = D.ι ≫ j := by
    unfold i k D
    rw [Category.assoc, Scheme.homOfLE_ι, ← dj, Scheme.Hom.isoOpensRange_inv_comp_assoc]
  have left : i ≫ W.ι ≫ pullback.fst f f = D.ι ≫ pullback.fst y y ≫ X'.ι := by
    rw [reassoc_of% iw, jf]
  have right : i ≫ W.ι ≫ pullback.snd f f = D.ι ≫ pullback.snd y y ≫ X'.ι := by
    rw [reassoc_of% iw, js]
  have into : Set.range (i ≫ m.val) ⊆ Set.range X'.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    let u := d.isoOpensRange.inv z
    change m.val ((pullback f f).homOfLE hUW ⟨u.val, u.property⟩) ∈ X'
    rw [Scheme.homOfLE_apply']
    exact (hU₂ u.val u.property).2.2
  let n := IsOpenImmersion.lift X'.ι (i ≫ m.val) into
  have out : n ≫ X'.ι = i ≫ m.val := IsOpenImmersion.lift_fac _ _ _
  let M : SchemeHomOver (D.ι ≫ pullback.fst y y ≫ y) y :=
    ⟨n, by unfold y; rw [reassoc_of% out, m.property, reassoc_of% left]⟩
  let α := firstMultiplicationChart f W m
  let β := secondMultiplicationChart f W m
  let a := firstMultiplicationChart y D M
  let b := secondMultiplicationChart y D M
  have aj : a ≫ j = i ≫ α := by
    apply pullback.hom_ext
    · rw [Category.assoc, jf, pullback.lift_fst_assoc, Category.assoc, Category.assoc,
        pullback.lift_fst, left]
    · rw [Category.assoc, js, pullback.lift_snd_assoc, Category.assoc, pullback.lift_snd]
      exact out
  have bj : b ≫ j = i ≫ β := by
    apply pullback.hom_ext
    · rw [Category.assoc, jf, pullback.lift_fst_assoc, Category.assoc, pullback.lift_fst]
      exact out
    · rw [Category.assoc, js, pullback.lift_snd_assoc, Category.assoc, Category.assoc,
        pullback.lift_snd, right]
  have chart (c : (D : Scheme.{u}) ⟶ pullback y y) (z : (W : Scheme.{u}) ⟶ pullback f f)
      (comm : c ≫ j = i ≫ z) (op : IsOpenImmersion z) : IsOpenImmersion c := by
    have : IsOpenImmersion (c ≫ j) := by rw [comm]; infer_instance
    exact IsOpenImmersion.of_comp _ j
  have cover : j '' (D : Set ↑(pullback y y)) = (U : Set ↑(pullback f f)) := by
    change j '' Set.range d = _
    rw [← range_comp_base, dj, Scheme.Opens.range_ι]
  have range : Set.range i = {w | W.ι w ∈ U} := by
    have h : W.ι '' Set.range i = (U : Set ↑(pullback f f)) := by
      rw [← range_comp_base, iw, range_comp_base, Scheme.Opens.range_ι, cover]
    exact (Set.preimage_image_eq (Set.range i) W.ι.isOpenEmbedding.injective).symm.trans
      (congrArg (fun S => W.ι ⁻¹' S) h)
  have image (c : (D : Scheme.{u}) ⟶ pullback y y) (z : (W : Scheme.{u}) ⟶ pullback f f)
      (comm : c ≫ j = i ≫ z) : j '' Set.range c = z '' {w | W.ι w ∈ U} := by
    rw [← range_comp_base, comm, range_comp_base, range]
  refine ⟨D, M, fun x => restrictDensity j X'.ι _ _ jf cover x (hU₃ x.val x.property).1,
    fun x => restrictDensity j X'.ι _ _ js cover x (hU₃ x.val x.property).2.1,
    chart a α aj hΦ, fun x => restrictDensity j X'.ι _ _ jf (image a α aj) x
      (hU₃ x.val x.property).2.2.1,
    fun x => restrictDensity j X'.ι _ _ js (image a α aj) x (hU₃ x.val x.property).2.2.2.1,
    chart b β bj hΨ, fun x => restrictDensity j X'.ι _ _ jf (image b β bj) x
      (hU₃ x.val x.property).2.2.2.2.1,
    fun x => restrictDensity j X'.ι _ _ js (image b β bj) x (hU₃ x.val x.property).2.2.2.2.2,
    ?_, ?_, ?_⟩
  · intro T t u v p q mid h₁ h₂ h₃ h₄
    let push (z : SchemeHomOver t (D.ι ≫ pullback.fst y y ≫ y)) :
        SchemeHomOver t (W.ι ≫ pullback.fst f f ≫ f) :=
      ⟨z.val ≫ i, by rw [Category.assoc, reassoc_of% left]; exact z.property⟩
    have assoc := assoc_of_FF_eq_GG f W m (genericAssoc K LXK f e W m hmK) t
      (push u) (push v) (push p) (push q)
    simp only [push, Category.assoc, left, right, ← out] at assoc
    rw [← cancel_mono X'.ι, Category.assoc, Category.assoc]
    exact assoc (by rw [reassoc_of% mid]) (by rw [reassoc_of% h₁]) (by rw [reassoc_of% h₂])
      (by rw [reassoc_of% h₃]) (by rw [reassoc_of% h₄])
  · intro q hq
    change q ∈ (D : Set ↑(pullback y y))
    rw [← Set.preimage_image_eq (D : Set ↑(pullback y y)) j.isOpenEmbedding.injective, cover]
    exact hU₁ (j q) (by
      change (j ≫ pullback.fst f f ≫ f) q ≠ _
      rw [reassoc_of% jf]
      exact hq)
  · intro T w a b ha hb
    refine ⟨w ≫ d.isoOpensRange.hom, ?_, ?_, ?_⟩
    · rw [← cancel_mono X'.ι, Category.assoc, Category.assoc, Category.assoc, ← jf,
        Scheme.Hom.isoOpensRange_hom_ι_assoc,
        reassoc_of% dj, ha]
    · rw [← cancel_mono X'.ι, Category.assoc, Category.assoc, Category.assoc, ← js,
        Scheme.Hom.isoOpensRange_hom_ι_assoc,
        reassoc_of% dj, hb]
    · change (w ≫ d.isoOpensRange.hom) ≫ n ≫ X'.ι = _
      rw [out]
      unfold i
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]

end NeronModelInfra
end

section


namespace AbelianVarieties.NOSProofs.DensityBaseChange


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace FibreDensity

theorem dense_fibre_iff {P Y : Scheme.{u}} (f : P ⟶ Y) (x : Y) (S : Set P) :
    Dense ((Subtype.val : {p : P // f p = x} → P) ⁻¹' S) ↔ Dense ((f.fiberι x) ⁻¹' S) := by
  refine ⟨fun h => h.preimage (f.fiberHomeo x).isOpenMap, fun h => ?_⟩
  apply (h.preimage (f.fiberHomeo x).symm.isOpenMap).mono
  intro z hz
  change f.fiberι x ((f.fiberHomeo x).symm z) ∈ S at hz
  rw [f.fiberι_fiberHomeo_symm] at hz
  exact hz

theorem dense_preimage_of_isPullback {P Y W T : Scheme.{u}} (f : P ⟶ Y) (x : Y)
    (k : T ⟶ Spec (Y.residueField x)) (g : T ⟶ Y) (hgk : g = k ≫ Y.fromSpecResidueField x)
    {lam : W ⟶ P} {q : W ⟶ T} (sq : IsPullback q lam g f)
    (S : Set P) (hS : Dense ((Subtype.val : {p : P // f p = x} → P) ⁻¹' S)) :
    Dense (lam ⁻¹' S) := by
  subst g
  -- The iterated pullback is an open base change over a field.
  let e := pullbackLeftPullbackSndIso f (Y.fromSpecResidueField x) k
  let r := pullback.fst (f.fiberToSpecResidueField x) k
  have factor : lam = sq.flip.isoPullback.hom ≫ e.inv ≫ r ≫ f.fiberι x := by
    have hr : r ≫ f.fiberι x = e.hom ≫ pullback.fst f (k ≫ Y.fromSpecResidueField x) :=
      (pullbackLeftPullbackSndIso_hom_fst _ _ _).symm
    erw [hr, Iso.inv_hom_id_assoc, sq.flip.isoPullback_hom_fst]
  rw [factor]
  exact ((((dense_fibre_iff f x S).mp hS).preimage r.isOpenMap).preimage
    e.inv.isOpenMap).preimage sq.flip.isoPullback.hom.isOpenMap

theorem dense_fibre_of_isPullback {X X' Z Z' : Scheme.{u}} (f : X ⟶ Z) (f' : X' ⟶ Z') (c : X' ⟶ X)
    (p : Z' ⟶ Z)
    (h : IsPullback c f' f p) (x' : Z') (S : Set X)
    (hS : Dense ((Subtype.val : {q : X // f q = p x'} → X) ⁻¹' S)) :
    Dense ((Subtype.val : {q : X' // f' q = x'} → X') ⁻¹' (c ⁻¹' S)) := by
  obtain ⟨u, op, hbase⟩ : ∃ u : f'.fiber x' ⟶ f.fiber (p x'), UniversallyOpen u ∧
      u ≫ f.fiberι (p x') = f'.fiberι x' ≫ c :=
    ⟨_, MorphismProperty.of_isPullback (P := @UniversallyOpen)
      (isPullback_fiberToSpecResidueField_of_isPullback h x').flip inferInstance,
      pullback.lift_fst _ _ _⟩
  apply (dense_fibre_iff _ _ _).mpr
  change Dense ((f'.fiberι x' ≫ c) ⁻¹' S)
  rw [← hbase]
  exact ((dense_fibre_iff _ _ _).mp hS).preimage u.isOpenMap

/-- Base changing both inputs leaves each projection cartesian. Apply this
once to each ordering of the coordinates. -/
theorem coordinateSquare {B B' X X' Z Z' : Scheme.{u}}
    {p : X' ⟶ X} {f : X ⟶ B} {f' : X' ⟶ B'} {g : B' ⟶ B}
    (base : IsPullback p f' f g) {a b : Z ⟶ X} {a' b' : Z' ⟶ X'}
    (prod : IsPullback a b f f) (prod' : IsPullback a' b' f' f')
    {c : Z' ⟶ Z} (ha : c ≫ a = a' ≫ p) (hb : c ≫ b = b' ≫ p) :
    IsPullback c b' b p := by
  refine IsPullback.of_right ?_ hb prod
  rw [ha, base.w]
  exact prod'.paste_horiz base

end FibreDensity

end AbelianVarieties.NOSProofs.DensityBaseChange

namespace NeronModelInfra

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open AbelianVarieties.NOSProofs.DensityBaseChange

/-- An open relative chart containing every nonspecial point is an
isomorphism after passage to the generic fibre. -/
theorem isIso_genericFibreRestrict_of_covers_generic
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X Y : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}
    (j : SchemeHomOver f g) [IsOpenImmersion j.val]
    (cover : ∀ y : Y, g y ≠ IsLocalRing.closedPoint R → y ∈ Set.range j.val) :
    IsIso (genericFibreRestrict R K g f j).val := by
  let η := specGenericFibreInclusion R K
  have sq : IsPullback (genericFibreRestrict R K g f j).val
      (pullback.fst f η) (pullback.fst g η) j.val := by
    refine IsPullback.of_right ?_ (genericFibreRestrict_coe_comp_fst R K g f j)
      (IsPullback.of_hasPullback g η).flip
    rw [genericFibreRestrict_coe_comp_snd, j.property]
    exact (IsPullback.of_hasPullback f η).flip
  rw [isIso_iff_isOpenImmersion_and_surjective]
  refine ⟨MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance, ⟨?_⟩⟩
  rw [← Set.range_eq_univ, Stacks.Hilbert.DoubledLine.range_fst_of_isPullback sq,
    Set.eq_univ_iff_forall]
  intro q
  apply cover
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  open AbelianVarieties.NOSProofs.AssociativityRestriction.PartialMultiplication in
    exact specGenericFibreInclusion_ne_closedPoint R K _

theorem exists_lift_forall_dense_preimage_fibre_of_isPullback_of_forall_dense_preimage_fibre
    {R : Type u} [CommRing R] {R' : Type u} [CommRing R']
    (g : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hU₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hΦ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.val
            ((Category.assoc _ _ _).trans m.property.symm)))
    (hΦ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.val
            ((Category.assoc _ _ _).trans m.property.symm)).base)))
    (hΦ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.val
            ((Category.assoc _ _ _).trans m.property.symm)).base)))
    (hΨ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) m.val (U.ι ≫ pullback.snd y y)
            (m.property.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.val (U.ι ≫ pullback.snd y y)
            (m.property.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hΨ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.val (U.ι ≫ pullback.snd y y)
            (m.property.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.val ≫ U.ι ≫ pullback.snd y y = v.val ≫ U.ι ≫ pullback.fst y y →
      p.val ≫ U.ι ≫ pullback.fst y y = u.val ≫ m.val → p.val ≫ U.ι ≫ pullback.snd y y =
        v.val ≫ U.ι ≫
        pullback.snd y y →
      q.val ≫ U.ι ≫ pullback.fst y y = u.val ≫ U.ι ≫ pullback.fst y y →
        q.val ≫ U.ι ≫ pullback.snd y y =
        v.val ≫ m.val →
      p.val ≫ m.val = q.val ≫ m.val)
    {Y' : Scheme.{u}} (y' : Y' ⟶ Spec (CommRingCat.of R')) (p : Y' ⟶ Y) (hp : IsPullback p y' y g)
    (c : pullback y' y' ⟶ pullback y y)
    (hc₁ : c ≫ pullback.fst y y = pullback.fst y' y' ≫ p) (hc₂ : c ≫ pullback.snd y y = pullback.snd
      y' y' ≫ p) :
    ∃ m' : SchemeHomOver ((c ⁻¹ᵁ U).ι ≫ pullback.fst y' y' ≫ y') y',
      m'.val ≫ p = c.resLE U (c ⁻¹ᵁ U) le_rfl ≫ m.val ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          ((c ⁻¹ᵁ U) : Set ↑(pullback y' y')))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          ((c ⁻¹ᵁ U) : Set ↑(pullback y' y')))) ∧
      IsOpenImmersion
          (pullback.lift (f := y') (g := y') ((c ⁻¹ᵁ U).ι ≫ pullback.fst y' y') m'.val
            ((Category.assoc _ _ _).trans m'.property.symm)) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') ((c ⁻¹ᵁ U).ι ≫ pullback.fst y' y') m'.val
            ((Category.assoc _ _ _).trans m'.property.symm)).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') ((c ⁻¹ᵁ U).ι ≫ pullback.fst y' y') m'.val
            ((Category.assoc _ _ _).trans m'.property.symm)).base))) ∧
      IsOpenImmersion
          (pullback.lift (f := y') (g := y') m'.val ((c ⁻¹ᵁ U).ι ≫ pullback.snd y' y')
            (m'.property.trans (by rw [Category.assoc, pullback.condition]))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') m'.val ((c ⁻¹ᵁ U).ι ≫ pullback.snd y' y')
            (m'.property.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') m'.val ((c ⁻¹ᵁ U).ι ≫ pullback.snd y' y')
            (m'.property.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R'))
          (u v p q : SchemeHomOver t ((c ⁻¹ᵁ U).ι ≫ pullback.fst y' y' ≫ y')),
        u.val ≫ (c ⁻¹ᵁ U).ι ≫ pullback.snd y' y' = v.val ≫ (c ⁻¹ᵁ U).ι ≫ pullback.fst y' y' →
        p.val ≫ (c ⁻¹ᵁ U).ι ≫ pullback.fst y' y' = u.val ≫ m'.val →
        p.val ≫ (c ⁻¹ᵁ U).ι ≫ pullback.snd y' y' = v.val ≫ (c ⁻¹ᵁ U).ι ≫ pullback.snd y' y' →
        q.val ≫ (c ⁻¹ᵁ U).ι ≫ pullback.fst y' y' = u.val ≫ (c ⁻¹ᵁ U).ι ≫ pullback.fst y' y' →
        q.val ≫ (c ⁻¹ᵁ U).ι ≫ pullback.snd y' y' = v.val ≫ m'.val →
        p.val ≫ m'.val = q.val ≫ m'.val) := by
  let V := c ⁻¹ᵁ U
  let j := c.resLE U V le_rfl
  have coord {r : pullback y y ⟶ Y} {s : pullback y' y' ⟶ Y'}
      (eq : c ≫ r = s ≫ p) : j ≫ U.ι ≫ r = V.ι ≫ s ≫ p := by
    rw [← Category.assoc, show j ≫ U.ι = V.ι ≫ c from Scheme.Hom.resLE_comp_ι _ _,
      Category.assoc, eq]
  have hA := coord hc₁
  have hB := coord hc₂
  obtain ⟨m', hm'p⟩ : ∃ n : SchemeHomOver (V.ι ≫ pullback.fst y' y' ≫ y') y',
      n.val ≫ p = j ≫ m.val := by
    have eq : (j ≫ m.val) ≫ y = (V.ι ≫ pullback.fst y' y' ≫ y') ≫ g := by
      rw [Category.assoc, m.property, reassoc_of% hA, hp.w, Category.assoc, Category.assoc]
    exact ⟨⟨hp.lift _ _ eq, hp.lift_snd _ _ _⟩, hp.lift_fst _ _ _⟩
  have sq₂ := FibreDensity.coordinateSquare hp (IsPullback.of_hasPullback y y)
    (IsPullback.of_hasPullback y' y') hc₁ hc₂
  have sq₁ := FibreDensity.coordinateSquare hp (IsPullback.of_hasPullback y y).flip
    (IsPullback.of_hasPullback y' y').flip hc₂ hc₁
  have presq : IsPullback V.ι j c U.ι := by
    dsimp only [j, V]
    rw [Scheme.Hom.resLE_eq_morphismRestrict]
    exact (isPullback_morphismRestrict c U).flip
  -- The two charts fix different projections. Pasting along that
  -- projection proves the same cartesian criterion for both.
  have cartesian (r : pullback y y ⟶ Y) (r' : pullback y' y' ⟶ Y')
      (base : IsPullback c r' r p)
      (a : (U : Scheme.{u}) ⟶ pullback y y)
      (b : (c ⁻¹ᵁ U : Scheme.{u}) ⟶ pullback y' y')
      (fixed : a ≫ r = U.ι ≫ r) (fixed' : b ≫ r' = (c ⁻¹ᵁ U).ι ≫ r')
      (comm : b ≫ c = c.resLE U (c ⁻¹ᵁ U) le_rfl ≫ a) :
      IsPullback b (c.resLE U (c ⁻¹ᵁ U) le_rfl) c a := by
    refine IsPullback.of_right (h₁₂ := r') (v₁₃ := p) (h₂₂ := r) ?_ comm base.flip
    rw [fixed, fixed']
    exact presq.paste_horiz base.flip
  have forward := cartesian _ _ sq₁ (firstMultiplicationChart y U m)
    (firstMultiplicationChart y' (c ⁻¹ᵁ U) m') (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _)
      (by
      apply pullback.hom_ext
      · simp only [firstMultiplicationChart, pairOverBase, Category.assoc, hc₁, pullback.lift_fst,
          pullback.lift_fst_assoc]
        exact hA.symm
      · simp only [firstMultiplicationChart, pairOverBase, Category.assoc, hc₂, pullback.lift_snd,
          pullback.lift_snd_assoc]
        exact hm'p)
  have backward := cartesian _ _ sq₂ (secondMultiplicationChart y U m)
    (secondMultiplicationChart y' (c ⁻¹ᵁ U) m') (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _)
      (by
      apply pullback.hom_ext
      · simp only [secondMultiplicationChart, pairOverBase, Category.assoc, hc₁, pullback.lift_fst,
          pullback.lift_fst_assoc]
        exact hm'p
      · simp only [secondMultiplicationChart, pairOverBase, Category.assoc, hc₂, pullback.lift_snd,
          pullback.lift_snd_assoc]
        exact hB.symm)
  have transfer {a : (U : Scheme.{u}) ⟶ pullback y y}
      {b : (c ⁻¹ᵁ U : Scheme.{u}) ⟶ pullback y' y'}
      (sq : IsPullback b (c.resLE U (c ⁻¹ᵁ U) le_rfl) c a)
      {r : pullback y y ⟶ Y} {r' : pullback y' y' ⟶ Y'} (base : IsPullback c r' r p)
      (dense : ∀ x : Y, Dense ((Subtype.val : {q // r q = x} → _) ⁻¹' Set.range a.base))
      (x : Y') : Dense ((Subtype.val : {q // r' q = x} → _) ⁻¹' Set.range b.base) := by
    rw [Stacks.Hilbert.DoubledLine.range_fst_of_isPullback sq]
    exact FibreDensity.dense_fibre_of_isPullback _ _ c p base x _ (dense (p x))
  refine ⟨m', hm'p,
    fun x => FibreDensity.dense_fibre_of_isPullback _ _ c p sq₁ x _ (hU₁ (p x)),
    fun x => FibreDensity.dense_fibre_of_isPullback _ _ c p sq₂ x _ (hU₂ (p x)),
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) forward.flip hΦ,
    transfer forward sq₁ hΦ₁, transfer forward sq₂ hΦ₂,
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) backward.flip hΨ,
    transfer backward sq₁ hΨ₁, transfer backward sq₂ hΨ₂, ?_⟩
  intro T t u v l r middle left leftEnd rightStart right
  let down (w : SchemeHomOver t ((c ⁻¹ᵁ U).ι ≫ pullback.fst y' y' ≫ y')) :
      SchemeHomOver (t ≫ g) (U.ι ≫ pullback.fst y y ≫ y) :=
    ⟨w.val ≫ j, by
      have base := congrArg (· ≫ g) w.property
      simp only [Category.assoc] at base
      rw [Category.assoc, reassoc_of% hA, hp.w]
      exact base⟩
  have proj : m'.val ≫ p = j ≫ m.val := hm'p
  have law : (down l).val ≫ m.val = (down r).val ≫ m.val := by
    apply hassoc (t ≫ g) (down u) (down v) (down l) (down r)
    · simpa only [down, Category.assoc, hA, hB] using congrArg (· ≫ p) middle
    · simpa only [down, Category.assoc, hA, proj] using congrArg (· ≫ p) left
    · simpa only [down, Category.assoc, hB] using congrArg (· ≫ p) leftEnd
    · simpa only [down, Category.assoc, hA] using congrArg (· ≫ p) rightStart
    · simpa only [down, Category.assoc, hB, proj] using congrArg (· ≫ p) right
  apply hp.hom_ext
  · simpa only [down, Category.assoc, proj] using law
  · rw [Category.assoc, Category.assoc, m'.property, l.property, r.property]

end NeronModelInfra
end

section


namespace AbelianVarieties.NOSProofs.GraphClosureRigidity.GraphClosure

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open AbelianVarieties.NOSProofs.DensityBaseChange.FibreDensity

universe u

noncomputable section

theorem dense_of_forall_dense_fibre {X Y : Type*} [TopologicalSpace X] (p : X → Y) (S : Set X)
    (h : ∀ y : Y, Dense ((Subtype.val : {x : X // p x = y} → X) ⁻¹' S)) : Dense S := by
  intro x
  let i : {z // p z = p x} → X := Subtype.val
  apply closure_mono (Set.image_preimage_subset i S)
  exact image_closure_subset_closure_image continuous_subtypeVal ⟨⟨x,rfl⟩, h _ _, rfl⟩

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
variable (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)

/-- The reduced closed subscheme generated by the graph. -/
abbrev Gc : Scheme.{u} := (Scheme.IdealSheafData.vanishingIdeal
  (⟨closure (Set.range (multiplicationGraph y U m)), isClosed_closure⟩ :
    TopologicalSpace.Closeds (tripleFiberProduct y))).subscheme

/-- The inclusion of the graph closure into the triple fibre product. -/
abbrev γc : Gc y U m ⟶ tripleFiberProduct y := (Scheme.IdealSheafData.vanishingIdeal
  (⟨closure (Set.range (multiplicationGraph y U m)), isClosed_closure⟩ :
    TopologicalSpace.Closeds (tripleFiberProduct y))).subschemeι

theorem range_γc : Set.range (γc y U m).base =
    closure (Set.range (multiplicationGraph y U m).base) :=
  Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _

theorem exists_comp_γc_eq {T : Scheme.{u}} [IsReduced T] (g : T ⟶ tripleFiberProduct y)
    (hg : Set.range g.base ⊆ closure (Set.range (multiplicationGraph y U m).base)) :
    ∃ g₁ : T ⟶ Gc y U m, g₁ ≫ γc y U m = g := by
  rw [← range_γc] at hg
  unfold γc at hg ⊢
  apply (Scheme.IdealSheafData.exists_lift_subschemeι_iff_range_subset_support _ g).mpr
  rw [Scheme.IdealSheafData.range_subschemeι] at hg
  exact hg

variable {y U m} in
theorem denseRange_g0 (g₀ : (U : Scheme.{u}) ⟶ Gc y U m)
    (hg₀ : g₀ ≫ γc y U m = multiplicationGraph y U m) :
    DenseRange g₀.base := by
  intro z
  rw [(γc y U m).isClosedEmbedding.isInducing.closure_eq_preimage_closure_image,
    Set.mem_preimage, ← Set.range_comp]
  change γc y U m z ∈ closure (Set.range (g₀ ≫ γc y U m))
  rw [hg₀, ← range_γc]
  exact ⟨z,rfl⟩

private abbrev X := firstSecondProjection y ≫ pullback.fst y y
private abbrev B := firstSecondProjection y ≫ pullback.snd y y
private abbrev C := pullback.snd (pullback.fst y y ≫ y) y

private theorem xy : X y ≫ y = C y ≫ y :=
  (Category.assoc _ _ _).trans pullback.condition

private theorem byBase : B y ≫ y = C y ≫ y := by
  unfold B
  rw [Category.assoc, ← pullback.condition (f := y) (g := y)]
  exact pullback.condition

/-- A test records (b,w), (c,w), (a,bw). The last two entries must
have the same product, even at boundary points of the graph. -/
private structure Test {T : Scheme.{u}} (a b c w : T ⟶ Y) where
  v : T ⟶ U
  p : T ⟶ U
  q : T ⟶ U
  v₁ : v ≫ U.ι ≫ pullback.fst y y = b
  v₂ : v ≫ U.ι ≫ pullback.snd y y = w
  p₁ : p ≫ U.ι ≫ pullback.fst y y = c
  p₂ : p ≫ U.ι ≫ pullback.snd y y = w
  q₁ : q ≫ U.ι ≫ pullback.fst y y = a
  q₂ : q ≫ U.ι ≫ pullback.snd y y = v ≫ m.val

private def Test.map {T D : Scheme.{u}} {a b c w : T ⟶ Y}
    (t : Test y U m a b c w) (k : D ⟶ T) :
    Test y U m (k ≫ a) (k ≫ b) (k ≫ c) (k ≫ w) :=
  ⟨k ≫ t.v, k ≫ t.p, k ≫ t.q, by rw [Category.assoc, t.v₁], by rw [Category.assoc, t.v₂],
    by rw [Category.assoc, t.p₁], by rw [Category.assoc, t.p₂], by rw [Category.assoc, t.q₁],
    by rw [Category.assoc, t.q₂, Category.assoc]⟩

/-- On a smooth test family, the graph is dense after base change. -/
private theorem extend [IsNoetherianRing R] [IsDomain R] [Smooth y] [IsSeparated y]
    (assoc : PartialMulAssoc y U m) {D : Scheme.{u}} (r : D ⟶ Gc y U m) [Smooth r] (w : D ⟶ Y)
    (t : Test y U m (r ≫ γc y U m ≫ X y) (r ≫ γc y U m ≫ B y) (r ≫ γc y U m ≫ C y) w) :
    t.p ≫ m.val = t.q ≫ m.val := by
  have : IsLocallyNoetherian (Gc y U m) :=
    LocallyOfFiniteType.isLocallyNoetherian (γc y U m ≫ C y ≫ y)
  have : IsReduced D := isReduced_of_smooth_of_isReduced r
  have : IsReduced (U : Scheme.{u}) :=
    isReduced_of_smooth_of_isReduced (U.ι ≫ pullback.fst y y ≫ y)
  obtain ⟨d,hd⟩ := exists_comp_γc_eq y U m (multiplicationGraph y U m) subset_closure
  let k := pullback.fst r d
  let l := pullback.snd r d
  have : IsDominant k := by
    constructor
    unfold DenseRange k
    rw [Scheme.Pullback.range_fst]
    exact (denseRange_g0 d hd).preimage r.isOpenMap
  have base {a : D ⟶ U} {b : tripleFiberProduct y ⟶ Y}
      (eq : a ≫ U.ι ≫ pullback.fst y y = r ≫ γc y U m ≫ b) (hb : b ≫ y = C y ≫ y) :
      a ≫ U.ι ≫ pullback.fst y y ≫ y = r ≫ γc y U m ≫ C y ≫ y := by
    rw [← Category.assoc U.ι, ← Category.assoc a, eq, Category.assoc, Category.assoc, hb]
  have bp := base t.p₁ rfl
  have bq := base t.q₁ (xy y)
  have bv := base t.v₁ (byBase y)
  refine ext_of_isDominant_of_isSeparated y
    (by rw [Category.assoc, Category.assoc, m.property, bp, bq]) k ?_
  have graph : k ≫ r ≫ γc y U m = l ≫ multiplicationGraph y U m := by
    unfold k l
    rw [← hd, ← Category.assoc, ← Category.assoc, pullback.condition]
  let s := k ≫ r ≫ γc y U m ≫ C y ≫ y
  have bl : l ≫ U.ι ≫ pullback.fst y y ≫ y = s := by
    unfold s C
    rw [← Category.assoc r, ← Category.assoc k, graph, Category.assoc,
      pullback.lift_snd_assoc, m.property]
  rw [← Category.assoc, ← Category.assoc k t.q]
  refine assoc s ⟨l,bl⟩ ⟨k ≫ t.v, by rw [Category.assoc,bv]⟩
    ⟨k ≫ t.p, by rw [Category.assoc,bp]⟩ ⟨k ≫ t.q, by rw [Category.assoc,bq]⟩ ?_ ?_ ?_ ?_ ?_
  · change l ≫ U.ι ≫ pullback.snd y y = (k ≫ t.v) ≫ _
    rw [Category.assoc, t.v₁, ← Category.assoc r, ← Category.assoc k, graph]
    simp only [B, firstSecondProjection, multiplicationGraph, pairOverBase, Category.assoc,
      pullback.lift_fst_assoc]
  · change (k ≫ t.p) ≫ U.ι ≫ pullback.fst y y = l ≫ m.val
    rw [Category.assoc, t.p₁, ← Category.assoc r, ← Category.assoc k, graph, Category.assoc]
    exact congrArg (l ≫ ·) (pullback.lift_snd _ _ _)
  · change (k ≫ t.p) ≫ U.ι ≫ pullback.snd y y = (k ≫ t.v) ≫ U.ι ≫ pullback.snd y y
    rw [Category.assoc, Category.assoc, t.p₂, t.v₂]
  · change (k ≫ t.q) ≫ U.ι ≫ pullback.fst y y = l ≫ _
    rw [Category.assoc, t.q₁, ← Category.assoc r, ← Category.assoc k, graph]
    simp only [X, firstSecondProjection, multiplicationGraph, pairOverBase, Category.assoc,
      pullback.lift_fst_assoc]
  · change (k ≫ t.q) ≫ U.ι ≫ pullback.snd y y = (k ≫ t.v) ≫ m.val
    rw [Category.assoc, Category.assoc, t.q₂]

/-- The scheme of tests over the closure is smooth. Choose (b,w) first, then
pull back twice along the open immersion defining the multiplication domain. -/
private theorem evaluate [IsNoetherianRing R] [IsDomain R] [Smooth y] [IsSeparated y]
    (assoc : PartialMulAssoc y U m) {T : Scheme.{u}} (h : T ⟶ Gc y U m) (w : T ⟶ Y)
    (t : Test y U m (h ≫ γc y U m ≫ X y) (h ≫ γc y U m ≫ B y) (h ≫ γc y U m ≫ C y) w) :
    t.p ≫ m.val = t.q ≫ m.val := by
  let a := γc y U m ≫ X y
  let b := γc y U m ≫ B y
  let c := γc y U m ≫ C y
  let l := U.ι ≫ pullback.fst y y
  let r := pullback.fst b l
  let v := pullback.snd b l
  let u := v ≫ U.ι ≫ pullback.snd y y
  have same : r ≫ c ≫ y = v ≫ U.ι ≫ pullback.fst y y ≫ y := by
    have eq : r ≫ b = v ≫ l := pullback.condition
    have byc : b ≫ y = c ≫ y := by unfold b c; rw [Category.assoc, byBase, Category.assoc]
    rw [← byc, ← Category.assoc, eq, Category.assoc]
    unfold l
    rw [Category.assoc]
  let f := pullback.lift (f := y) (g := y) (r ≫ c) u (by
    unfold u
    rw [Category.assoc, same, Category.assoc, Category.assoc, pullback.condition])
  let g := pullback.lift (f := y) (g := y) (r ≫ a) (v ≫ m.val) (by
    have e : a ≫ y = c ≫ y := by unfold a c; rw [Category.assoc, xy, Category.assoc]
    rw [Category.assoc, e, same, Category.assoc, m.property])
  let i := pullback.fst f U.ι
  let j := pullback.fst (i ≫ g) U.ι
  let P := pullback.snd f U.ι
  let Q := pullback.snd (i ≫ g) U.ι
  have pU : P ≫ U.ι = i ≫ f := pullback.condition.symm
  have qU : Q ≫ U.ι = j ≫ i ≫ g := pullback.condition.symm
  let d := j ≫ i ≫ r
  have : Smooth d := by unfold d j i r l; infer_instance
  let universal : Test y U m (d ≫ a) (d ≫ b) (d ≫ c) (j ≫ i ≫ u) :=
    ⟨j ≫ i ≫ v, j ≫ P, Q, by
      have e : r ≫ b = v ≫ U.ι ≫ pullback.fst y y := pullback.condition
      simp only [d, Category.assoc, e], by simp only [Category.assoc, u], by
      rw [Category.assoc, reassoc_of% pU]
      simp only [d, Category.assoc, f, pullback.lift_fst], by
      rw [Category.assoc, reassoc_of% pU]
      simp only [f, pullback.lift_snd], by
      rw [reassoc_of% qU]
      simp only [d, Category.assoc, g, pullback.lift_fst], by
      rw [reassoc_of% qU]
      simp only [Category.assoc, g, pullback.lift_snd]⟩
  have law : (j ≫ P) ≫ m.val = Q ≫ m.val :=
    extend y U m assoc d (j ≫ i ≫ u) universal
  let k := pullback.lift (f := b) (g := l) h t.v t.v₁.symm
  have kf : k ≫ f = t.p ≫ U.ι := by
    apply pullback.hom_ext
    · simp only [f, k, r, c, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, t.p₁]
    · simp only [f, k, u, v, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, t.v₂, t.p₂]
  have kg : k ≫ g = t.q ≫ U.ι := by
    apply pullback.hom_ext
    · simp only [g, k, r, a, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, t.q₁]
    · simp only [g, k, v, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, t.q₂]
  let x := pullback.lift k t.p kf
  let z := pullback.lift (f := i ≫ g) (g := U.ι) x t.q (by
    rw [← Category.assoc, pullback.lift_fst, kg])
  have res := congrArg (z ≫ ·) law
  simpa only [z, x, j, P, Q, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    using res

variable {K : Type u} [Field K] (k : Spec (.of K) ⟶ Spec (.of R))

private abbrev pair (x : Spec (.of K) ⟶ Y) (hx : x ≫ y = k) :=
  pullback.lift (f := y) (g := y) (pullback.fst k y ≫ x) (pullback.snd k y)
    (by rw [Category.assoc, hx, pullback.condition])

private theorem fibreSquare (x : Spec (.of K) ⟶ Y) (hx : x ≫ y = k) :
    IsPullback (pair y k x hx) (pullback.fst k y) (pullback.fst y y) x := by
  refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback y y).flip
  rw [pullback.lift_snd, hx]
  exact (IsPullback.of_hasPullback k y).flip

/-- Right multiplication tests with a fixed triple form an open dense family
in the fibre over the given field. -/
private theorem manyTests (dense : ∀ z : Y,
    Dense ((Subtype.val : {q : ↑(pullback y y) // pullback.fst y y q = z} → _) ⁻¹'
      (U : Set ↑(pullback y y))))
    [IsOpenImmersion (firstMultiplicationChart y U m)]
    (a b c : Spec (.of K) ⟶ Y) (ha : a ≫ y = k) (hb : b ≫ y = k) (hc : c ≫ y = k) :
    ∃ (D : Scheme.{u}) (i : D ⟶ pullback k y), IsOpenImmersion i ∧ DenseRange i.base ∧
      Nonempty (Test y U m (i ≫ pullback.fst k y ≫ a) (i ≫ pullback.fst k y ≫ b)
        (i ≫ pullback.fst k y ≫ c) (i ≫ pullback.snd k y)) := by
  have large (x : Spec (.of K) ⟶ Y) (hx : x ≫ y = k) :
      Dense ((pair y k x hx) ⁻¹' (U : Set ↑(pullback y y))) :=
    dense_preimage_of_isPullback (pullback.fst y y) (x (IsLocalRing.closedPoint K))
      (Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo x))) x
      (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Y x).symm
      (fibreSquare y k x hx).flip _ (dense _)
  let B₀ := pair y k b hb
  let V := B₀ ⁻¹ᵁ U
  let v := B₀ ∣_ U
  have vz : v ≫ U.ι = V.ι ≫ B₀ := morphismRestrict_ι _ _
  have v₁ : v ≫ U.ι ≫ pullback.fst y y = V.ι ≫ pullback.fst k y ≫ b := by
    rw [reassoc_of% vz, pullback.lift_fst]
  let h := pullback.lift (f := k) (g := y) (V.ι ≫ pullback.fst k y) (v ≫ m.val) (by
    rw [Category.assoc, Category.assoc, m.property, reassoc_of% v₁, hb])
  have hv : h ≫ B₀ = v ≫ firstMultiplicationChart y U m := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
        Category.assoc, Category.assoc, pullback.lift_fst, v₁]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.assoc, pullback.lift_snd]
  have cart : IsPullback h v B₀ (firstMultiplicationChart y U m) := by
    refine IsPullback.of_right ?_ hv (fibreSquare y k b hb).flip
    rw [pullback.lift_fst, pullback.lift_fst]
    exact (isPullback_morphismRestrict B₀ U).flip.paste_horiz (fibreSquare y k b hb).flip
  have : IsOpenImmersion h := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    cart.flip inferInstance
  let f := V.ι ≫ pair y k c hc
  let g := h ≫ pair y k a ha
  let W := (f ⁻¹ᵁ U) ⊓ (g ⁻¹ᵁ U)
  have good : Dense (W : Set V.toScheme) :=
    ((large c hc).preimage V.ι.isOpenMap).inter_of_isOpen_right
      ((large a ha).preimage h.isOpenMap) (g ⁻¹ᵁ U).isOpen
  have d : DenseRange V.ι.base := by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact large b hb
  let lift (r : V.toScheme ⟶ pullback y y) (le : W ≤ r ⁻¹ᵁ U) :=
    V.toScheme.homOfLE le ≫ (r ∣_ U)
  have fac (r : V.toScheme ⟶ pullback y y) (le : W ≤ r ⁻¹ᵁ U) :
      lift r le ≫ U.ι = W.ι ≫ r := by
    unfold lift
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  refine ⟨W.toScheme, W.ι ≫ V.ι, inferInstance, ?_, ⟨W.ι ≫ v, lift f inf_le_left,
    lift g inf_le_right, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have dw : DenseRange W.ι.base := by rw [DenseRange, Scheme.Opens.range_ι]; exact good
    exact d.comp dw V.ι.continuous
  · rw [Category.assoc, v₁, Category.assoc]
  · rw [Category.assoc, reassoc_of% vz, pullback.lift_snd, Category.assoc]
  · rw [reassoc_of% fac]
    simp only [f, pair, Category.assoc, pullback.lift_fst]
  · rw [reassoc_of% fac]
    simp only [f, pair, Category.assoc, pullback.lift_snd]
  · rw [reassoc_of% fac]
    simp only [g, h, pair, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  · rw [reassoc_of% fac]
    simp only [g, h, pair, Category.assoc, pullback.lift_snd]

private theorem cancelTests [IsOpenImmersion (firstMultiplicationChart y U m)]
    [IsOpenImmersion (secondMultiplicationChart y U m)] {T : Scheme.{u}}
    {a b c a' b' c' w : T ⟶ Y}
    (s : Test y U m a b c w) (t : Test y U m a' b' c' w)
    (hs : s.p ≫ m.val = s.q ≫ m.val) (ht : t.p ≫ m.val = t.q ≫ m.val)
    (shared : (a = a' ∧ b = b') ∨ (a = a' ∧ c = c') ∨ (b = b' ∧ c = c')) :
    a = a' ∧ b = b' ∧ c = c' := by
  let F := U.ι ≫ pullback.fst y y
  let G := U.ι ≫ pullback.snd y y
  have cancel (u v : T ⟶ U) (prod : u ≫ m.val = v ≫ m.val)
      (same : u ≫ F = v ≫ F ∨ u ≫ G = v ≫ G) : u = v := by
    rcases same with h | h
    · rw [← cancel_mono (firstMultiplicationChart y U m)]
      apply pullback.hom_ext <;>
        simp only [firstMultiplicationChart, pairOverBase, Category.assoc, pullback.lift_fst,
          pullback.lift_snd, prod,
            show u ≫ U.ι ≫ pullback.fst y y = v ≫ U.ι ≫ pullback.fst y y from h]
    · rw [← cancel_mono (secondMultiplicationChart y U m)]
      apply pullback.hom_ext <;>
        simp only [secondMultiplicationChart, pairOverBase, Category.assoc, pullback.lift_fst,
          pullback.lift_snd, prod,
            show u ≫ U.ι ≫ pullback.snd y y = v ≫ U.ι ≫ pullback.snd y y from h]
  have samePair (u v : T ⟶ U) (x : u ≫ F = v ≫ F) (z : u ≫ G = v ≫ G) : u = v := by
    rw [← cancel_mono U.ι]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc]; exact x
    · rw [Category.assoc, Category.assoc]; exact z
  have va : b = b' → s.v = t.v := fun eq =>
    samePair _ _ (s.v₁.trans (eq.trans t.v₁.symm)) (s.v₂.trans t.v₂.symm)
  have q : s.q = t.q := by
    rcases shared with ⟨x,z⟩ | h
    · exact samePair _ _ (s.q₁.trans (x.trans t.q₁.symm))
        (by unfold G; rw [s.q₂, t.q₂, va z])
    have cc := h.elim And.right And.right
    have pp := samePair _ _ (s.p₁.trans (cc.trans t.p₁.symm)) (s.p₂.trans t.p₂.symm)
    apply cancel _ _ (by rw [← hs, ← ht, pp])
    rcases h with h|h
    · exact Or.inl (s.q₁.trans (h.1.trans t.q₁.symm))
    · exact Or.inr (by unfold G; rw [s.q₂,t.q₂,va h.1])
  have vv := cancel s.v t.v (by rw [← s.q₂, ← t.q₂, q]) (Or.inr (s.v₂.trans t.v₂.symm))
  have pp := cancel s.p t.p (by rw [hs,ht,q]) (Or.inr (s.p₂.trans t.p₂.symm))
  exact ⟨by rw [← s.q₁, ← t.q₁, q], by rw [← s.v₁, ← t.v₁, vv], by rw [← s.p₁, ← t.p₁, pp]⟩

end
end AbelianVarieties.NOSProofs.GraphClosureRigidity.GraphClosure

namespace NeronModelInfra

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open AbelianVarieties.NOSProofs.GraphClosureRigidity.GraphClosure

open AbelianVarieties.NOSProofs.TranslationEnlargement.Enlargement (DenseAlong)

theorem eq_of_comp_eq_of_range_subset_closure_range_lift_of_forall_dense_preimage_fibre
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    [Smooth y] [IsSeparated y]
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : DenseAlong (pullback.fst y y) U)
    (hΦ : IsOpenImmersion (firstMultiplicationChart y U m))
    (hΨ : IsOpenImmersion (secondMultiplicationChart y U m))
    (hassoc : PartialMulAssoc y U m)
    {K : Type u} [Field K] (g g' : Spec (CommRingCat.of K) ⟶ pullback (pullback.fst y y ≫ y) y)
    (hg : Set.range g.base ⊆
      closure (Set.range (pullback.lift (f := pullback.fst y y ≫ y) (g := y) U.ι m.val
        m.property.symm).base))
    (hg' : Set.range g'.base ⊆
      closure (Set.range (pullback.lift (f := pullback.fst y y ≫ y) (g := y) U.ι m.val
        m.property.symm).base)) :
    (g ≫ pullback.fst (pullback.fst y y ≫ y) y = g' ≫ pullback.fst (pullback.fst y y ≫ y) y → g =
      g') ∧
    (g ≫ pullback.lift (f := y) (g := y)
        (pullback.fst (pullback.fst y y ≫ y) y ≫ pullback.fst y y) (pullback.snd (pullback.fst y y ≫
          y) y)
        (by rw [Category.assoc]; exact pullback.condition) =
      g' ≫ pullback.lift (f := y) (g := y)
        (pullback.fst (pullback.fst y y ≫ y) y ≫ pullback.fst y y) (pullback.snd (pullback.fst y y ≫
          y) y)
        (by rw [Category.assoc]; exact pullback.condition) → g = g') ∧
    (g ≫ pullback.lift (f := y) (g := y)
        (pullback.fst (pullback.fst y y ≫ y) y ≫ pullback.snd y y) (pullback.snd (pullback.fst y y ≫
          y) y)
        (by rw [Category.assoc, ← pullback.condition (f := y) (g := y)]; exact pullback.condition) =
      g' ≫ pullback.lift (f := y) (g := y)
        (pullback.fst (pullback.fst y y ≫ y) y ≫ pullback.snd y y) (pullback.snd (pullback.fst y y ≫
          y) y)
        (by rw [Category.assoc, ← pullback.condition (f := y) (g := y)]; exact pullback.condition) →
          g = g') := by
  have : IsOpenImmersion (firstMultiplicationChart y U m) := hΦ
  have : IsOpenImmersion (secondMultiplicationChart y U m) := hΨ
  obtain ⟨l,hl⟩ := exists_comp_γc_eq y U m g hg
  obtain ⟨r,hr⟩ := exists_comp_γc_eq y U m g' hg'
  suffices rigid : ((g ≫ X y = g' ≫ X y ∧ g ≫ B y = g' ≫ B y) ∨
      (g ≫ X y = g' ≫ X y ∧ g ≫ C y = g' ≫ C y) ∨
      (g ≫ B y = g' ≫ B y ∧ g ≫ C y = g' ≫ C y)) → g = g' by
    refine ⟨fun e => rigid (.inl ?_), fun e => rigid (.inr (.inl ?_)),
      fun e => rigid (.inr (.inr ?_))⟩
    · unfold AbelianVarieties.NOSProofs.GraphClosureRigidity.GraphClosure.X B
        firstSecondProjection
      rw [← Category.assoc, ← Category.assoc g', e]
      exact ⟨rfl, by rw [← Category.assoc, ← Category.assoc g', e]⟩
    · have p := congrArg (· ≫ pullback.fst y y) e
      have q := congrArg (· ≫ pullback.snd y y) e
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd] at p q
      exact ⟨p,q⟩
    · have p := congrArg (· ≫ pullback.fst y y) e
      have q := congrArg (· ≫ pullback.snd y y) e
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd] at p q
      exact ⟨p,q⟩
  intro shared
  let k := g ≫ C y ≫ y
  have same : g' ≫ C y ≫ y = k := by
    rcases shared with ⟨eq,_⟩ | ⟨_,eq⟩ | ⟨_,eq⟩
    · unfold k
      rw [← xy, ← Category.assoc, ← Category.assoc g, eq]
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ y) eq.symm).trans (Category.assoc _ _ _))
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ y) eq.symm).trans (Category.assoc _ _ _))
  obtain ⟨D,i,oi,di,⟨s⟩⟩ := manyTests y U m k hU₁ (g ≫ X y) (g ≫ B y) (g ≫ C y)
    (by rw [Category.assoc, xy]) (by rw [Category.assoc, byBase])
    (Category.assoc _ _ _)
  obtain ⟨D',i',oi',di',⟨t⟩⟩ := manyTests y U m k hU₁ (g' ≫ X y) (g' ≫ B y) (g' ≫ C y)
    (by rw [Category.assoc, xy, same]) (by rw [Category.assoc, byBase, same])
    ((Category.assoc _ _ _).trans same)
  have : Nonempty ↥(Limits.pullback k y) :=
    ⟨pullback.lift (f := k) (g := y) (𝟙 _) (g ≫ C y)
      (by rw [Category.id_comp, Category.assoc]) (IsLocalRing.closedPoint K)⟩
  have : Nonempty D := by
    obtain ⟨_,x,_⟩ := (show Dense (Set.range i) from di).nonempty
    exact ⟨x⟩
  obtain ⟨x,hx⟩ := (di'.preimage i.isOpenMap).nonempty
  have hit : x ∈ Set.range (pullback.fst i i') := by rw [Scheme.Pullback.range_fst]; exact hx
  obtain ⟨p,_⟩ := hit
  let z := (pullback i i').fromSpecResidueField p
  let f := z ≫ pullback.fst i i'
  let f' := z ≫ pullback.snd i i'
  have joint : f' ≫ i' = f ≫ i := by
    unfold f f'
    rw [Category.assoc, Category.assoc, pullback.condition]
  let e := f ≫ i ≫ pullback.fst k y
  let w := f ≫ i ≫ pullback.snd k y
  have : Epi e := by
    obtain ⟨φ,hφ⟩ := Spec.map_surjective e
    rw [← hφ]
    exact Flat.epi_of_flat_of_surjective _
  let a : Test y U m (e ≫ g ≫ X y) (e ≫ g ≫ B y) (e ≫ g ≫ C y) w := by
    simpa only [e, w, Category.assoc] using Test.map y U m s f
  let b : Test y U m (e ≫ g' ≫ X y) (e ≫ g' ≫ B y) (e ≫ g' ≫ C y) w := by
    simpa only [e, w, Category.assoc, reassoc_of% joint] using Test.map y U m t f'
  have law (j : Spec (.of K) ⟶ Gc y U m) (u : Spec (.of K) ⟶ tripleFiberProduct y)
      (hj : j ≫ γc y U m = u)
      (d : Test y U m (e ≫ u ≫ X y) (e ≫ u ≫ B y) (e ≫ u ≫ C y) w) :
      d.p ≫ m.val = d.q ≫ m.val := by
    subst u
    revert d
    let lawFor (a b c : Spec ((Limits.pullback i i').residueField p) ⟶ Y) :=
      ∀ d : Test y U m a b c w, d.p ≫ m.val = d.q ≫ m.val
    change lawFor _ _ _
    rw [Category.assoc j, Category.assoc j, Category.assoc j,
      ← Category.assoc e j, ← Category.assoc e j, ← Category.assoc e j]
    exact evaluate y U m hassoc (e ≫ j) w
  have both := cancelTests y U m a b (law l g hl a) (law r g' hr b)
  have all := both (by
    rcases shared with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
    · exact .inl ⟨congrArg (e ≫ ·) h, congrArg (e ≫ ·) k⟩
    · exact .inr (.inl ⟨congrArg (e ≫ ·) h, congrArg (e ≫ ·) k⟩)
    · exact .inr (.inr ⟨congrArg (e ≫ ·) h, congrArg (e ≫ ·) k⟩))
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc]
      exact (cancel_epi e).mp all.1
    · rw [Category.assoc, Category.assoc]
      exact (cancel_epi e).mp all.2.1
  · exact (cancel_epi e).mp all.2.2

end NeronModelInfra
end
