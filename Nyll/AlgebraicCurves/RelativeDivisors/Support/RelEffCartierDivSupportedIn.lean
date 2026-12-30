/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Subfunctor.Basic
public import StacksFrontier.AlgebraicGeometry.Picard.HilbertFunctorSupportedInOpenRepresentable
public import Mathlib.Topology.Maps.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.RelEffCartierDivFunctor

/-! # Fibrewise tests for support of a relative divisor -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

variable {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} {r : ℕ}
    {T : Scheme.{u}} {g : T ⟶ S}

/-- The support points in the product lying above one point of T. -/
noncomputable def fibreSupport (D : RelEffCartierDiv f r g) (t : T) : Set ↥(pullback f g) :=
  (D.I.support : Set ↥(pullback f g)) ∩ pullback.snd f g ⁻¹' {t}

theorem finite_fibreSupport (D : RelEffCartierDiv f r g) (t : T) :
    (D.fibreSupport t).Finite := by
  have := D.isFinite
  have finite := (D.I.subschemeι ≫ pullback.snd f g).finite_preimage_singleton t
  have image := finite.image D.I.subschemeι
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp,
    Set.image_preimage_eq_range_inter, D.I.range_subschemeι] at image
  exact image

/-- The defining ideal has support inside the inverse image of the open. -/
def SupportedIn (D : RelEffCartierDiv f r g) (U : 𝒞.Opens) : Prop :=
  (D.I.support : Set ↥(pullback f g)) ⊆ pullback.fst f g ⁻¹' (U : Set 𝒞)

lemma supportedIn_iff (D : RelEffCartierDiv f r g) (U : 𝒞.Opens) :
    D.SupportedIn U ↔ ∀ x ∈ D.I.support, pullback.fst f g x ∈ U :=
  Iff.rfl

lemma SupportedIn.mono {D : RelEffCartierDiv f r g} {U U' : 𝒞.Opens}
    (h : D.SupportedIn U) (hUU' : U ≤ U') : D.SupportedIn U' :=
  Set.Subset.trans h (Set.preimage_mono hUU')

@[simp] lemma supportedIn_top (D : RelEffCartierDiv f r g) :
    D.SupportedIn ⊤ :=
  Set.subset_univ _

/-- A closed projection takes the neighbourhood condition on the fibre to
a neighbourhood condition on the test scheme. -/
def supportedInLocus (D : RelEffCartierDiv f r g) (U : 𝒞.Opens) : T.Opens where
  carrier := {t | ∀ z : D.I.subscheme, (D.I.subschemeι ≫ pullback.snd f g) z = t →
    pullback.fst f g (D.I.subschemeι z) ∈ U}
  is_open' := by
    have := D.isFinite
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    exact (D.I.subschemeι ≫ pullback.snd f g).isClosedMap.eventually_nhds_fiber
      (p := fun z => pullback.fst f g (D.I.subschemeι z) ∈ U) t fun z hz =>
        ((D.I.subschemeι ≫ pullback.fst f g) ⁻¹ᵁ U).isOpen.mem_nhds (ht z hz)

lemma mem_supportedInLocus_iff (D : RelEffCartierDiv f r g) (U : 𝒞.Opens) (t : T) :
    t ∈ D.supportedInLocus U ↔ ∀ z : ↥D.I.subscheme, (D.I.subschemeι ≫ pullback.snd f g) z = t →
      pullback.fst f g (D.I.subschemeι z) ∈ U :=
  Iff.rfl

theorem mem_supportedInLocus_iff_fibre (D : RelEffCartierDiv f r g) (U : 𝒞.Opens) (t : T) :
    t ∈ D.supportedInLocus U ↔ pullback.fst f g '' D.fibreSupport t ⊆ (U : Set 𝒞) := by
  rw [Set.image_subset_iff, mem_supportedInLocus_iff, fibreSupport, ← D.I.range_subschemeι]
  constructor
  · rintro h _ ⟨⟨z, rfl⟩, hz⟩
    exact h z hz
  · exact fun h z hz => h ⟨Set.mem_range_self z, hz⟩

lemma supportedIn_iff_supportedInLocus_eq_top (D : RelEffCartierDiv f r g) (U : 𝒞.Opens) :
    D.SupportedIn U ↔ D.supportedInLocus U = ⊤ := by
  constructor
  · exact fun h => top_le_iff.mp fun _ _ z _ => h (D.I.range_subschemeι.le (Set.mem_range_self z))
  · intro h x hx
    have mem : pullback.snd f g x ∈ D.supportedInLocus U := h.symm ▸ trivial
    exact (D.mem_supportedInLocus_iff_fibre U _).mp mem ⟨x, ⟨hx, rfl⟩, rfl⟩

lemma supportedIn_pullbackAlong_iff (D : RelEffCartierDiv f r g) (U : 𝒞.Opens)
    {T' : Scheme.{u}} {g' : T' ⟶ S} (φ : T' ⟶ T) (hφ : φ ≫ g = g') :
    (D.pullbackAlong φ hφ).SupportedIn U ↔ Set.range φ ⊆ (D.supportedInLocus U : Set T) := by
  let m := mapOnProdOver f φ hφ
  have range : Set.range m = pullback.snd f g ⁻¹' Set.range φ := by
    unfold m mapOnProdOver
    rw [Scheme.Pullback.range_map, Set.range_eq_univ.mpr (𝟙 𝒞 : 𝒞 ⟶ 𝒞).surjective,
      Set.preimage_univ, Set.univ_inter]
  have test : (D.pullbackAlong φ hφ).SupportedIn U ↔
      (D.I.support : Set ↥(pullback f g)) ∩ (pullback.snd f g ⁻¹' Set.range φ) ⊆
        pullback.fst f g ⁻¹' (U : Set 𝒞) := by
    change ((D.I.comap m).support : Set ↥(pullback f g')) ⊆ pullback.fst f g' ⁻¹' (U : Set 𝒞) ↔ _
    have fst : pullback.fst f g ∘ m = ⇑(pullback.fst f g') := by
      funext y
      unfold m
      rw [Function.comp_apply, ← Scheme.Hom.comp_apply, mapOnProdOver_fst]
    rw [← range, ← Set.image_preimage_eq_inter_range, Set.image_subset_iff,
      ← Set.preimage_comp, fst]
    exact iff_of_eq (congrArg (fun A : Set ↥(pullback f g') =>
      A ⊆ pullback.fst f g' ⁻¹' (U : Set 𝒞))
      (show ((D.I.comap m).support : Set ↥(pullback f g')) =
          m ⁻¹' (D.I.support : Set ↥(pullback f g)) by
        rw [Scheme.IdealSheafData.support_comap]
        rfl))
  rw [test]
  constructor
  · intro h t ht
    apply (D.mem_supportedInLocus_iff_fibre U t).mpr
    rw [Set.image_subset_iff]
    intro y hy
    apply h
    refine ⟨hy.1, ?_⟩
    change pullback.snd f g y ∈ Set.range φ
    rw [show pullback.snd f g y = t from hy.2]
    exact ht
  · intro h y hy
    exact (D.mem_supportedInLocus_iff_fibre U _).mp (h hy.2) ⟨y, ⟨hy.1, rfl⟩, rfl⟩

lemma SupportedIn.pullbackAlong {T' : Scheme.{u}} {g' : T' ⟶ S}
    {D : RelEffCartierDiv f r g} {U : 𝒞.Opens} (h : D.SupportedIn U) (φ : T' ⟶ T)
    (hφ : φ ≫ g = g') : (D.pullbackAlong φ hφ).SupportedIn U := by
  rw [supportedIn_pullbackAlong_iff, (D.supportedIn_iff_supportedInLocus_eq_top U).mp h]
  exact Set.subset_univ _

variable (f r)

/-- Keep precisely those families for which the support locus is the whole test scheme. -/
def supportedIn (U : 𝒞.Opens) : Subfunctor (RelEffCartierDiv.functor f r) where
  obj _ := {p | p.2.SupportedIn U}
  map {Y Z} φ := by
    intro p h
    exact SupportedIn.pullbackAlong (D := p.2) h φ.unop rfl

variable {f r}

@[simp] lemma mem_supportedIn_iff {U : 𝒞.Opens} {T : Scheme.{u}ᵒᵖ}
    (x : (RelEffCartierDiv.functor f r).obj T) :
    x ∈ (supportedIn f r U).obj T ↔ x.2.SupportedIn U :=
  Iff.rfl

lemma supportedIn_mono {U U' : 𝒞.Opens} (h : U ≤ U') : supportedIn f r U ≤ supportedIn f r U' := by
  intro Y p hp
  exact SupportedIn.mono (D := p.2) hp h

@[simp] lemma supportedIn_top_eq : supportedIn f r (⊤ : 𝒞.Opens) = ⊤ := by
  apply top_unique
  intro Y p _
  exact supportedIn_top p.2

section OpenFamilies

/-- The pointwise Stacks support condition is the support condition on the ideal. -/
theorem supportedIn_hilbert_iff (D : RelEffCartierDiv f r g) (U : 𝒞.Opens) :
    D.SupportedIn U ↔ (hilbertEquiv f g r D).SupportedIn U := by
  constructor
  · exact fun h z => h (D.I.range_subschemeι.le (Set.mem_range_self z))
  · intro h x hx
    obtain ⟨z, rfl⟩ := D.I.range_subschemeι.ge hx
    exact h z

/-- The open ambient scheme can be used directly, with no change of base. -/
noncomputable def supportedFamilyEquiv (f : 𝒞 ⟶ S) [IsSeparated f] (r : ℕ) (U : 𝒞.Opens)
    (g : T ⟶ S) :
    {D : RelEffCartierDiv f r g // D.SupportedIn U} ≃ RelEffCartierDiv (U.ι ≫ f) r g := by
  have : IsSeparated (Over.mk f).hom := inferInstanceAs (IsSeparated f)
  exact (Equiv.subtypeEquiv (hilbertEquiv f g r) (fun D => supportedIn_hilbert_iff D U)).trans
    ((Stacks.Hilbert.supportedInEquiv (X := Over.mk f) (d := r) (U := U) (Over.mk g)).trans
      (hilbertEquiv (U.ι ≫ f) g r).symm)

variable [IsSeparated f] {Y : Scheme.{u}} {y : Y ⟶ S} {U : 𝒞.Opens}

theorem supportedFamilyEquiv_pullback (A : {D : RelEffCartierDiv f r y // D.SupportedIn U})
    (φ : T ⟶ Y) (hφ : φ ≫ y = g) :
    supportedFamilyEquiv f r U g ⟨A.val.pullbackAlong φ hφ, A.property.pullbackAlong φ hφ⟩ =
      (supportedFamilyEquiv f r U y A).pullbackAlong φ hφ := by
  apply (hilbertEquiv (U.ι ≫ f) g r).injective
  exact Stacks.Hilbert.HilbertFamily.restrictOpen_baseChange
    (show Over.mk g ⟶ Over.mk y from Over.homMk φ hφ)
    (hilbertEquiv f y r A.val) ((supportedIn_hilbert_iff A.val U).mp A.property)

/-- Compare the sets of maps classifying the same divisor before and after restriction. -/
theorem supportedFamilyEquiv_classifies (A : {D : RelEffCartierDiv f r y // D.SupportedIn U})
    (B : {D : RelEffCartierDiv f r g // D.SupportedIn U}) :
    (∃! a : {φ : T ⟶ Y // φ ≫ y = g}, PullsBackOver A.val a.val a.property B.val) ↔
      ∃! a : {φ : T ⟶ Y // φ ≫ y = g}, PullsBackOver (supportedFamilyEquiv f r U y A)
        a.val a.property (supportedFamilyEquiv f r U g B) := by
  apply existsUnique_congr
  rintro ⟨φ, hφ⟩
  have nat := supportedFamilyEquiv_pullback A φ hφ
  constructor
  · intro h
    exact congrArg RelEffCartierDiv.I (nat.symm.trans
      (congrArg (supportedFamilyEquiv f r U g) (Subtype.ext h.eq_pullbackAlong.symm)))
  · intro h
    have same := (supportedFamilyEquiv f r U g).injective (nat.trans h.eq_pullbackAlong.symm)
    exact congrArg (fun x : {D : RelEffCartierDiv f r g // D.SupportedIn U} => x.val.I) same

theorem supportedFamilyEquiv_isUniversal_iff
    (A : {D : RelEffCartierDiv f r y // D.SupportedIn U}) :
    (supportedFamilyEquiv f r U y A).IsUniversal ↔
      ∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ S) (D : RelEffCartierDiv f r g), D.SupportedIn U →
        ∃! a : {φ : T ⟶ Y // φ ≫ y = g}, PullsBackOver A.val a.val a.property D := by
  constructor
  · intro h T g D hD
    exact (supportedFamilyEquiv_classifies A ⟨D, hD⟩).mpr (h g _)
  · intro h T g D
    obtain ⟨B, rfl⟩ := (supportedFamilyEquiv f r U g).surjective D
    exact (supportedFamilyEquiv_classifies A B).mp (h g B.val B.property)

end OpenFamilies

end AlgebraicGeometry.RelEffCartierDiv
