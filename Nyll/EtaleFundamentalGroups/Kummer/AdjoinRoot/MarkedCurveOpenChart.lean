/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.MarkedRelativeCurveChart
public import Mathlib.RingTheory.Localization.Ideal

/-! # An étale coordinate chart containing a section over a local base -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

namespace EtaleFundamentalGroups.Kummer

universe u

private theorem exists_standardSmooth_affineOpen_section
    (R : CommRingCat.{u}) [IsLocalRing R]
    {Y : Scheme.{u}} (f : Y ⟶ Spec R) [SmoothOfRelativeDimension 1 f]
    (ε : Spec R ⟶ Y) (hε : ε ≫ f = 𝟙 _) :
    ∃ (A : CommRingCat.{u}) (a : R ⟶ A) (σ : A ⟶ R) (v : Spec A ⟶ Y),
      IsOpenImmersion v ∧ v ≫ f = Spec.map a ∧ Spec.map σ ≫ v = ε ∧
        a ≫ σ = 𝟙 R ∧ a.hom.IsStandardSmoothOfRelativeDimension 1 := by
  let x := ε (IsLocalRing.closedPoint R)
  obtain ⟨U, hU, V, hV, hx, i, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := f) x
  have hUc : IsLocalRing.closedPoint R ∈ U := by
    have hfx : f x = IsLocalRing.closedPoint R := by
      exact congrArg (fun g : Spec R ⟶ Spec R ↦ g (IsLocalRing.closedPoint R)) hε
    exact hfx ▸ i hx
  have hUtop : U = ⊤ := (IsLocalRing.closedPoint_mem_iff U).mp hUc
  subst U
  let A := Γ(Y, V)
  let a := (Scheme.ΓSpecIso R).inv ≫ f.appLE ⊤ V i
  let v := hV.fromSpec
  have ha : a.hom.IsStandardSmoothOfRelativeDimension 1 := by
    have hi : (Scheme.ΓSpecIso R).inv.hom.IsStandardSmoothOfRelativeDimension 0 :=
      RingHom.IsStandardSmoothOfRelativeDimension.equiv
        (RingEquiv.ofBijective (Scheme.ΓSpecIso R).inv.hom
          (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv))
    exact hstd.comp hi
  have hbase : hU.fromSpec = Spec.map (Scheme.ΓSpecIso R).inv := by
    have h := IsAffineOpen.fromSpec_top (X := Spec R)
    rw [h]
    apply (cancel_epi (Spec R).isoSpec.hom).mp
    exact ((Spec R).isoSpec.hom_inv_id).trans (toSpecΓ_SpecMap_ΓSpecIso_inv R).symm
  have hv : v ≫ f = Spec.map a := by
    change v ≫ f = Spec.map ((Scheme.ΓSpecIso R).inv ≫ f.appLE ⊤ V i)
    rw [Spec.map_comp, ← hbase]
    exact (hU.SpecMap_appLE_fromSpec f hV i).symm
  have hrange : Set.range ε ⊆ Set.range v := by
    rw [IsAffineOpen.range_fromSpec]
    rintro _ ⟨z, rfl⟩
    exact (IsLocalRing.specializes_closedPoint z).mem_open
      (V.is_open'.preimage ε.continuous) hx
  let u := IsOpenImmersion.lift v ε hrange
  let σ := Spec.preimage u
  have hσ : Spec.map σ ≫ v = ε := by
    rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  have hsplit : a ≫ σ = 𝟙 R := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← hv, ← Category.assoc, hσ, hε, Spec.map_id]
  exact ⟨A, a, σ, v, inferInstanceAs (IsOpenImmersion hV.fromSpec), hv, hσ, hsplit, ha⟩

/-- A section of a smooth relative curve over a local affine base has an
affine open neighbourhood étale over the affine line. On that same
neighbourhood the equation of the section is exactly the affine coordinate.
Both the original base map and the original section are retained. -/
theorem exists_etale_affineOpen_section_coordinate
    (R : CommRingCat.{u}) [IsLocalRing R]
    {Y : Scheme.{u}} (f : Y ⟶ Spec R) [SmoothOfRelativeDimension 1 f]
    (ε : Spec R ⟶ Y) (hε : ε ≫ f = 𝟙 _) :
    ∃ (A : CommRingCat.{u}) (g : R[X] →+* A) (σ : A ⟶ R) (v : Spec A ⟶ Y),
      IsOpenImmersion v ∧ g.Etale ∧ v ≫ f = Spec.map (CommRingCat.ofHom (g.comp C)) ∧
        IsPullback (Spec.map σ) (𝟙 _) v ε ∧ RingHom.ker σ.hom = Ideal.span {g X} := by
  obtain ⟨A, a, σ, v, hv, hvf, hσ, hsplit, ha⟩ := exists_standardSmooth_affineOpen_section R f ε hε
  let : IsOpenImmersion v := hv
  let : Algebra R A := a.hom.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 R A := ha.toAlgebra
  let s : A →ₐ[R] R :=
    { toRingHom := σ.hom
      commutes' := fun r ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hsplit) r }
  obtain ⟨g, d, hd, hg, hker⟩ := exists_away_ker_section_eq_span_etale_coordinate s
  let L := Localization.Away d
  let l := algebraMap A L
  let ψ := l.comp g.toRingHom
  have hdunit : IsUnit (σ.hom d) := hd ▸ isUnit_one
  let q : L →+* R := IsLocalization.Away.lift d hdunit
  let m := CommRingCat.ofHom l
  let τ := CommRingCat.ofHom q
  have hcoeff : ψ.comp C = l.comp a.hom := by
    ext r
    exact congrArg l (g.commutes r)
  have hcomp : m ≫ τ = σ := by
    apply CommRingCat.hom_ext
    exact IsLocalization.Away.lift_comp d hdunit
  have hqker : RingHom.ker q = Ideal.span {ψ X} := by
    have hc : (RingHom.ker q).comap l = RingHom.ker σ.hom := by
      ext z
      change q (l z) = 0 ↔ σ.hom z = 0
      rw [IsLocalization.Away.lift_eq]
    rw [← IsLocalization.map_under (Submonoid.powers d) L (RingHom.ker q),
      show (RingHom.ker q).under A = (RingHom.ker q).comap l from rfl, hc]
    exact hker
  let w := Spec.map m ≫ v
  let : IsOpenImmersion w := inferInstanceAs (IsOpenImmersion
    (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away d))) ≫ v))
  refine ⟨.of L, ψ, τ, w, ‹IsOpenImmersion w›, hg, ?_, ?_, hqker⟩
  · change (Spec.map m ≫ v) ≫ f = _
    rw [Category.assoc, hvf, ← Spec.map_comp, hcoeff]
    rfl
  · apply IsPullback.of_vert_isIso_mono
    constructor
    change Spec.map τ ≫ Spec.map m ≫ v = (𝟙 _) ≫ ε
    rw [← Category.assoc, ← Spec.map_comp, hcomp, hσ, Category.id_comp]

/-- The coordinate chart can be required to lie in any specified open
containing the closed point of the section. In particular, the other
disjoint closed sections of a split boundary may be removed first. -/
theorem exists_etale_affineOpen_section_coordinate_inside
    (R : CommRingCat.{u}) [IsLocalRing R]
    {Y : Scheme.{u}} (f : Y ⟶ Spec R) [SmoothOfRelativeDimension 1 f]
    (ε : Spec R ⟶ Y) (hε : ε ≫ f = 𝟙 _) (W : Y.Opens)
    (hW : ε (IsLocalRing.closedPoint R) ∈ W) :
    ∃ (A : CommRingCat.{u}) (g : R[X] →+* A) (σ : A ⟶ R) (v : Spec A ⟶ Y),
      IsOpenImmersion v ∧ Set.range v ⊆ W ∧ g.Etale ∧
        v ≫ f = Spec.map (CommRingCat.ofHom (g.comp C)) ∧
        IsPullback (Spec.map σ) (𝟙 _) v ε ∧ RingHom.ker σ.hom = Ideal.span {g X} := by
  have hrange : Set.range ε ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    exact (IsLocalRing.specializes_closedPoint z).mem_open (W.is_open'.preimage ε.continuous) hW
  let ε' := IsOpenImmersion.lift W.ι ε hrange
  have hε' : ε' ≫ W.ι ≫ f = 𝟙 _ := by
    rw [← Category.assoc, IsOpenImmersion.lift_fac, hε]
  let : SmoothOfRelativeDimension 1 (W.ι ≫ f) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (W.ι ≫ f))
  obtain ⟨A, g, σ, v, hv, hg, hvf, hsquare, hker⟩ :=
    exists_etale_affineOpen_section_coordinate R (W.ι ≫ f) ε' hε'
  let : IsOpenImmersion v := hv
  refine ⟨A, g, σ, v ≫ W.ι, inferInstance, ?_, hg, ?_, ?_, hker⟩
  · rintro _ ⟨z, rfl⟩
    exact (v z).property
  · rw [Category.assoc, hvf]
  · apply IsPullback.of_vert_isIso_mono
    exact ⟨by rw [← Category.assoc, hsquare.w, Category.id_comp,
      IsOpenImmersion.lift_fac, Category.id_comp]⟩

end EtaleFundamentalGroups.Kummer
