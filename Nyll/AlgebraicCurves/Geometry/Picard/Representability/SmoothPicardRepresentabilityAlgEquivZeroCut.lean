/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.RigidifiedBundleSquareZero
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.RelativeSectionTwist
public import Nyll.SchemeTheory.LocalGeometry.LocalRepresentabilityULift

/-! # Lifting geometric Picard classes over a square-zero extension -/

@[expose] public section

open CategoryTheory NeronModelInfra GoodReductionJacobian

universe u

namespace AlgebraicGeometry.RelPicard

private theorem nilOfSquareZero {B : Type u} [CommRing B] {I : Ideal B} (e : I ^ 2 = ⊥) :
    I ≤ _root_.nilradical B := by
  intro a ha
  exact mem_nilradical.mpr ⟨2,
    Ideal.mem_bot.mp (e ▸ Ideal.pow_mem_pow ha 2 : a ^ 2 ∈ (⊥ : Ideal B))⟩

/-- Test the lifting property in the whole scheme. Surjectivity on points then
puts the lift back into the same affine chart. -/
private theorem smoothFromLifts {X S : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) [LocallyOfFinitePresentation f]
    (lift : ∀ {B : Type u} [CommRing B] (I : Ideal B), I ^ 2 = ⊥ →
      ∀ (q : Spec (.of B) ⟶ S) (x : Spec (.of (B ⧸ I)) ⟶ X),
        x ≫ f = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ q →
        ∃ y : Spec (.of B) ⟶ X, y ≫ f = q ∧
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ y = x) : Smooth f := by
  apply HasRingHomProperty.of_source_openCover (P := @Smooth) X.affineCover
  intro i
  let U := X.affineCover.X i
  let j := X.affineCover.f i
  let p := j ≫ f
  have fp : LocallyOfFinitePresentation p :=
    MorphismProperty.IsStableUnderComposition.comp_mem _ _ inferInstance
      (inferInstance : LocallyOfFinitePresentation f)
  let : Algebra Γ(S, ⊤) Γ(U, ⊤) := p.appTop.hom.toAlgebra
  refine { finitePresentation := HasRingHomProperty.appTop
             (P := @LocallyOfFinitePresentation) p fp
           formallySmooth := Algebra.FormallySmooth.of_comp_surjective ?_ }
  intro B _ _ I nil a
  let r := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let b := CommRingCat.ofHom (algebraMap Γ(S, ⊤) B)
  let d := CommRingCat.ofHom a.toRingHom
  let v := Spec.map d ≫ U.isoSpec.inv
  have triangle : p.appTop ≫ d = b ≫ r := CommRingCat.hom_ext (RingHom.ext a.commutes)
  have square : (v ≫ j) ≫ f = Spec.map r ≫ (Spec.map b ≫ S.isoSpec.inv) := by
    apply (cancel_mono S.isoSpec.hom).mp
    simp only [v, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc j f, ← Scheme.isoSpec_hom_naturality p, Iso.inv_hom_id_assoc,
      ← Spec.map_comp, triangle, Spec.map_comp]
  obtain ⟨y, hy, reduction⟩ := lift I nil _ _ square
  have onto : Function.Surjective (Spec.map r).base :=
    (PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical (nilOfSquareZero nil)).2
  have range : Set.range y.base ⊆ Set.range j.base := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := onto z
    exact ⟨v.base w, congrArg (fun g => (Scheme.Hom.toLRSHom g).base w) reduction.symm⟩
  let z := IsOpenImmersion.lift j y range
  have fac : z ≫ j = y := IsOpenImmersion.lift_fac j y range
  have red : Spec.map r ≫ z = v := by
    apply (cancel_mono j).mp
    rw [Category.assoc, fac]
    exact reduction
  let m := Spec.preimage (z ≫ U.isoSpec.hom)
  have base : p.appTop ≫ m = b := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Category.assoc, Scheme.isoSpec_hom_naturality p]
    dsimp only [p]
    rw [← Category.assoc, ← Category.assoc, fac, hy, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have modI : m ≫ r = d := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc, red]
    simp only [v, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ⟨{ m.hom with commutes' := ConcreteCategory.congr_hom base },
    AlgHom.ext (ConcreteCategory.congr_hom modI)⟩

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
  {ε : SchemeHomOver (𝟙 _) c}

/-- The geometric point test descends along a map through which all geometric
points of the base factor. -/
private theorem descendCut {T U : Scheme.{u}} {t : T ⟶ Spec (.of R)} {u : U ⟶ Spec (.of R)}
    (i : SchemeHomOver u t) (M : RigidifiedLineBundle c ε t)
    (test : FibrewiseAlgEquivZero (M.pullbackAlong i))
    (factor : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (.of k) ⟶ T),
      ∃ r : Spec (.of k) ⟶ U, r ≫ i.val = s) : FibrewiseAlgEquivZero M := by
  intro k _ _ s
  obtain ⟨r, rfl⟩ := factor k s
  let a : SchemeHomOver (r ≫ u) u := ⟨r, rfl⟩
  let b := postComp i a
  have point := (test.pullback a).overField.of_iso (M.pullbackAlongPullbackAlongIso i a)
  exact (point.pullback _ (fibreIso_hom_snd c t b.val _ b.property)).of_iso
    (fibreModuleIso c t b.val _ b.property M.L).symm

theorem smooth_of_representsRelSubPic_algEquivZeroCut_of_twoAffineOpenCover
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
    (𝒱 : C.TwoAffineOpenCover) (ε : SchemeHomOver (𝟙 _) c)
    (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    [LocallyOfFiniteType D.toBase] : Smooth D.toBase := by
  have : IsLocallyNoetherian (Spec (.of R)) := inferInstance
  apply smoothFromLifts
  intro B _ I nil q x compat
  let : Algebra R B := (Spec.preimage q).hom.toAlgebra
  let t := Spec.map (CommRingCat.ofHom (algebraMap R B))
  let u := Spec.map (CommRingCat.ofHom (algebraMap R (B ⧸ I)))
  have ht : t = q := Spec.map_preimage q
  let i : SchemeHomOver u t := ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)),
    (Spec.map_comp _ _).symm⟩
  let a : SchemeHomOver u D.toBase :=
    ⟨x, compat.trans ((congrArg (i.val ≫ ·) ht.symm).trans i.property)⟩
  have universal : FibrewiseAlgEquivZero h.poincare := h.poincare_mem
  obtain ⟨N, ⟨e⟩⟩ := RigidifiedLineBundle.exists_of_squareZero_of_twoAffineOpenCover
    c ε 𝒱 I nil i rfl (h.poincare.pullbackAlong a)
  have member : FibrewiseAlgEquivZero N := by
    apply descendCut i N ((universal.pullback a).congr ⟨e.symm⟩)
    intro k _ _ s
    let g := (Spec.preimage s).hom
    have kill : ∀ z ∈ I, g z = 0 := fun z hz =>
      isNilpotent_iff_eq_zero.mp ((mem_nilradical.mp (nilOfSquareZero nil hz)).map g)
    refine ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift I g kill)), ?_⟩
    dsimp only [i]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Ideal.Quotient.lift_comp_mk]
    exact Spec.map_preimage s
  let y := h.classify t N member
  obtain ⟨e'⟩ := h.classify_at t N member i
  exact ⟨y.val, y.property.trans ht,
    congrArg Subtype.val (h.ext_of_iso u (postComp y i) a ⟨e' ≪≫ e⟩)⟩

end AlgebraicGeometry.RelPicard
