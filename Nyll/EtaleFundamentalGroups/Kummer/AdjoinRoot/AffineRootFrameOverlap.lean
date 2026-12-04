/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.RootFrameChange
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SmoothBaseChange
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.FormallyEtale
public import Nyll.SchemeTheory.Pi1.FiniteEtale.Geometry

/-! # Affine overlaps of the local cyclic Kummer covers -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial
open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

universe u

variable {A B S : Type u} [CommRing A] [CommRing B] [CommRing S]

/-- The projection of the affine chart in a chosen frame. -/
def kummerAffineRootProjection (n : ℕ) (a : A) :
    Spec (.of (AdjoinRoot (X ^ n - C a))) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (AdjoinRoot (X ^ n - C a))))

/-- Restriction of the chart, preserving its chosen root. -/
def kummerAffineRootRestriction (n : ℕ) (f : A →+* S) (a : A) :
    Spec (.of (AdjoinRoot (X ^ n - C (f a)))) ⟶ Spec (.of (AdjoinRoot (X ^ n - C a))) :=
  Spec.map (CommRingCat.ofHom (kummerRootCoefficientMap n f a))

/-- The projection is finite étale on an affine chart with unit radicand. -/
theorem isFiniteEtale_kummerAffineRootProjection {n : ℕ} (hn : 0 < n)
    (hnUnit : IsUnit (n : A)) (a : A) (ha : IsUnit a) :
    IsFiniteEtale (kummerAffineRootProjection n a) := by
  let W := AdjoinRoot (X ^ n - C a)
  have hMonic : (X ^ n - C a).Monic := monic_X_pow_sub_C a hn.ne'
  let : Module.Finite A W := hMonic.finite_adjoinRoot
  have hFormal : Algebra.FormallyEtale A W :=
    formallyEtale_adjoinRoot_X_pow_sub_C hn hnUnit ha
  let : Algebra.Etale A W := { formallyEtale := hFormal }
  have h : (algebraMap A W).FiniteEtale :=
    RingHom.finiteEtale_algebraMap_iff.mpr ⟨⟩
  exact IsFiniteEtale.SpecMap_iff.mpr h

/-- The affine chart after any coefficient map is the actual scheme pullback. -/
theorem isPullback_kummerAffineRootRestriction (n : ℕ) (f : A →+* S) (a : A) :
    IsPullback (kummerAffineRootProjection n (f a)) (kummerAffineRootRestriction n f a)
      (Spec.map (CommRingCat.ofHom f)) (kummerAffineRootProjection n a) := by
  let W := AdjoinRoot (X ^ n - C a)
  let D := AdjoinRoot (X ^ n - C (f a))
  let : Algebra A S := f.toAlgebra
  let : Algebra W D := rootBaseChangeRootAlgebra A S n a
  have hBase (r : A) : algebraMap W D (algebraMap A W r) = algebraMap S D (f r) :=
    rootBaseChangeRootAlgebra_base A S n a r
  let : IsScalarTower A W D := IsScalarTower.of_algebraMap_eq fun r ↦ (hBase r).symm
  let : Algebra.IsPushout A S W D := by
    let : Algebra W (S ⊗[A] W) := Algebra.TensorProduct.rightAlgebra
    apply Algebra.IsPushout.of_equiv (R := A) (R' := S) (S := W)
      (S' := S ⊗[A] W) (T := D) (rootBaseChangeAlgEquiv A S n a)
    exact RingHom.ext fun _ ↦ rfl
  have hRestriction : algebraMap W D = kummerRootCoefficientMap n f a := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro r
      change algebraMap W D (algebraMap A W r) =
        kummerRootCoefficientMap n f a (algebraMap A W r)
      exact (hBase r).trans (kummerRootCoefficientMap_algebraMap n f a r).symm
    · exact (rootBaseChangeRootAlgebra_root A S n a).trans
        (kummerRootCoefficientMap_root n f a).symm
  change IsPullback (Spec.map (CommRingCat.ofHom (algebraMap S D)))
    (Spec.map (CommRingCat.ofHom (kummerRootCoefficientMap n f a)))
    (Spec.map (CommRingCat.ofHom (algebraMap A S)))
    (Spec.map (CommRingCat.ofHom (algebraMap A W)))
  rw [← hRestriction]
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout A S W D)

/-- The two frames give isomorphic root schemes on the same affine overlap. -/
def kummerAffineRootOverlapTransition (n : ℕ) (a b : S) (w : Sˣ)
    (h : b = (w : S) ^ n * a) :
    Spec (.of (AdjoinRoot (X ^ n - C a))) ≅ Spec (.of (AdjoinRoot (X ^ n - C b))) :=
  Scheme.Spec.mapIso (kummerChangeFrameAlgEquiv n a b w h).toRingEquiv.toCommRingCatIso.op

@[reassoc]
theorem kummerAffineRootOverlapTransition_projection (n : ℕ) (a b : S) (w : Sˣ)
    (h : b = (w : S) ^ n * a) :
    (kummerAffineRootOverlapTransition n a b w h).hom ≫ kummerAffineRootProjection n b =
      kummerAffineRootProjection n a := by
  let e := kummerChangeFrameAlgEquiv n a b w h
  change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext e.commutes)

/-- In the first frame the overlap also pulls back the second chart via the
specified frame transition. -/
theorem isPullback_kummerAffineRootReindexed (n : ℕ) (g : B →+* S)
    (a : S) (b : B) (w : Sˣ) (h : g b = (w : S) ^ n * a) :
    IsPullback (kummerAffineRootProjection n a)
      ((kummerAffineRootOverlapTransition n a (g b) w h).hom ≫
        kummerAffineRootRestriction n g b)
      (Spec.map (CommRingCat.ofHom g)) (kummerAffineRootProjection n b) := by
  let e := kummerAffineRootOverlapTransition n a (g b) w h
  exact (isPullback_kummerAffineRootRestriction n g b).of_iso' e
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simpa only [Iso.refl_hom, Category.comp_id] using
      kummerAffineRootOverlapTransition_projection n a (g b) w h)
    (by simp only [Iso.refl_hom, Category.comp_id, e])
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])

/-- The two maps from the overlap are cartesian over the two original affine
charts in the ambient base. The maps on the right are the ones used by scheme
gluing for the two orders of the charts. -/
theorem isPullback_kummerAffineRootOverlap (n : ℕ) (f : A →+* S) (g : B →+* S)
    (a : A) (b : B) (w : Sˣ) (h : g b = (w : S) ^ n * f a)
    {X : Scheme.{u}} (uA : Spec (.of A) ⟶ X) (uB : Spec (.of B) ⟶ X)
    (hBase : IsPullback (Spec.map (CommRingCat.ofHom f)) (Spec.map (CommRingCat.ofHom g)) uA uB) :
    let q := kummerAffineRootProjection n (f a)
    let e := kummerAffineRootOverlapTransition n (f a) (g b) w h
    IsPullback (kummerAffineRootRestriction n f a) (q ≫ Spec.map (CommRingCat.ofHom g))
      (kummerAffineRootProjection n a ≫ uA) uB ∧
    IsPullback (e.hom ≫ kummerAffineRootRestriction n g b) (q ≫ Spec.map (CommRingCat.ofHom f))
      (kummerAffineRootProjection n b ≫ uB) uA := by
  intro q e
  exact ⟨(isPullback_kummerAffineRootRestriction n f a).flip.paste_vert hBase,
    (isPullback_kummerAffineRootReindexed n g (f a) b w h).flip.paste_vert hBase.flip⟩

end EtaleFundamentalGroups.Kummer
