/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.RingTheory.TensorProduct.Maps
public import Nyll.SchemeTheory.Morphisms.AffineChartPullback
public import Nyll.SchemeTheory.Affine.SectionsBaseChange

/-! # Scalar extension of affine charts

Use the Stacks pushout of section rings for the affine preimage.
Its tensor equivalence determines both projections and commutes
with restriction by the universal property of the tensor product.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct

universe u

namespace AlgebraicGeometry

open Scheme.TwoAffineOpenCover

namespace Scheme.TwoAffineOpenCover.AffineBaseChange

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (c : X ⟶ Spec (.of R))
variable (A : Type u) [CommRing A] [Algebra R A]

/-- Base change to the spectrum of the test algebra. -/
abbrev XA := Limits.pullback c (specMap R A)
/-- Projection to the original scheme. -/
abbrev fst : XA c A ⟶ X := Limits.pullback.fst c (specMap R A)
/-- Projection to the new base. -/
abbrev snd : XA c A ⟶ Spec (.of A) := Limits.pullback.snd c (specMap R A)

variable (U : X.Opens) (hU : IsAffineOpen U)

theorem specMap_algebraMap_eq :
    let := algebraOfHom c U
    Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U))) = hU.fromSpec ≫ c :=
  specMap_algebraMap_eq_fromSpec_comp c hU

omit [CommRing R] in
theorem opens_ι_appTop_topIso_hom {Y : Scheme.{u}} (V : Y.Opens) :
    V.ι.appTop ≫ V.topIso.hom = Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op := by
  erw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← Functor.map_comp]
  exact Y.presheaf.congr_map (Subsingleton.elim _ _)

omit [CommRing R] in
theorem topIso_morphismRestrict_appTop_topIso {Y Z : Scheme.{u}} (g : Y ⟶ Z) (W : Z.Opens) :
    W.topIso.inv ≫ (g ∣_ W).appTop ≫ (g ⁻¹ᵁ W).topIso.hom = g.app W := by
  have square := (arrowResLEAppIso g W (g ⁻¹ᵁ W) le_rfl).hom.w
  change W.topIso.hom ≫ g.appLE W (g ⁻¹ᵁ W) le_rfl =
    (g.resLE W (g ⁻¹ᵁ W) le_rfl).appTop ≫ (g ⁻¹ᵁ W).topIso.hom at square
  rw [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appLE_eq_app] at square
  rw [← square, Iso.inv_hom_id_assoc]

theorem baseTower :
    let := algebraOfHom (snd c A) ((fst c A) ⁻¹ᵁ U)
    let := algebraOfHom (fst c A ≫ c) ((fst c A) ⁻¹ᵁ U)
    IsScalarTower R A Γ(XA c A, (fst c A) ⁻¹ᵁ U) := by
  intro algA algR
  let := algebraOfHom c U
  have H := (fst c A).sectionsRingMap_comp c (V := U) le_rfl
  apply IsScalarTower.of_algebraMap_eq
  intro r
  exact (ConcreteCategory.congr_hom H r).symm.trans
    (affineChartPullback_scalar c (snd c A) (fst c A)
      (Limits.pullback.condition (f := c) (g := specMap R A)) U _ le_rfl r)

include hU in
theorem tensorChart :
    let := algebraOfHom c U
    let := algebraOfHom (snd c A) ((fst c A) ⁻¹ᵁ U)
    IsAffineOpen ((fst c A) ⁻¹ᵁ U) ∧
      ∃ e : A ⊗[R] Γ(X, U) ≃ₐ[A] Γ(XA c A, (fst c A) ⁻¹ᵁ U),
        ∀ t, e (1 ⊗ₜ[R] t) = (fst c A).app U t := by
  intro algU algA
  let V := (fst c A) ⁻¹ᵁ U
  let := algebraOfHom (fst c A ≫ c) V
  let : Algebra Γ(X, U) Γ(XA c A, V) := ((fst c A).appLE U V le_rfl).hom.toAlgebra
  have : IsScalarTower R A Γ(XA c A, V) := baseTower c A U
  have : IsScalarTower R Γ(X, U) Γ(XA c A, V) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom
      ((fst c A).sectionsRingMap_comp c (V := U) le_rfl).symm)
  obtain ⟨aff, push⟩ := Scheme.Hom.isAffineOpen_preimage_and_isPushout_of_isPullback
    c (snd c A) (fst c A) (IsPullback.of_hasPullback c (specMap R A)) U hU
  have : Algebra.IsPushout R A Γ(X, U) Γ(XA c A, V) := push
  refine ⟨aff, Algebra.IsPushout.equiv R A Γ(X, U) Γ(XA c A, V), fun t => ?_⟩
  rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]
  exact ConcreteCategory.congr_hom ((fst c A).appLE_eq_app (U := U)) t

/-- The algebra of sections after base change on an affine open. -/
def algEquiv :
    let := algebraOfHom c U
    let := algebraOfHom (snd c A) ((fst c A) ⁻¹ᵁ U)
    (A ⊗[R] Γ(X, U)) ≃ₐ[A] Γ(XA c A, (fst c A) ⁻¹ᵁ U) :=
  (tensorChart c A U hU).2.choose

theorem algEquiv_one_tmul (s : Γ(X, U)) :
    let := algebraOfHom c U
    let := algebraOfHom (snd c A) ((fst c A) ⁻¹ᵁ U)
    algEquiv c A U hU ((1 : A) ⊗ₜ[R] s) = ((fst c A).app U).hom s :=
  (tensorChart c A U hU).2.choose_spec s

/-- The tensor description with the original sections as the first factor. -/
def tensorSections :
    let := algebraOfHom c U
    let := algebraOfHom (fst c A ≫ c) ((fst c A) ⁻¹ᵁ U)
    Γ(X, U) ⊗[R] A ≃ₐ[R] Γ(XA c A, (fst c A) ⁻¹ᵁ U) := by
  intro algU algR
  let := algebraOfHom (snd c A) ((fst c A) ⁻¹ᵁ U)
  have : IsScalarTower R A Γ(XA c A, (fst c A) ⁻¹ᵁ U) := baseTower c A U
  exact (Algebra.TensorProduct.comm R Γ(X, U) A).trans ((algEquiv c A U hU).restrictScalars R)

theorem tensorSections_left (s : Γ(X, U)) :
    let := algebraOfHom c U
    let := algebraOfHom (fst c A ≫ c) ((fst c A) ⁻¹ᵁ U)
    tensorSections c A U hU (s ⊗ₜ[R] 1) = (fst c A).app U s :=
  algEquiv_one_tmul c A U hU s

theorem tensorSections_right (a : A) :
    let := algebraOfHom c U
    let := algebraOfHom (fst c A ≫ c) ((fst c A) ⁻¹ᵁ U)
    tensorSections c A U hU (1 ⊗ₜ[R] a) = (snd c A).sectionsRingMap ((fst c A) ⁻¹ᵁ U) a := by
  intro algU algR
  let := algebraOfHom (snd c A) ((fst c A) ⁻¹ᵁ U)
  exact (algEquiv c A U hU).commutes a

/-- The inverse image of an affine open as a spectrum of the tensor product. -/
def pullbackAffineOpenIsoSpecTensor :
    let := algebraOfHom c U
    ((fst c A) ⁻¹ᵁ U).toScheme ≅ Spec (.of (Γ(X, U) ⊗[R] A)) :=
  let := algebraOfHom (fst c A ≫ c) ((fst c A) ⁻¹ᵁ U)
  (tensorChart c A U hU).1.isoSpec ≪≫
    Scheme.Spec.mapIso (tensorSections c A U hU).toRingEquiv.toCommRingCatIso.op

theorem algebraMap_sndAlgebra (a : A) :
    (algebraOfHom (snd c A) ((fst c A) ⁻¹ᵁ U)).algebraMap a
      = ((XA c A).presheaf.map (homOfLE (le_top : (fst c A) ⁻¹ᵁ U ≤ ⊤)).op).hom
          (((Scheme.ΓSpecIso (.of A)).inv ≫ (snd c A).appTop).hom a) :=
  algebraMap_algebraOfHom (snd c A) _ a

end Scheme.TwoAffineOpenCover.AffineBaseChange

open Scheme.TwoAffineOpenCover.AffineBaseChange

theorem Scheme.exists_algEquiv_tensor_sections_pullback_fst_preimage_of_isAffineOpen
    {R : Type u} [CommRing R] {X : Scheme.{u}}
    (c : X ⟶ Spec (.of R)) (U : X.Opens) (hU : IsAffineOpen U) (A : Type u) [CommRing A] [Algebra R
      A] :
    let := Scheme.TwoAffineOpenCover.algebraOfHom c U
    let := Scheme.TwoAffineOpenCover.algebraOfHom (Limits.pullback.snd c
      (Scheme.TwoAffineOpenCover.specMap R A))
      ((Limits.pullback.fst c (Scheme.TwoAffineOpenCover.specMap R A)) ⁻¹ᵁ U)
    ∃ e : (A ⊗[R] Γ(X, U)) ≃ₐ[A]
        Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A),
          (Limits.pullback.fst c (Scheme.TwoAffineOpenCover.specMap R A)) ⁻¹ᵁ U),
      ∀ s : Γ(X, U), e ((1 : A) ⊗ₜ[R] s) =
        ((Limits.pullback.fst c (Scheme.TwoAffineOpenCover.specMap R A)).app U).hom s :=
  (tensorChart c A U hU).2

theorem exists_algEquiv_sections_pullback_fst_preimage_tensor_of_isAffineOpen
    (K : Type u) [CommRing K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (H : Type u) [CommRing H] [Algebra K H] :
    let _instK : ∀ V : A.Opens, Algebra K Γ(A, V) := fun V =>
      Scheme.TwoAffineOpenCover.algebraOfHom f V
    let _instKP : ∀ W : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap K H)))).Opens,
        Algebra K Γ(pullback f (Spec.map (CommRingCat.ofHom (algebraMap K H))), W) := fun W =>
      Scheme.TwoAffineOpenCover.algebraOfHom (pullback.fst f (Spec.map (CommRingCat.ofHom
        (algebraMap K H))) ≫ f) W
    ∃ ε : ∀ (V : A.Opens) (_ : IsAffineOpen V),
        Γ(pullback f (Spec.map (CommRingCat.ofHom (algebraMap K H))),
            (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K H)))) ⁻¹ᵁ V) ≃ₐ[K] Γ(A, V)
              ⊗[K] H,
      (∀ (V : A.Opens) (_ : IsAffineOpen V),
          IsAffineOpen ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K H)))) ⁻¹ᵁ V)) ∧
      (∀ (V : A.Opens) (hV : IsAffineOpen V) (a : Γ(A, V)),
          ε V hV (((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K H)))).app V).hom a) =
            a ⊗ₜ[K] (1 : H)) ∧
      (∀ (V : A.Opens) (hV : IsAffineOpen V) (h : H),
          ε V hV (((pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K H)))).appLE ⊤
              ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K H)))) ⁻¹ᵁ V) le_top).hom
            ((Scheme.ΓSpecIso (CommRingCat.of H)).inv.hom h)) = (1 : Γ(A, V)) ⊗ₜ[K] h) ∧
      (∀ (V V' : A.Opens) (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (hle : V' ≤ V)
          (s : Γ(pullback f (Spec.map (CommRingCat.ofHom (algebraMap K H))),
            (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K H)))) ⁻¹ᵁ V)),
          Algebra.TensorProduct.map (Scheme.TwoAffineOpenCover.restrictAlgHom f hle) (AlgHom.id K
            H) (ε V hV s) =
            ε V' hV' (((pullback f (Spec.map (CommRingCat.ofHom (algebraMap K H)))).presheaf.map
              (homOfLE ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K
                H)))).preimage_mono hle)).op).hom s)) := by
  intro algK algP
  let p := fst f H
  let q := snd f H
  let e := tensorSections f H
  refine ⟨fun V hV => (e V hV).symm, fun V hV => (tensorChart f H V hV).1, ?_, ?_, ?_⟩
  · exact fun V hV a => (e V hV).symm_apply_eq.mpr (tensorSections_left f H V hV a).symm
  · exact fun V hV b => (e V hV).symm_apply_eq.mpr (tensorSections_right f H V hV b).symm
  intro V W hV hW i s
  let r := restrictAlgHom (p ≫ f) (p.preimage_mono i)
  let t := Algebra.TensorProduct.map (restrictAlgHom f i) (AlgHom.id K H)
  have natural : (e W hW).toAlgHom.comp t = r.comp (e V hV).toAlgHom := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro a
      change e W hW (t (a ⊗ₜ[K] 1)) = r (e V hV (a ⊗ₜ[K] 1))
      unfold e t
      rw [tensorSections_left, Algebra.TensorProduct.map_tmul, map_one, tensorSections_left]
      exact ConcreteCategory.congr_hom (p.naturality (homOfLE i).op) a
    · apply AlgHom.ext
      intro b
      change e W hW (t (1 ⊗ₜ[K] b)) = r (e V hV (1 ⊗ₜ[K] b))
      unfold e t
      rw [tensorSections_right, Algebra.TensorProduct.map_tmul, map_one, tensorSections_right]
      exact (q.sectionsRingMap_map_apply (homOfLE (p.preimage_mono i)).op b).symm
  apply (e W hW).injective
  change e W hW (t ((e V hV).symm s)) = e W hW ((e W hW).symm (r s))
  rw [AlgEquiv.apply_symm_apply]
  have h := DFunLike.congr_fun natural ((e V hV).symm s)
  change e W hW (t ((e V hV).symm s)) = r (e V hV ((e V hV).symm s)) at h
  exact h.trans (congrArg r ((e V hV).apply_symm_apply s))

end AlgebraicGeometry
