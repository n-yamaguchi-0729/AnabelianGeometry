/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Morphisms.AppLECongr
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

public import Nyll.SchemeTheory.RingTheory.Etale.IntegrallyClosedIntegralClosureEqAdjoinEtaleFinite
import StacksFrontier.AlgebraicGeometry.Properties.Normal

public import Nyll.AlgebraicCurves.Geometry.Schemes.Kummer.FiniteEtaleFromNormalizationKummer

/-! # The normalized Kummer algebra on an affine chart

The scaled-root equivalence identifies the coordinate ring directly
with an AdjoinRoot algebra. Arbitrary test schemes are handled by
the affine adjunction and the universal property of AdjoinRoot.
-/

@[expose] public section

open CategoryTheory Opposite

namespace AlgebraicGeometry

universe u

namespace Scheme.Hom

/-- Evaluating globally on a test scheme is equivalent to evaluation
after restriction to an inverse image that contains the entire scheme. -/
theorem app_eq_restrict_iff {Z Y : Scheme.{u}} (s : Z ⟶ Y)
    {W : Y.Opens} (h : ⊤ ≤ s ⁻¹ᵁ W) (a : Γ(Y, W)) (b : Γ(Z, ⊤)) :
    s.app W a = Z.presheaf.map (homOfLE le_top).op b ↔ s.appLE W ⊤ h a = b := by
  have cancel (U : Z.Opens) (hu : ⊤ ≤ U) (v : Γ(Z, U)) :
      v = Z.presheaf.map (homOfLE le_top).op b ↔ Z.presheaf.map (homOfLE hu).op v = b := by
    obtain rfl : U = ⊤ := top_unique hu
    have id (e : (⊤ : Z.Opens) ≤ ⊤) : (homOfLE e).op = 𝟙 _ := Subsingleton.elim _ _
    simp only [id, CategoryTheory.Functor.map_id, CommRingCat.id_apply]
  exact cancel _ h _

end Scheme.Hom

private theorem chart_ext {Z Y : Scheme.{u}} {W : Y.Opens} (aff : IsAffineOpen W)
    {s t : Z ⟶ Y} (hs : ⊤ ≤ s ⁻¹ᵁ W) (ht : ⊤ ≤ t ⁻¹ᵁ W)
    (eq : s.appLE W ⊤ hs = t.appLE W ⊤ ht) : s = t := by
  have : IsAffine W := aff
  have localEq : s.resLE W ⊤ hs = t.resLE W ⊤ ht := by
    apply ext_of_isAffine
    simp only [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, eq]
  apply (cancel_epi Z.topIso.hom).mp
  rw [Scheme.topIso_hom, ← Scheme.Hom.resLE_comp_ι s hs,
    ← Scheme.Hom.resLE_comp_ι t ht, localEq]

private theorem chart_realize {Z Y : Scheme.{u}} {W : Y.Opens} (aff : IsAffineOpen W)
    (u : Γ(Y, W) ⟶ Γ(Z, ⊤)) :
    ∃ (s : Z ⟶ Y) (h : ⊤ ≤ s ⁻¹ᵁ W), s.appLE W ⊤ h = u := by
  let t := ΓSpec.adjunction.homEquiv Z (op Γ(Y, W)) u.op
  have all : ⊤ ≤ aff.fromSpec ⁻¹ᵁ W := aff.fromSpec_preimage_self.ge
  have full : ⊤ ≤ (t ≫ aff.fromSpec) ⁻¹ᵁ W := by
    rw [Scheme.Hom.comp_preimage, aff.fromSpec_preimage_self, Scheme.Hom.preimage_top]
  have coord : aff.fromSpec.appLE W ⊤ all = (Scheme.ΓSpecIso _).inv := by
    rw [Scheme.Hom.appLE, aff.fromSpec_app_self, Category.assoc, ← Functor.map_comp,
      show (eqToHom aff.fromSpec_preimage_self).op ≫ (homOfLE all).op = 𝟙 _ from
        Subsingleton.elim _ _, CategoryTheory.Functor.map_id, Category.comp_id]
  refine ⟨t ≫ aff.fromSpec, full, ?_⟩
  rw [← Scheme.Hom.appLE_comp_appLE t aff.fromSpec W ⊤ ⊤ all le_top, coord,
    Scheme.Hom.appLE_top_eq_appTop]
  exact ΓSpecIso_inv_ΓSpec_adjunction_homEquiv u

private theorem chart_lift {X Y Z : Scheme.{u}} (π : Y ⟶ X) (z : Z ⟶ X)
    {V : X.Opens} (aff : IsAffineOpen V) (up : IsAffineOpen (π ⁻¹ᵁ V))
    (hz : z ⁻¹ᵁ V = ⊤) (T : Γ(Y, π ⁻¹ᵁ V)) (τ : Γ(Z, ⊤))
    (represent : let := (π.app V).hom.toAlgebra
      let := (z.appLE V ⊤ hz.ge).hom.toAlgebra
      ∃! χ : Γ(Y, π ⁻¹ᵁ V) →ₐ[Γ(X, V)] Γ(Z, ⊤), χ T = τ) :
    ∃! s : Z ⟶ Y, s ≫ π = z ∧
      s.app (π ⁻¹ᵁ V) T = Z.presheaf.map (homOfLE le_top).op τ := by
  let := (π.app V).hom.toAlgebra
  let := (z.appLE V ⊤ hz.ge).hom.toAlgebra
  obtain ⟨χ, val, uniq⟩ := represent
  obtain ⟨s, hs, coord⟩ := chart_realize (Z := Z) up (CommRingCat.ofHom χ.toRingHom)
  refine ⟨s, ⟨chart_ext aff hs hz.ge ?_, (s.app_eq_restrict_iff hs T τ).mpr ?_⟩, ?_⟩
  · erw [Scheme.Hom.comp_appLE, coord]
    ext a
    exact χ.commutes a
  · rw [coord]
    exact val
  · rintro t ⟨base, root⟩
    have ht : ⊤ ≤ t ⁻¹ᵁ (π ⁻¹ᵁ V) := by
      rw [← Scheme.Hom.comp_preimage, base, hz]
    have eq : π.app V ≫ t.appLE (π ⁻¹ᵁ V) ⊤ ht = z.appLE V ⊤ hz.ge :=
      (Scheme.Hom.comp_appLE t π V ⊤ ht).symm.trans
        (Scheme.Hom.appLE_congr_hom base V ⊤ ht hz.ge)
    let ψ : Γ(Y, π ⁻¹ᵁ V) →ₐ[Γ(X, V)] Γ(Z, ⊤) :=
      { (t.appLE _ _ ht).hom with commutes' := fun a => ConcreteCategory.congr_hom eq a }
    have ident : ψ = χ := uniq ψ ((t.app_eq_restrict_iff ht T τ).mp root)
    apply chart_ext up ht hs
    rw [coord, ← ident]
    rfl

namespace Kummer

variable {X : Scheme.{u}} [IsIntegral X]

/-- Algebra obtained by adjoining a root of the Kummer polynomial. -/
abbrev RootAlgebra (k : ℕ) (g : X.functionField) :=
  AdjoinRoot (Polynomial.X ^ k - Polynomial.C g : Polynomial X.functionField)

/-- The corresponding generic morphism. -/
noncomputable abbrev genericMap (k : ℕ) (g : X.functionField) :=
  X.genericExtensionMorphism (RootAlgebra k g)

/-- The root scaled by the chosen rational function. -/
noncomputable abbrev scaled (k : ℕ) (g b : X.functionField) : RootAlgebra k g :=
  algebraMap X.functionField (RootAlgebra k g) b⁻¹ * AdjoinRoot.root _

variable (k : ℕ) (g : X.functionField)

/-- The generic section algebra in root coordinates. -/
noncomputable def chartEquiv (U : X.Opens) [Nonempty U] :
    let q := genericMap k g
    let := (q.app U).hom.toAlgebra
    Γ(Spec (.of (RootAlgebra k g)), q ⁻¹ᵁ U) ≃ₐ[Γ(X, U)] RootAlgebra k g := by
  intro q alg
  exact AlgEquiv.ofCommutes
    (e := (X.genericExtensionSectionsIso (RootAlgebra k g) U).commRingCatIsoToRingEquiv)
    (X.genericExtensionSectionsIso_hom_app (RootAlgebra k g) U)

/-- Algebra coordinates for relative normalization over an affine open. -/
noncomputable def normalizationEquiv {Y : Scheme.{u}} (q : Y ⟶ X)
    [QuasiCompact q] [QuasiSeparated q] (U : X.Opens) (aff : IsAffineOpen U) :
    let := (q.fromNormalization.app U).hom.toAlgebra
    let := (q.app U).hom.toAlgebra
    Γ(q.normalization, q.fromNormalization ⁻¹ᵁ U) ≃ₐ[Γ(X, U)]
      integralClosure Γ(X, U) Γ(Y, q ⁻¹ᵁ U) := by
  intro alg alg'
  let e := q.normalizationObjIso aff
  refine AlgEquiv.ofCommutes (e := e.commRingCatIsoToRingEquiv) ?_
  intro a
  change (q.fromNormalization.app U ≫ e.hom) a = _
  rw [q.fromNormalization_app aff, Category.assoc]
  dsimp only [e]
  rw [Iso.inv_hom_id, Category.comp_id]
  rfl

/-- Integral closure coordinates on a nonempty affine open. -/
noncomputable def coordinates (U : X.Opens) [Nonempty U] (aff : IsAffineOpen U) :
    let := ((genericMap k g).fromNormalization.app U).hom.toAlgebra
    Γ((genericMap k g).normalization, (genericMap k g).fromNormalization ⁻¹ᵁ U)
      ≃ₐ[Γ(X, U)] integralClosure Γ(X, U) (RootAlgebra k g) := by
  intro alg
  let q := genericMap k g
  let := (q.app U).hom.toAlgebra
  exact (normalizationEquiv q U aff).trans (chartEquiv k g U).mapIntegralClosure

/-- The section restricts to the given generic value. -/
abbrev HasGenericValue (U : X.Opens)
    (T : Γ((genericMap k g).normalization, (genericMap k g).fromNormalization ⁻¹ᵁ U))
    (b : RootAlgebra k g) : Prop :=
  (genericMap k g).toNormalization.app ((genericMap k g).fromNormalization ⁻¹ᵁ U) T =
    (Spec (.of (RootAlgebra k g))).presheaf.map (homOfLE le_top).op
      ((Scheme.ΓSpecIso (.of (RootAlgebra k g))).inv b)

theorem hasGenericValue_iff (U : X.Opens) [Nonempty U] (aff : IsAffineOpen U)
    (T : Γ((genericMap k g).normalization, (genericMap k g).fromNormalization ⁻¹ᵁ U))
    (b : RootAlgebra k g) :
    HasGenericValue k g U T b ↔ (coordinates k g U aff T).val = b := by
  let L := RootAlgebra k g
  let q := genericMap k g
  let := (q.app U).hom.toAlgebra
  let W := q.fromNormalization ⁻¹ᵁ U
  have eq : q ⁻¹ᵁ U = q.toNormalization ⁻¹ᵁ W := by
    dsimp only [W]
    rw [← Scheme.Hom.comp_preimage, Scheme.Hom.toNormalization_fromNormalization]
  let r := (Spec (.of L)).presheaf.map (homOfLE eq.le).op
  have iso : IsIso r := by
    dsimp only [r]
    rw [show homOfLE eq.le = eqToHom eq from Subsingleton.elim _ _, eqToHom_op]
    infer_instance
  let E := X.genericExtensionSectionsIso L U
  have pull : r (q.toNormalization.app W T) = ((q.normalizationObjIso aff).hom T).val :=
    ConcreteCategory.congr_hom (q.normalizationObjIso_hom_val aff).symm T
  have constant : r ((Spec (.of L)).presheaf.map (homOfLE le_top).op
        ((Scheme.ΓSpecIso (.of L)).inv b)) = E.inv b := by
    dsimp only [E]
    rw [Scheme.genericExtensionSectionsIso_inv]
    dsimp only [r]
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  have eqv := (ConcreteCategory.bijective_of_isIso r).injective
  change q.toNormalization.app W T = _ ↔ E.hom (((q.normalizationObjIso aff).hom T).val) = b
  rw [← eqv.eq_iff, pull, constant]
  exact E.commRingCatIsoToRingEquiv.toEquiv.eq_symm_apply

private theorem lift_algebra {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] {u : A}
    (e : AdjoinRoot (Polynomial.X ^ k - Polynomial.C u) ≃ₐ[A] B)
    (τ : C) (hτ : τ ^ k = algebraMap A C u) :
    ∃! χ : B →ₐ[A] C, χ (e (AdjoinRoot.root _)) = τ := by
  let F := AdjoinRoot.liftAlgHom (Polynomial.X ^ k - Polynomial.C u)
    (Algebra.ofId A C) τ (by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      exact sub_eq_zero.mpr hτ)
  have val : F (AdjoinRoot.root _) = τ := AdjoinRoot.liftAlgHom_root _ _ _ _
  refine ⟨F.comp e.symm.toAlgHom, ?_, fun ψ hψ => ?_⟩
  · change F (e.symm (e _)) = τ
    rw [e.symm_apply_apply, val]
  · have same : ψ.comp e.toAlgHom = F := AdjoinRoot.algHom_ext (hψ.trans val.symm)
    ext b
    obtain ⟨a, rfl⟩ := e.surjective b
    change ψ (e a) = F (e.symm (e a))
    rw [e.symm_apply_apply]
    exact DFunLike.congr_fun same a

end Kummer

open Kummer

theorem existsUnique_lift_fromNormalization_kummer_of_isAffineOpen
    {X : Scheme.{u}} [IsIntegral X]
    (hnorm : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (k : ℕ) (g : X.functionField)
    (V : X.Opens) (hV : IsAffineOpen V) (hVne : Nonempty V) (hk : IsUnit ((k : ℕ) : Γ(X, V)))
    (u : Γ(X, V)) (hu : IsUnit u) (h : X.functionField) (hh : h ≠ 0)
    (hval : ∀ (x : X) (hx : x ∈ V),
      algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ V x hx u) = g / h ^ k) :
    let A' := AdjoinRoot (Polynomial.X ^ k - Polynomial.C g : Polynomial X.functionField)
    let f₀ := Spec.map (CommRingCat.ofHom (algebraMap X.functionField A')) ≫ X.fromSpecStalk
      (genericPoint X)
    let π := f₀.fromNormalization
    let Y := f₀.normalization
    ∀ T : Γ(Y, π ⁻¹ᵁ V),
      f₀.toNormalization.app (π ⁻¹ᵁ V) T =
        (Spec (CommRingCat.of A')).presheaf.map (homOfLE le_top).op
          ((Scheme.ΓSpecIso (CommRingCat.of A')).inv (algebraMap X.functionField A' h⁻¹ *
            AdjoinRoot.root _)) →
      ∀ (Z : Scheme.{u}) (z : Z ⟶ X), z ⁻¹ᵁ V = ⊤ →
        ∀ τ : Γ(Z, ⊤), Z.presheaf.map (homOfLE le_top).op τ ^ k = z.app V u →
          ∃! s : Z ⟶ Y, s ≫ π = z ∧ s.app (π ⁻¹ᵁ V) T = Z.presheaf.map (homOfLE le_top).op τ := by
  intro A' f₀ π Y T hT Z z hz τ hτ
  have : IsDomain Γ(X, V) := IsIntegral.component_integral V
  have : IsFractionRing Γ(X, V) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X V hV
  have normal : IsNormal X := ⟨fun _ => inferInstance, hnorm⟩
  have : IsIntegrallyClosed Γ(X, V) :=
    (isNormal_iff_forall_affineOpen_normal X).mp normal ⟨V, hV⟩ hVne
  have factor : g = algebraMap Γ(X, V) X.functionField u * h ^ k := by
    let ⟨x, hx⟩ := Classical.choice hVne
    have val := hval x hx
    rw [X.algebraMap_germ_eq_germToFunctionField hx] at val
    exact ((eq_div_iff (pow_ne_zero _ hh)).mp val).symm
  obtain ⟨E, root, _⟩ := IsIntegrallyClosed.exists_kummer_chart_equiv k hk u hu h hh g factor
  refine chart_lift π z hV (hV.preimage π) hz T τ ?_
  intro source target
  let := ((genericMap k g).fromNormalization.app V).hom.toAlgebra
  let e := coordinates k g V hV
  have eq : T = (E.trans e.symm) (AdjoinRoot.root _) := by
    apply e.injective
    change e T = e (e.symm (E _))
    rw [e.apply_symm_apply]
    exact Subtype.ext (((hasGenericValue_iff k g V hV T (scaled k g h)).mp hT).trans root.symm)
  have power : τ ^ k = algebraMap Γ(X, V) Γ(Z, ⊤) u := by
    have val := (z.app_eq_restrict_iff hz.ge u (τ ^ k)).mp
      (by rw [map_pow]; exact hτ.symm)
    exact val.symm
  rw [eq]
  exact lift_algebra k (E.trans e.symm) τ power

end AlgebraicGeometry
