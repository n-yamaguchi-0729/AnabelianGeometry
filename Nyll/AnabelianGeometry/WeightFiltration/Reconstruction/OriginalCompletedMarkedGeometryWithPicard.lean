/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalCompletedMarkedCurveGeometry
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedMarkedModelGeometry

/-! # A completed marked model and its Picard witness -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups IsLocalRing
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

/-- The chosen generic and closed models come with the geometric properties
and the relative Picard witness used to specialize their pointed groups. -/
theorem exists_originalCompletedMarkedCurveGeometry_with_Picard
    {A F E K L k : Type} [CommRing A] [IsLocalRing A]
    [Field F] [Field E] [Field K] [Field L] [Field k]
    (R : ValuationSubring E) [IsDiscreteValuationRing R]
    [IsAlgClosed L] [IsAlgClosed (ResidueField R)]
    [Algebra A F] [Algebra F K] [Algebra R E] [Algebra E L] [Algebra R L]
    [Algebra K L] [IsScalarTower R E L] [Algebra k (ResidueField R)]
    (b₀ : A →+* R) [IsLocalHom b₀] (e : ResidueField A ≃+* k)
    (he : (algebraMap k (ResidueField R)).comp e.toRingHom = ResidueField.map b₀)
    (t : R ≃+* R) (τ : E ≃+* E) (α : L ≃+* L)
    (ht : t.toRingHom.comp b₀ = b₀)
    (hτ : τ.toRingHom.comp (algebraMap R E) = (algebraMap R E).comp t.toRingHom)
    (hα : α.toRingHom.comp (algebraMap E L) = (algebraMap E L).comp τ.toRingHom)
    (σₛ : Gal(ResidueField R/k)) (hσₛ : σₛ.toRingEquiv = ResidueField.mapEquiv t)
    (σ : Gal(K/F))
    (hσ : α.toRingHom.comp (algebraMap K L) = (algebraMap K L).comp σ.toRingHom)
    (hη : Spec.algebraMap R L ≫ Spec.map (CommRingCat.ofHom b₀) =
      Spec.algebraMap K L ≫ Spec.algebraMap F K ≫ Spec.algebraMap A F)
    {C X : Scheme} (c : C ⟶ Spec (.of A)) (I : C.IdealSheafData)
    (g : X ⟶ Spec (.of F)) (u : X ⟶ (I.supportComplement : Scheme))
    (hu : IsPullback g u (Spec.algebraMap A F) (I.supportComplement.ι ≫ c))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c]
    [IsFiniteEtale (I.subschemeι ≫ c)] {T : Type}
    (m : T → (Spec (.of A) ⟶ C)) (hm : ∀ a, m a ≫ c = 𝟙 _)
    (hI : (I.support : Set C) = ⋃ a, Set.range (m a))
    (hInj : ∀ z : Spec (.of A), Function.Injective (fun a => m a z)) (j₀ : T) :
    let b := Spec.map (CommRingCat.ofHom b₀)
    let s := Spec.map (CommRingCat.ofHom (e.toRingHom.comp (residue A)))
    let β := Spec.algebraMap k (ResidueField R)
    let r := Spec.map (CommRingCat.ofHom (residue R))
    let D := Limits.pullback c b
    let d := Limits.pullback.snd c b
    let Q := (I.comap (Limits.pullback.fst c b)).supportComplement
    let q := Q.ι ≫ d
    let bRE := Spec.algebraMap R E
    let bEL := Spec.algebraMap E L
    let bRL := Spec.algebraMap R L
    let cE := Limits.pullback.snd d bRE
    let iE := (pullbackSymmetry q bRE).hom ≫ coefficientModelMap bRE d Q.ι ≫
      (pullbackSymmetry bRE d).hom
    let Wη := Limits.pullback bEL (iE ≫ cE)
    let aη := Limits.pullback.snd bEL (iE ≫ cE) ≫ Limits.pullback.fst q bRE
    let wη := Limits.pullback.fst bEL (iE ≫ cE)
    let cₛ := Limits.pullback.fst s c
    let iₛ := coefficientModelMap s c I.supportComplement.ι
    let Vₛ := Limits.pullback r q
    let Wₛ := Limits.pullback β (iₛ ≫ cₛ)
    let jₛ := coefficientModelMap β cₛ iₛ ≫ (pullbackSymmetry β cₛ).hom
    let Xη := Limits.pullback (Spec.algebraMap F K) g
    let hRL : bRL = bEL ≫ bRE := by
      change Spec.map (CommRingCat.ofHom (algebraMap R L)) =
        Spec.map (CommRingCat.ofHom (algebraMap E L)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R E))
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    ∃ (Ftot : D ≅ D) (F₀ : (Q : Scheme) ≅ Q) (Fη : Wη ≅ Wη) (Fₛ : Vₛ ≅ Vₛ)
      (Jη : Wη ≅ Limits.pullback bRL q) (Jₛ : Vₛ ≅ Wₛ)
      (Eₛ : Limits.pullback cₛ β ≅ Limits.pullback d r)
      (a : (Q : Scheme) ⟶ (I.supportComplement : Scheme)) (P : Wη ⟶ Xη),
      IsPullback q a b (I.supportComplement.ι ≫ c) ∧
      a ≫ I.supportComplement.ι = Q.ι ≫ Limits.pullback.fst c b ∧
      Eₛ.hom ≫ Limits.pullback.snd d r = Limits.pullback.snd cₛ β ∧
      (Jₛ.hom ≫ jₛ) ≫ Eₛ.hom ≫ Limits.pullback.fst d r =
        Limits.pullback.snd r q ≫ Q.ι ∧
      Jₛ.hom ≫ Limits.pullback.fst β (iₛ ≫ cₛ) = Limits.pullback.fst r q ∧
      Jₛ.hom ≫ Limits.pullback.snd β (iₛ ≫ cₛ) ≫
          Limits.pullback.snd s (I.supportComplement.ι ≫ c) = Limits.pullback.snd r q ≫ a ∧
      Jη.hom ≫ Limits.pullback.snd bRL q = aη ∧
      Jη.hom ≫ Limits.pullback.fst bRL q = wη ∧
      aη ≫ Q.ι = descendedOpenEtaInclusion d bRE bRL hRL iE ≫ Limits.pullback.fst d bRL ∧
      F₀.hom ≫ Q.ι = Q.ι ≫ Ftot.hom ∧ F₀.hom ≫ a = a ∧
      Fη.hom ≫ aη = aη ≫ F₀.hom ∧
      Fη.hom ≫ wη = wη ≫ Spec.map (CommRingCat.ofHom α.toRingHom) ∧
      Fₛ.hom ≫ Limits.pullback.snd r q = Limits.pullback.snd r q ≫ F₀.hom ∧
      Fₛ.hom ≫ Jₛ.hom =
        Jₛ.hom ≫ (coefficientBaseChangeIso k (ResidueField R) (iₛ ≫ cₛ) σₛ).hom ∧
      IsPullback wη P (Spec.algebraMap K L) (Limits.pullback.fst (Spec.algebraMap F K) g) ∧
      P ≫ Limits.pullback.snd (Spec.algebraMap F K) g ≫ u = aη ≫ a ∧
      Fη.hom ≫ P = P ≫ (coefficientBaseChangeIso F K g σ).hom ∧
      (∀ (ρ : Gal(L/E)) (γ : Gal(K/F)),
        (∀ z : K, ρ (algebraMap K L z) = algebraMap K L (γ z)) →
        (coefficientBaseChangeIso E L (iE ≫ cE) ρ).hom ≫ P =
          P ≫ (coefficientBaseChangeIso F K g γ).hom) ∧
      type_of% (completedMarkedModelGeometry_with_Picard (L := L)
        R b₀ e c I m hm hI hInj j₀ Jₛ) := by
  intro b s β r D d Q q bRE bEL bRL cE iE Wη aη wη cₛ iₛ Vₛ Wₛ jₛ Xη hRL
  obtain ⟨Ftot, F₀, Fη, Fₛ, Jη, Jₛ, Eₛ, a, P, hQ, ha, hEₛ, hClose, hJₛCoeff,
    hJₛOrig, hJη, hJηCoeff, hOpen, hF₀, hFix, hFηa, hFηw, hFₛ, hFJₛ,
    hP, hPOrig, hPFrob, hPInertia⟩ :=
    exists_originalCompletedMarkedCurveGeometry b₀ e he t τ α ht hτ hα σₛ hσₛ σ hσ hη
      c I g u hu
  have modelGeometry :=
    completedMarkedModelGeometry_with_Picard (L := L) R b₀ e c I m hm hI hInj j₀ Jₛ
  exact ⟨Ftot, F₀, Fη, Fₛ, Jη, Jₛ, Eₛ, a, P, hQ, ha, hEₛ, hClose, hJₛCoeff,
    hJₛOrig, hJη, hJηCoeff, hOpen, hF₀, hFix, hFηa, hFηw, hFₛ, hFJₛ,
    hP, hPOrig, hPFrob, hPInertia, modelGeometry⟩

end AnabelianGeometry.WeightFiltration
