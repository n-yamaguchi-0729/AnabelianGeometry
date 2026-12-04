/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FixedCompletedLiteralGenericAction
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FixedCompletedMarkedResidueSquare
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalCompletedGenericProjection

/-! # The two original coefficient actions on a fixed completed marked pair -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups IsLocalRing

namespace AnabelianGeometry.WeightFiltration

/-- One pair of geometric comparisons works for every compatible generic
and residue coefficient automorphism. The actions on both geometric fibres
project to the same action on the completed relative marked open. -/
theorem exists_fixed_completedMarkedPairActions
    {A R F K E L : Type} [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R]
    [Field F] [Field K] [Field E] [Field L] [Algebra A F] [Algebra F K] [Algebra K L]
    [Algebra R E] [Algebra E L] [Algebra R L] [IsScalarTower R E L]
    [Algebra (ResidueField A) (ResidueField R)]
    (i : A →+* R) [IsLocalHom i]
    (hₛ : algebraMap (ResidueField A) (ResidueField R) = ResidueField.map i)
    (hη : Spec.algebraMap R L ≫ Spec.map (CommRingCat.ofHom i) =
      Spec.algebraMap K L ≫ Spec.algebraMap F K ≫ Spec.algebraMap A F)
    {C X : Scheme} (c : C ⟶ Spec (.of A)) (I : C.IdealSheafData)
    (f : X ⟶ Spec (.of F)) (u : X ⟶ (I.supportComplement : Scheme))
    (hu : IsPullback f u (Spec.algebraMap A F) (I.supportComplement.ι ≫ c)) :
    let k := ResidueField A
    let κ := ResidueField R
    let b := Spec.map (CommRingCat.ofHom i)
    let d := pullback.snd c b
    let D := pullback c b
    let Q := (I.comap (pullback.fst c b)).supportComplement
    let q := Q.ι ≫ d
    let s := Spec.map (CommRingCat.ofHom (residue A))
    let sR := Spec.map (CommRingCat.ofHom (residue R))
    let cₛ := pullback.fst s c
    let iₛ := coefficientModelMap s c I.supportComplement.ι
    let βₛ := Spec.algebraMap k κ
    let Vₛ := pullback βₛ (iₛ ≫ cₛ)
    let Wₛ := pullback sR q
    let jW := coefficientModelMap sR d Q.ι ≫ (pullbackSymmetry sR d).hom
    let jV := coefficientModelMap βₛ cₛ iₛ ≫ (pullbackSymmetry βₛ cₛ).hom
    let η := Spec.algebraMap R L
    let β := Spec.algebraMap F K
    let Wη := pullback η q
    let Vη := pullback β f
    ∃ (B : pullback d sR ≅ pullback cₛ βₛ) (J : Wₛ ≅ Vₛ) (P : Wη ⟶ Vη),
      B.hom ≫ pullback.snd cₛ βₛ = pullback.snd d sR ∧
      J.hom ≫ jV = jW ≫ B.hom ∧
      IsPullback (pullback.fst η q) P (Spec.algebraMap K L) (pullback.fst β f) ∧
      ∀ (σ : Gal(K/F)) (ν : Gal(κ/k)) (t : R ≃+* R) (τ : E ≃+* E) (α : L ≃+* L),
        t.toRingHom.comp i = i →
        ν.toRingEquiv = ResidueField.mapEquiv t →
        τ.toRingHom.comp (algebraMap R E) = (algebraMap R E).comp t.toRingHom →
        α.toRingHom.comp (algebraMap E L) = (algebraMap E L).comp τ.toRingHom →
        α.toRingHom.comp (algebraMap K L) = (algebraMap K L).comp σ.toRingHom →
      ∃ (FD : D ≅ D) (F₀ : (Q : Scheme) ≅ Q) (Fₛ : Wₛ ≅ Wₛ) (Fη : Wη ≅ Wη),
        F₀.hom ≫ Q.ι = Q.ι ≫ FD.hom ∧
        Fₛ.hom ≫ pullback.snd sR q = pullback.snd sR q ≫ F₀.hom ∧
        Fη.hom ≫ pullback.snd η q = pullback.snd η q ≫ F₀.hom ∧
        Fₛ.hom ≫ J.hom = J.hom ≫ (coefficientBaseChangeIso k κ (iₛ ≫ cₛ) ν).hom ∧
        Fη.hom ≫ P = P ≫ (coefficientBaseChangeIso F K f σ).hom := by
  intro k κ b d D Q q s sR cₛ iₛ βₛ Vₛ Wₛ jW jV η β Wη Vη
  have hRes : (algebraMap k κ).comp (RingEquiv.refl k).toRingHom = ResidueField.map i :=
    (RingHom.comp_id _).trans hₛ
  obtain ⟨a, B, J, hQ, _, _, hB, _, hJ, hResidue⟩ :=
    exists_fixed_completedMarkedResidueSquare i (RingEquiv.refl k) hRes c I
  obtain ⟨P, hP, _, hGeneric⟩ := exists_originalCompletedGenericFibreProjection
    (I.supportComplement.ι ≫ c) b (Spec.algebraMap A F) η β (Spec.algebraMap K L)
    hη q a hQ f u hu
  refine ⟨B, J, P, hB, hJ.symm, hP, ?_⟩
  intro σ ν t τ α ht hν hτ hα hσ
  obtain ⟨F', F₀, Fₛ, _, _, hF₀ι, hF₀q, hF₀a, hFₛ, hFₛJ⟩ := hResidue t ht ν hν
  obtain ⟨Fη, hFη, hFηBase⟩ :=
    exists_fixed_completedLiteralGenericAction t τ α hτ hα q F₀ hF₀q
  let Tη := Scheme.Spec.mapIso α.toCommRingCatIso.op
  let T := Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op
  have hT : T.hom ≫ β = β := by
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap F K)) = _
    have hσF : σ.toRingHom.comp (algebraMap F K) = algebraMap F K := RingHom.ext σ.commutes
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hσF]
  have hTη : Tη.hom ≫ Spec.algebraMap K L = Spec.algebraMap K L ≫ T.hom := by
    change Spec.map (CommRingCat.ofHom α.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K L)) =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, hσ]
  have hFηa : Fη.hom ≫ pullback.snd η q ≫ a = pullback.snd η q ≫ a := by
    rw [← Category.assoc, hFη, Category.assoc, hF₀a]
  have hSpecial := hGeneric Tη T hT hTη Fη hFηBase hFηa
  have hIso : (relativeCoefficientIso β f T hT).hom = (coefficientBaseChangeIso F K f σ).hom := by
    apply pullback.hom_ext
    · rw [relativeCoefficientIso_hom_fst, coefficientBaseChangeIso_hom_fst]
      rfl
    · rw [relativeCoefficientIso_hom_snd, coefficientBaseChangeIso_hom_snd]
  exact ⟨F', F₀, Fₛ, Fη, hF₀ι, hFₛ, hFη, hFₛJ,
    hSpecial.trans (congrArg (P ≫ ·) hIso)⟩

end AnabelianGeometry.WeightFiltration
