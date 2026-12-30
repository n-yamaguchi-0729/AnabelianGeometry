/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ClosedMarkedPairIso
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FinitePlaceCompleteValuationModel

/-! # The actual proper fibre coefficient squares -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open IsLocalRing

namespace AnabelianGeometry.WeightFiltration

private def properFibreCoefficientIso
    {C S T : Scheme} (f : C ⟶ S) (a : T ⟶ S) (F : C ≅ C) (P : S ≅ S) (Q : T ≅ T)
    (hf : F.hom ≫ f = f ≫ P.hom) (ha : Q.hom ≫ a = a ≫ P.hom) :
    pullback f a ≅ pullback f a := by
  let m := pullback.map f a f a F.hom Q.hom P.hom hf.symm ha.symm
  let : IsIso m := by
    dsimp only [m]
    infer_instance
  exact asIso m

private theorem properFibreCoefficientIso_fst
    {C S T : Scheme} (f : C ⟶ S) (a : T ⟶ S) (F : C ≅ C) (P : S ≅ S) (Q : T ≅ T)
    (hf : F.hom ≫ f = f ≫ P.hom) (ha : Q.hom ≫ a = a ≫ P.hom) :
    (properFibreCoefficientIso f a F P Q hf ha).hom ≫ pullback.fst f a =
      pullback.fst f a ≫ F.hom :=
  pullback.lift_fst _ _ _

private theorem properFibreCoefficientIso_snd
    {C S T : Scheme} (f : C ⟶ S) (a : T ⟶ S) (F : C ≅ C) (P : S ≅ S) (Q : T ≅ T)
    (hf : F.hom ≫ f = f ≫ P.hom) (ha : Q.hom ≫ a = a ≫ P.hom) :
    (properFibreCoefficientIso f a F P Q hf ha).hom ≫ pullback.snd f a =
      pullback.snd f a ≫ Q.hom :=
  pullback.lift_snd _ _ _

/-- A single proper closed fibre comparison intertwines all completed
coefficient automorphisms on the original geometric residue model. -/
theorem exists_fixed_completedProperCoefficientSquares
    {A R E L : Type} [CommRing A] [CommRing R] [IsLocalRing A] [IsLocalRing R]
    [Field E] [Field L] [Algebra E L] [Algebra (ResidueField A) (ResidueField R)]
    (i : A →+* R) [IsLocalHom i] (j : R →+* E)
    (hi : algebraMap (ResidueField A) (ResidueField R) = ResidueField.map i)
    {X : Scheme} (c : X ⟶ Spec (.of A)) :
    let k := ResidueField A
    let κ := ResidueField R
    let b := Spec.map (CommRingCat.ofHom i)
    let a := Spec.map (CommRingCat.ofHom (residue A))
    let s := Spec.map (CommRingCat.ofHom (residue R))
    let β := Spec.algebraMap k κ
    let η := Spec.map (CommRingCat.ofHom ((algebraMap E L).comp j))
    let C := pullback b c
    let B := pullback a c
    let f := pullback.fst b c
    let cₛ := pullback.fst a c
    let p := pullback.snd b c
    let W := pullback β ((𝟙 B) ≫ cₛ)
    ∃ (J : pullback f s ≅ W),
      J.hom ≫ pullback.fst β ((𝟙 B) ≫ cₛ) = pullback.snd f s ∧
      J.hom ≫ pullback.snd β ((𝟙 B) ≫ cₛ) ≫ pullback.snd a c = pullback.fst f s ≫ p ∧
      ∀ (t : R ≃+* R) (τ : E ≃+* E) (α : L ≃+* L) (σ : Gal(κ/k)),
        t.toRingHom.comp i = i →
        τ.toRingHom.comp j = j.comp t.toRingHom →
        α.toRingHom.comp (algebraMap E L) = (algebraMap E L).comp τ.toRingHom →
        σ.toRingEquiv = ResidueField.mapEquiv t →
      ∃ (F : C ≅ C) (Fη : pullback f η ≅ pullback f η) (Fₛ : pullback f s ≅ pullback f s),
        F.hom ≫ p = p ∧
        Fη.hom ≫ pullback.fst f η = pullback.fst f η ≫ F.hom ∧
        Fη.hom ≫ pullback.snd f η =
          pullback.snd f η ≫ Spec.map (CommRingCat.ofHom α.toRingHom) ∧
        Fₛ.hom ≫ pullback.fst f s = pullback.fst f s ≫ F.hom ∧
        Fₛ.hom ≫ J.hom = J.hom ≫ (coefficientBaseChangeIso k κ ((𝟙 B) ≫ cₛ) σ).hom := by
  intro k κ b a s β η C B f cₛ p W
  have hs : s ≫ b = β ≫ a := by
    have h := completedDVR_residueSquare_of_residueMap i (RingEquiv.refl k) (by
      change (algebraMap k κ).comp (RingHom.id k) = ResidueField.map i
      exact (RingHom.comp_id _).trans hi)
    change s ≫ b = β ≫ Spec.map (CommRingCat.ofHom ((RingHom.id k).comp (residue A))) at h
    simpa only [RingHom.id_comp] using h
  have hV : IsPullback (pullback.snd f s) (pullback.fst f s ≫ p) (β ≫ a) c :=
    hs ▸ (IsPullback.of_hasPullback f s).flip.paste_vert (IsPullback.of_hasPullback b c)
  have hB : IsPullback ((𝟙 B) ≫ cₛ) (pullback.snd a c) a c := by
    rw [Category.id_comp]
    exact IsPullback.of_hasPullback a c
  have hW : IsPullback (pullback.fst β ((𝟙 B) ≫ cₛ))
      (pullback.snd β ((𝟙 B) ≫ cₛ) ≫ pullback.snd a c) (β ≫ a) c :=
    (IsPullback.of_hasPullback β ((𝟙 B) ≫ cₛ)).paste_vert hB
  let J := hV.isoIsPullback _ _ hW
  have hJ₁ := hV.isoIsPullback_hom_fst _ _ hW
  have hJ₂ := hV.isoIsPullback_hom_snd _ _ hW
  refine ⟨J, hJ₁, hJ₂, ?_⟩
  intro t τ α σ ht hτ hα hσ
  obtain ⟨hT, hη, hₛ⟩ := completedDVR_fibreCoefficientSquares i j t τ α ht hτ hα
  let T := Scheme.Spec.mapIso t.toCommRingCatIso.op
  let Tη := Scheme.Spec.mapIso α.toCommRingCatIso.op
  let Tₛ := Scheme.Spec.mapIso (ResidueField.mapEquiv t).toCommRingCatIso.op
  let F := relativeCoefficientIso b c T hT
  have hFf := relativeCoefficientIso_hom_fst b c T hT
  have hFp := relativeCoefficientIso_hom_snd b c T hT
  let Fη := properFibreCoefficientIso f η F T Tη hFf hη
  let Fₛ := properFibreCoefficientIso f s F T Tₛ hFf hₛ
  have hFₛ := properFibreCoefficientIso_fst f s F T Tₛ hFf hₛ
  refine ⟨F, Fη, Fₛ, hFp, properFibreCoefficientIso_fst f η F T Tη hFf hη,
    properFibreCoefficientIso_snd f η F T Tη hFf hη, hFₛ, ?_⟩
  apply hW.hom_ext
  · rw [Category.assoc Fₛ.hom, hJ₁, Category.assoc J.hom, coefficientBaseChangeIso_hom_fst,
      ← Category.assoc J.hom, hJ₁, properFibreCoefficientIso_snd]
    change pullback.snd f s ≫ Spec.map (CommRingCat.ofHom (ResidueField.mapEquiv t).toRingHom) = _
    rw [← hσ]
  · rw [Category.assoc Fₛ.hom, hJ₂, ← Category.assoc Fₛ.hom, hFₛ,
      Category.assoc, hFp, Category.assoc J.hom,
      ← Category.assoc (coefficientBaseChangeIso k κ ((𝟙 B) ≫ cₛ) σ).hom,
      coefficientBaseChangeIso_hom_snd, hJ₂]

end AnabelianGeometry.WeightFiltration
