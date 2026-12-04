/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalCompletedMarkedResidueSquare

/-! # The residue action on the completed marked model -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups AnabelianGeometry.ArithmeticIsomorphisms IsLocalRing

namespace AnabelianGeometry.WeightFiltration

/-- The original and completed closed marked models are compared once.
Every compatible ring and residue automorphism acts on this fixed comparison. -/
theorem exists_fixed_completedMarkedResidueSquare
    {A R k : Type} [CommRing A] [CommRing R] [IsLocalRing A] [IsLocalRing R] [Field k]
    [Algebra k (ResidueField R)]
    (i : A →+* R) [IsLocalHom i] (e : ResidueField A ≃+* k)
    (he : (algebraMap k (ResidueField R)).comp e.toRingHom = ResidueField.map i)
    {C : Scheme} (c : C ⟶ Spec (.of A)) (I : C.IdealSheafData) :
    let b := Spec.map (CommRingCat.ofHom i)
    let s := Spec.map (CommRingCat.ofHom (e.toRingHom.comp (residue A)))
    let t := Spec.algebraMap k (ResidueField R)
    let u := Spec.map (CommRingCat.ofHom (residue R))
    let O := I.supportComplement
    let D := pullback c b
    let p := pullback.fst c b
    let d := pullback.snd c b
    let Q := (I.comap p).supportComplement
    let q := Q.ι ≫ d
    let cₛ := pullback.fst s c
    let iₛ := coefficientModelMap s c O.ι
    let V := pullback u q
    let W := pullback t (iₛ ≫ cₛ)
    let jV := coefficientModelMap u d Q.ι ≫ (pullbackSymmetry u d).hom
    let jW := coefficientModelMap t cₛ iₛ ≫ (pullbackSymmetry t cₛ).hom
    ∃ (a : (Q : Scheme) ⟶ (O : Scheme))
        (E : pullback d u ≅ pullback cₛ t) (J : V ≅ W),
      IsPullback q a b (O.ι ≫ c) ∧ a ≫ O.ι = Q.ι ≫ p ∧
      jV ≫ pullback.fst d u = pullback.snd u q ≫ Q.ι ∧
      E.hom ≫ pullback.snd cₛ t = pullback.snd d u ∧
      J.hom ≫ pullback.fst t (iₛ ≫ cₛ) = pullback.fst u q ∧
      jV ≫ E.hom = J.hom ≫ jW ∧
      ∀ (τ : R ≃+* R), τ.toRingHom.comp i = i →
      ∀ (σ : Gal(ResidueField R/k)), σ.toRingEquiv = ResidueField.mapEquiv τ →
      let T := Scheme.Spec.mapIso τ.toCommRingCatIso.op
      ∃ (F : D ≅ D) (F₀ : (Q : Scheme) ≅ Q) (Fₛ : V ≅ V),
        F.hom ≫ p = p ∧ F.hom ≫ d = d ≫ T.hom ∧
        F₀.hom ≫ Q.ι = Q.ι ≫ F.hom ∧ F₀.hom ≫ q = q ≫ T.hom ∧ F₀.hom ≫ a = a ∧
        Fₛ.hom ≫ pullback.snd u q = pullback.snd u q ≫ F₀.hom ∧
        Fₛ.hom ≫ J.hom = J.hom ≫ (coefficientBaseChangeIso k (ResidueField R) (iₛ ≫ cₛ) σ).hom := by
  intro b s t u O D p d Q q cₛ iₛ V W jV jW
  obtain ⟨_, _, a, hQ, _, _, _, ha, _, _⟩ :=
    exists_markedOpen_relativeCoefficientPullback c b I (Iso.refl _) (Category.id_comp b)
  have hSq : u ≫ b = t ≫ s := completedDVR_residueSquare_of_residueMap i e he
  have hD : IsPullback d p b c := (IsPullback.of_hasPullback c b).flip
  obtain ⟨E, J, hE, _, hJ, _, hPair, hAct⟩ :=
    exists_closedMarkedPairIso_of_residueSquare c O.ι b d p hD Q.ι a hQ ha.symm u s t hSq
  have hjV : jV ≫ pullback.fst d u = pullback.snd u q ≫ Q.ι := by
    change (coefficientModelMap u d Q.ι ≫ (pullbackSymmetry u d).hom) ≫ pullback.fst d u = _
    rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact pullback.lift_snd _ _ _
  refine ⟨a, E, J, hQ, ha, hjV, hE, hJ, hPair, ?_⟩
  intro τ hτ σ hσ T
  have hTb : T.hom ≫ b = b := by
    change Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ Spec.map (CommRingCat.ofHom i) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hτ]
  let S := Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op
  have hSu : S.hom ≫ u = u ≫ T.hom := by
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (residue R)) =
      Spec.map (CommRingCat.ofHom (residue R)) ≫ Spec.map (CommRingCat.ofHom τ.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    apply congrArg (fun f : R →+* ResidueField R => Spec.map (CommRingCat.ofHom f))
    apply RingHom.ext
    intro x
    change σ (residue R x) = residue R (τ x)
    rw [show σ (residue R x) = ResidueField.mapEquiv τ (residue R x) from
      RingEquiv.congr_fun hσ (residue R x), ResidueField.mapEquiv_apply, ResidueField.map_residue]
    rfl
  have hSt : S.hom ≫ t = t := by
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (ResidueField R))) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg (fun f : k →+* ResidueField R => Spec.map (CommRingCat.ofHom f))
    exact RingHom.ext σ.commutes
  obtain ⟨F, F₀, a', _, hFp, hFd, hF₀, ha', hF₀a, hF₀q⟩ :=
    exists_markedOpen_relativeCoefficientPullback c b I T hTb
  have haa : a' = a := (cancel_mono O.ι).mp (ha'.trans ha.symm)
  rw [haa] at hF₀a
  obtain ⟨Fₛ, _, hFₛ₁, hFₛ₂, _, _, _⟩ :=
    exists_relativeCoefficientIteratedFibreIso b u (O.ι ≫ c) q a hQ T hTb S hSu F₀ hF₀q hF₀a
  have hBaseAct : (relativeCoefficientIso t (iₛ ≫ cₛ) S hSt).hom =
      (coefficientBaseChangeIso k (ResidueField R) (iₛ ≫ cₛ) σ).hom := by
    apply pullback.hom_ext
    · rw [relativeCoefficientIso_hom_fst, coefficientBaseChangeIso_hom_fst]
      rfl
    · rw [relativeCoefficientIso_hom_snd, coefficientBaseChangeIso_hom_snd]
  have hFa : Fₛ.hom ≫ pullback.snd u q ≫ a = pullback.snd u q ≫ a := by
    rw [← Category.assoc, hFₛ₂, Category.assoc, hF₀a]
  have hFJ := hAct S hSt Fₛ hFₛ₁ hFa
  rw [hBaseAct] at hFJ
  exact ⟨F, F₀, Fₛ, hFp, hFd, hF₀, hF₀q, hF₀a, hFₛ₂, hFJ⟩

end AnabelianGeometry.WeightFiltration
