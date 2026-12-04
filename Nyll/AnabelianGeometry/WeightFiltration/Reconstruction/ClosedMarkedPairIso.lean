/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.RelativeCoefficientSpecialization
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart

/-! # The marked closed pair over the original and completed residues -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups

namespace AnabelianGeometry.WeightFiltration

/-- The residue map of the complete valuation is over the original finite
residue field of the chosen place. -/
theorem completedDVR_residueSquare_of_residueMap
    {A R k : Type} [CommRing A] [CommRing R] [IsLocalRing A] [IsLocalRing R] [Field k]
    [Algebra k (IsLocalRing.ResidueField R)]
    (g : A →+* R) [IsLocalHom g] (e : IsLocalRing.ResidueField A ≃+* k)
    (he : (algebraMap k (IsLocalRing.ResidueField R)).comp e.toRingHom =
      IsLocalRing.ResidueField.map g) :
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ Spec.map (CommRingCat.ofHom g) =
      Spec.algebraMap k (IsLocalRing.ResidueField R) ≫
        Spec.map (CommRingCat.ofHom (e.toRingHom.comp (IsLocalRing.residue A))) := by
  have hc : (IsLocalRing.residue R).comp g =
      (algebraMap k (IsLocalRing.ResidueField R)).comp
        (e.toRingHom.comp (IsLocalRing.residue A)) := by
    apply RingHom.ext
    intro x
    change IsLocalRing.residue R (g x) = algebraMap k _ (e (IsLocalRing.residue A x))
    rw [← IsLocalRing.ResidueField.map_residue]
    exact (RingHom.congr_fun he (IsLocalRing.residue A x)).symm
  change Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ Spec.map (CommRingCat.ofHom g) =
    Spec.map (CommRingCat.ofHom (algebraMap k (IsLocalRing.ResidueField R))) ≫
      Spec.map (CommRingCat.ofHom (e.toRingHom.comp (IsLocalRing.residue A)))
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hc]

/-- The closed marked pair over the completed valuation and the geometric
fibre of the original residue pair have identical ambient projections. -/
theorem exists_closedMarkedPairIso_of_residueSquare
    {B C X R D W S T : Scheme} (c : C ⟶ B) (i : X ⟶ C)
    (b : R ⟶ B) (d : D ⟶ R) (p : D ⟶ C) (hD : IsPullback d p b c)
    (j : W ⟶ D) (a : W ⟶ X) (hW : IsPullback (j ≫ d) a b (i ≫ c))
    (hj : j ≫ p = a ≫ i) (u : T ⟶ R) (s : S ⟶ B) (t : T ⟶ S)
    (h : u ≫ b = t ≫ s) :
    let cS := pullback.fst s c
    let iS := coefficientModelMap s c i
    let cT := pullback.snd cS t
    let jT := coefficientModelMap t cS iS ≫ (pullbackSymmetry t cS).hom
    let jU := coefficientModelMap u d j ≫ (pullbackSymmetry u d).hom
    ∃ (E : pullback d u ≅ pullback cS t)
      (J : pullback u (j ≫ d) ≅ pullback t (iS ≫ cS)),
      E.hom ≫ cT = pullback.snd d u ∧
      E.hom ≫ pullback.fst cS t ≫ pullback.snd s c = pullback.fst d u ≫ p ∧
      J.hom ≫ pullback.fst t (iS ≫ cS) = pullback.fst u (j ≫ d) ∧
      J.hom ≫ pullback.snd t (iS ≫ cS) ≫ pullback.snd s (i ≫ c) =
        pullback.snd u (j ≫ d) ≫ a ∧
      jU ≫ E.hom = J.hom ≫ jT ∧
      ∀ (τ : T ≅ T) (hτ : τ.hom ≫ t = t) (A : pullback u (j ≫ d) ≅ pullback u (j ≫ d)),
        A.hom ≫ pullback.fst u (j ≫ d) = pullback.fst u (j ≫ d) ≫ τ.hom →
        A.hom ≫ pullback.snd u (j ≫ d) ≫ a = pullback.snd u (j ≫ d) ≫ a →
        A.hom ≫ J.hom = J.hom ≫ (relativeCoefficientIso t (iS ≫ cS) τ hτ).hom := by
  intro cS iS cT jT jU
  let pcS := pullback.snd s c
  let pcT := pullback.fst cS t
  let pcU := pullback.fst d u
  let cU := pullback.snd d u
  let fS := pullback.fst s (i ≫ c)
  let pxS := pullback.snd s (i ≫ c)
  let fU := pullback.fst u (j ≫ d)
  let pxU := pullback.snd u (j ≫ d)
  let fT := pullback.fst t (iS ≫ cS)
  let pxT := pullback.snd t (iS ≫ cS)
  have hSi : iS ≫ cS = fS := pullback.lift_fst _ _ _
  have hSj : iS ≫ pcS = pxS ≫ i := pullback.lift_snd _ _ _
  have hCU : IsPullback cU (pcU ≫ p) (t ≫ s) c :=
    h ▸ (IsPullback.of_hasPullback d u).flip.paste_vert hD
  have hCT : IsPullback cT (pcT ≫ pcS) (t ≫ s) c :=
    (IsPullback.of_hasPullback cS t).flip.paste_vert (IsPullback.of_hasPullback s c)
  have hXU : IsPullback fU (pxU ≫ a) (t ≫ s) (i ≫ c) :=
    h ▸ (IsPullback.of_hasPullback u (j ≫ d)).paste_vert hW
  have hS : IsPullback (iS ≫ cS) pxS s (i ≫ c) := by
    rw [hSi]
    exact IsPullback.of_hasPullback s (i ≫ c)
  have hXT : IsPullback fT (pxT ≫ pxS) (t ≫ s) (i ≫ c) :=
    (IsPullback.of_hasPullback t (iS ≫ cS)).paste_vert hS
  let E := hCU.isoIsPullback _ _ hCT
  let J := hXU.isoIsPullback _ _ hXT
  have hE₁ : E.hom ≫ cT = cU := hCU.isoIsPullback_hom_fst _ _ hCT
  have hE₂ : E.hom ≫ pcT ≫ pcS = pcU ≫ p := hCU.isoIsPullback_hom_snd _ _ hCT
  have hJ₁ : J.hom ≫ fT = fU := hXU.isoIsPullback_hom_fst _ _ hXT
  have hJ₂ : J.hom ≫ pxT ≫ pxS = pxU ≫ a := hXU.isoIsPullback_hom_snd _ _ hXT
  have hU₁ : jU ≫ cU = fU := by
    change (coefficientModelMap u d j ≫ (pullbackSymmetry u d).hom) ≫ pullback.snd d u = _
    rw [Category.assoc, pullbackSymmetry_hom_comp_snd]
    exact pullback.lift_fst _ _ _
  have hU₂ : jU ≫ pcU = pxU ≫ j := by
    change (coefficientModelMap u d j ≫ (pullbackSymmetry u d).hom) ≫ pullback.fst d u = _
    rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact pullback.lift_snd _ _ _
  have hT₁ : jT ≫ cT = fT := by
    change (coefficientModelMap t cS iS ≫ (pullbackSymmetry t cS).hom) ≫ pullback.snd cS t = _
    rw [Category.assoc, pullbackSymmetry_hom_comp_snd]
    exact pullback.lift_fst _ _ _
  have hT₂ : jT ≫ pcT = pxT ≫ iS := by
    change (coefficientModelMap t cS iS ≫ (pullbackSymmetry t cS).hom) ≫ pullback.fst cS t = _
    rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact pullback.lift_snd _ _ _
  refine ⟨E, J, hE₁, hE₂, hJ₁, hJ₂, ?_, ?_⟩
  · apply hCT.hom_ext
    · rw [Category.assoc, hE₁, hU₁, Category.assoc, hT₁, hJ₁]
    · calc
        (jU ≫ E.hom) ≫ pcT ≫ pcS = (pxU ≫ a) ≫ i := by
          rw [Category.assoc, hE₂, ← Category.assoc, hU₂, Category.assoc, hj, ← Category.assoc]
        _ = (J.hom ≫ jT) ≫ pcT ≫ pcS := by
          have hTComp : jT ≫ pcT ≫ pcS = pxT ≫ pxS ≫ i := by
            rw [← Category.assoc, hT₂, Category.assoc, hSj]
          rw [Category.assoc J.hom, hTComp]
          simpa only [Category.assoc] using congrArg (· ≫ i) hJ₂.symm
  · intro τ hτ A h₁ h₂
    let F := relativeCoefficientIso t (iS ≫ cS) τ hτ
    change A.hom ≫ J.hom = J.hom ≫ F.hom
    apply hXT.hom_ext
    · rw [Category.assoc A.hom, hJ₁, h₁, Category.assoc J.hom,
        relativeCoefficientIso_hom_fst, ← Category.assoc J.hom, hJ₁]
    · rw [Category.assoc A.hom, hJ₂, h₂, Category.assoc J.hom,
        relativeCoefficientIso_hom_snd_assoc, hJ₂]

end AnabelianGeometry.WeightFiltration
