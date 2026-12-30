module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.FiniteRationalModelProjectiveDescent
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.GenusZeroFiniteModelRadicalExtension
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.MatchedFiniteModelNormalization
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.ScalarExtendedBoundaryMatching

/-! # Matched normalized finite models over the common field of cusp roots -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace AlgebraicGeometry.SmoothProperCurve
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.ProjectiveLine

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem configurationScalarExtension_normalizingTriple
    (E L : Type) [Field E] [Field L] [Algebra E L]
    (s : Finset (Projectivization E (E × E))) (a b d : s)
    (ha : a.val = affinePoint 0) (hb : b.val = infinityPoint) (hd : d.val = affinePoint 1) :
    let r := configurationScalarExtensionLabels E L s
    (r a).val = affinePoint 0 ∧ (r b).val = infinityPoint ∧ (r d).val = affinePoint 1 := by
  intro r
  exact ⟨(configurationScalarExtensionLabels_of_affinePoint E L s a 0 ha).trans
      (congrArg affinePoint (map_zero (algebraMap E L))),
    configurationScalarExtensionLabels_of_infinityPoint E L s b hb,
    (configurationScalarExtensionLabels_of_affinePoint E L s d 1 hd).trans
      (congrArg affinePoint (map_one (algebraMap E L)))⟩

/-- Normalized finite models with a common field containing the required cusp roots. -/
def MatchedFiniteModelRadicalData
    (k κ : Type) [Field k] [CharZero k] [Field.FG k] [Field κ] [Algebra k κ]
    [IsGalois k κ] [IsAlgClosed κ] [IsSepClosure k κ]
    (E : FiniteGaloisIntermediateField k κ)
    (m : ℕ)
    {C D : Scheme} (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    (U : C.Opens) (V : D.Opens)
    (M : GenusZeroFiniteRationalModel k E c U) (N : GenusZeroFiniteRationalModel k E d V)
    (τ : (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (finiteRationalModelBoundaryChart k E κ (U.ι ≫ c) M.labels M.openIso M.openBase) ≃
      (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (finiteRationalModelBoundaryChart k E κ (V.ι ≫ d) N.labels N.openIso N.openBase)) : Prop :=
    let σ := finiteRationalModelBoundaryMatching k E κ c d U V M N τ
    ∃ (M' : GenusZeroFiniteRationalModel k E c U) (N' : GenusZeroFiniteRationalModel k E d V)
      (r : M.labels ≃ M'.labels) (s : N.labels ≃ N'.labels) (σ' : M'.labels ≃ N'.labels)
      (F G : (E × E) ≃ₗ[E] (E × E)) (t : Fin 3 ↪ M.labels),
      M'.properIso = M.properIso ≪≫ pairLinearCoordinateIso F ∧
      N'.properIso = N.properIso ≪≫ pairLinearCoordinateIso G ∧
      (∀ j : M.labels, projectiveLinearEquiv F j.val = (r j).val) ∧
      (∀ j : N.labels, projectiveLinearEquiv G j.val = (s j).val) ∧
      (∀ j : M.labels, σ' (r j) = s (σ j)) ∧
      ∃ (L : FiniteGaloisIntermediateField k κ) (hEL : E ≤ L),
        let i := IntermediateField.inclusion ((FiniteGaloisIntermediateField.le_iff E L).mp hEL)
        let _A : Algebra E L := i.toRingHom.toAlgebra
        let _T : IsScalarTower k E L :=
          IsScalarTower.of_algebraMap_eq (fun a => (i.commutes a).symm)
        let _Tκ : IsScalarTower E L κ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
        let _hChar : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
        let _hFG : Field.FG L :=
          FieldTheory.fg_of_finiteDimensional k L (inferInstance : Field.FG k)
        let _hLκ : IsAlgClosure L κ :=
          ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) (L := L) (A := κ)⟩
        let _hSepL : IsSepClosure L κ := inferInstance
        let _hFE : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k L))) :=
          constantField_specMap_isFiniteEtale k L
        let ML := GenusZeroFiniteRationalModel.scalarExtension k E L c U M'
        let NL := GenusZeroFiniteRationalModel.scalarExtension k E L d V N'
        let σL := configurationScalarExtensionMatching E L σ'
        let tL : Fin 3 ↪ ML.labels := t.trans (r.trans
          (configurationScalarExtensionLabels E L M'.labels)).toEmbedding
        HasEnoughRootsOfUnity L m ∧
        (∀ z : κ, z ^ m = 1 → z ∈ L.toIntermediateField) ∧
        (∀ x : Projectivization L (L × L), x ∈ ML.labels ∨ x ∈ NL.labels → x.rep.2 ≠ 0 →
          ∃ z : L, z ^ m = x.rep.1 / x.rep.2) ∧
        (tL 0).val = affinePoint 0 ∧ (tL 1).val = infinityPoint ∧ (tL 2).val = affinePoint 1 ∧
        (σL (tL 0)).val = affinePoint 0 ∧ (σL (tL 1)).val = infinityPoint ∧
        (σL (tL 2)).val = affinePoint 1

/-- The original geometric matching chooses the same three normalization
labels on both models. The common radical field retains these actual
normalized models, their literal scalar-extended matching, and both triples. -/
theorem exists_matchedFiniteModels_normalizedRadicalExtension
    (k κ : Type) [Field k] [CharZero k] [Field.FG k] [Field κ] [Algebra k κ]
    [IsGalois k κ] [IsAlgClosed κ] [IsSepClosure k κ]
    (E : FiniteGaloisIntermediateField k κ) [Infinite E]
    (m : ℕ) [NeZero m] [HasEnoughRootsOfUnity κ m]
    {C D : Scheme} (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    (U : C.Opens) (V : D.Opens)
    (M : GenusZeroFiniteRationalModel k E c U) (N : GenusZeroFiniteRationalModel k E d V)
    (τ : (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (finiteRationalModelBoundaryChart k E κ (U.ι ≫ c) M.labels M.openIso M.openBase) ≃
      (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (finiteRationalModelBoundaryChart k E κ (V.ι ≫ d) N.labels N.openIso N.openBase)) :
    MatchedFiniteModelRadicalData k κ E m c d U V M N τ := by
  unfold MatchedFiniteModelRadicalData
  intro σ
  obtain ⟨t⟩ := nonempty_genusZeroFiniteRationalModel_orderedTriple k E c U M
  have h01 : t 0 ≠ t 1 := t.injective.ne (by decide)
  have h21 : t 2 ≠ t 1 := t.injective.ne (by decide)
  have h20 : t 2 ≠ t 0 := t.injective.ne (by decide)
  obtain ⟨M', N', r, s, σ', F, G, hFM, hGN, hF, hG, hσ, h0, hinf, h1, h0', hinf', h1'⟩ :=
    exists_genusZeroFiniteRationalModel_matchedNormalization k E c d U V M N σ
      (t 0) (t 1) (t 2) h01 h21 h20
  refine ⟨M', N', r, s, σ', F, G, t, hFM, hGN, hF, hG, hσ, ?_⟩
  obtain ⟨L, hEL, hEnough, hμ, hRoots⟩ :=
    exists_finiteGalois_genusZeroFiniteRationalModelRadicalExtension k κ E m c d U V M' N'
  refine ⟨L, hEL, ?_⟩
  intro i A T Tκ hChar hFG hLκ hSepL hFE ML NL σL tL
  obtain ⟨h0L, hinfL, h1L⟩ := configurationScalarExtension_normalizingTriple E L M'.labels
    (r (t 0)) (r (t 1)) (r (t 2)) h0 hinf h1
  obtain ⟨h0L', hinfL', h1L'⟩ := configurationScalarExtension_normalizingTriple E L N'.labels
    (σ' (r (t 0))) (σ' (r (t 1))) (σ' (r (t 2))) h0' hinf' h1'
  have hMatch (j : Fin 3) : σL (tL j) =
      configurationScalarExtensionLabels E L N'.labels (σ' (r (t j))) :=
    configurationScalarExtensionMatching_apply E L σ' (r (t j))
  exact ⟨hEnough, hμ, hRoots, h0L, hinfL, h1L,
    (congrArg Subtype.val (hMatch 0)).trans h0L',
    (congrArg Subtype.val (hMatch 1)).trans hinfL',
    (congrArg Subtype.val (hMatch 2)).trans h1L'⟩

end AnabelianGeometry.WeightFiltration
