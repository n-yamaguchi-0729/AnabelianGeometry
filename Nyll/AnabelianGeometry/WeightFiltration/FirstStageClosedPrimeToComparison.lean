/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRClosedAbelian
public import Nyll.AnabelianGeometry.WeightFiltration.AbelianProSigmaIsoSquare
public import Nyll.AnabelianGeometry.WeightFiltration.PointedCoverArithmeticGeometricSquare
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenCoverSquareBoundary
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback

/-! # The prime-to-characteristic comparison on the original first-stage cover -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

open EtaleFundamentalGroups

/-- A nonempty open fibre of a geometrically integral model is integral. -/
theorem relative_open_fibre_integral
    {C U B : Scheme} (c : C ⟶ B) [GeometricallyIntegral c]
    (i : U ⟶ C) [IsOpenImmersion i] {K : Type} [Field K] (b : Spec (.of K) ⟶ B)
    [Nonempty (pullback b (i ≫ c) : Scheme)] :
    IsIntegral (pullback b (i ≫ c) : Scheme) := by
  let m := coefficientModelMap b c i
  have h := coefficientBaseChange_isPullback b c i
  let : IsIntegral (pullback b c : Scheme) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (pullback.fst b c)
  let : IsOpenImmersion m :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) h.flip inferInstance
  exact isIntegral_of_isOpenImmersion m

/-- Both actual fibres of a compactified first-stage cover agree with
the relative cover on abelian pro-Sigma quotients. -/
theorem abelianProSigmaMap_firstStage_fibres_bijective
    {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Algebra E L]
    (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [HenselianRing R (IsLocalRing.maximalIdeal R)]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsAlgClosed (IsLocalRing.ResidueField R)]
    [Algebra R L] [IsScalarTower R E L]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
    {C Z : Scheme} [IsIntegral C] [IsIntegral Z] [IsNormalIntegral Z]
    (c : C ⟶ Spec (.of R)) (O : C.Opens) [Nonempty O]
    (hboundary : ((Set.range O.ι)ᶜ).Nonempty)
    (V : FiniteEtale (O : Scheme)) [IsConnected V]
    (n : Z ⟶ C) [IsFinite n] [IsProper (n ≫ c)] [SmoothOfRelativeDimension 1 (n ≫ c)]
    [GeometricallyConnected (n ≫ c)]
    (i : V.left ⟶ Z) [IsOpenImmersion i] (hPB : IsPullback i V.hom n O.ι)
    (I : Z.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ n ≫ c)]
    (hRange : Set.range i = (I.support : Set Z)ᶜ)
    [Nonempty (pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme)]
    [Nonempty (pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
      (O.ι ≫ c) : Scheme)]
    (sigma : Set ℕ) (hpSigma : p ∉ sigma) :
    let s := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    let η := Spec.algebraMap R L
    let Xₛ := pullback s (O.ι ≫ c)
    let Xη := pullback η (O.ι ≫ c)
    let b := pullback.snd s (O.ι ≫ c)
    let bη := pullback.snd η (O.ι ≫ c)
    (∀ [ConnectedSpace Xₛ] (W : FiniteEtale Xₛ) [IsConnected W]
      (J : W ≅ (FiniteEtale.pullback b).obj V)
      {Ω : Type} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ W.left),
      Function.Bijective (AbelianProSigmaQuotient.map sigma
        (fundamentalGroupHom (J.hom.left ≫ pullback.fst V.hom b) y))) ∧
    (∀ [ConnectedSpace Xη] (W : FiniteEtale Xη) [IsConnected W]
      (J : W ≅ (FiniteEtale.pullback bη).obj V)
      {Ω : Type} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ W.left),
      Function.Bijective (AbelianProSigmaQuotient.map sigma
        (fundamentalGroupHom (J.hom.left ≫ pullback.fst V.hom bη) y))) := by
  intro s η Xₛ Xη b bη
  let : IsIntegral (O : Scheme) := isIntegral_of_isOpenImmersion O.ι
  let : ConnectedSpace V.left := connectedSpace_left_of_isConnected V
  let : IsFiniteEtale V.hom := V.prop
  let : PreconnectedSpace (((Functor.fromPUnit (O : Scheme)).obj V.right) : Scheme) :=
    inferInstanceAs (PreconnectedSpace (O : Scheme))
  let : Nonempty (((Functor.id Scheme).obj V.left) : Scheme) :=
    inferInstanceAs (Nonempty V.left)
  let : Surjective V.hom := IsFiniteEtale.surjective V.hom
  let d := n ≫ c
  let g : (O : Scheme) ⟶ Spec (.of R) := O.ι ≫ c
  let U := i.opensRange
  let e : V.left ≅ (U : Scheme) := i.isoOpensRange
  have hU : (U : Set Z) = (I.support : Set Z)ᶜ := hRange
  let : Nonempty U := Nonempty.map e.hom inferInstance
  let : IsIntegral (U : Scheme) := isIntegral_of_isOpenImmersion U.ι
  have he : e.hom ≫ (U.ι ≫ d) = V.hom ≫ g := by
    rw [← Category.assoc, i.isoOpensRange_hom_ι]
    change i ≫ n ≫ c = V.hom ≫ O.ι ≫ c
    rw [← Category.assoc, ← Category.assoc V.hom, hPB.w]
  have hn := surjective_finite_extension_of_open_square O.ι V.hom V.hom.surjective i n hPB.w
  have hI : Nonempty I.subscheme := by
    obtain ⟨a, ha⟩ := hboundary
    obtain ⟨z, hz⟩ := hn a
    have hz' : z ∉ Set.range i := by
      rintro ⟨t, rfl⟩
      apply ha
      refine ⟨V.hom t, ?_⟩
      exact ((congrArg (fun f : V.left ⟶ C => f t) hPB.w).symm).trans hz
    have hzI : z ∈ Set.range I.subschemeι := by
      rw [I.range_subschemeι]
      rwa [hRange, Set.notMem_compl_iff] at hz'
    obtain ⟨z', _⟩ := hzI
    exact ⟨z'⟩
  let : Nonempty I.subscheme := hI
  let : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian d
  let : Smooth d := SmoothOfRelativeDimension.smooth 1 d
  let : GeometricallyIntegral d := Smooth.geometricallyIntegral_of_geometricallyConnected d
  have hNonempty {B₀ : Scheme} (φ : B₀ ⟶ Spec (.of R)) [Nonempty (pullback φ g : Scheme)] :
      Nonempty (pullback φ (U.ι ≫ d) : Scheme) := by
    let Y := pullback φ g
    let q := pullback.snd φ g
    let Vφ := (FiniteEtale.pullback q).obj V
    let x := Classical.choice (inferInstance : Nonempty (Y : Scheme))
    obtain ⟨z, hz⟩ := V.hom.surjective (q x)
    obtain ⟨w, _, _⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := V.hom) (g := q) z x hz
    obtain ⟨eφ, _, _⟩ := exists_commonCover_model_baseChange φ g (U.ι ≫ d)
      V Vφ (Iso.refl _) e he
    exact ⟨eφ.hom w⟩
  let : Nonempty (pullback s (U.ι ≫ d) : Scheme) := hNonempty s
  let : IsIntegral (pullback s (U.ι ≫ d) : Scheme) := relative_open_fibre_integral d U.ι s
  let : Nonempty (pullback η (U.ι ≫ d) : Scheme) := hNonempty η
  let : IsIntegral (pullback η (U.ι ≫ d) : Scheme) := relative_open_fibre_integral d U.ι η
  let Yₛ := pullback s (U.ι ≫ d)
  let Yη := pullback η (U.ι ≫ d)
  let yₛ := Yₛ.genericExtensionMorphism (SeparableClosure Yₛ.functionField)
  let yη := Yη.genericExtensionMorphism (SeparableClosure Yη.functionField)
  refine ⟨?_, ?_⟩
  · intro hConn W hW J Ω hΩ hSep y
    let : ConnectedSpace W.left := connectedSpace_left_of_isConnected W
    obtain ⟨eₛ, heₛ, _⟩ := exists_commonCover_model_baseChange s g (U.ι ≫ d) V W J e he
    let f : W.left ⟶ V.left := J.hom.left ≫ pullback.fst V.hom b
    let f' : Yₛ ⟶ (U : Scheme) := pullback.snd s (U.ι ≫ d)
    have H := (abelianProSigmaMap_markedCompleteDVR_fibres_bijective
      R p d I U hU yη (y ≫ eₛ.hom) sigma hpSigma).1
    exact abelianProSigmaMap_bijective_of_iso_square
      (X := W.left) (Y := V.left) (X' := Yₛ) (Y' := (U : Scheme))
      f f' eₛ e heₛ.symm y sigma H
  · intro hConn W hW J Ω hΩ hSep y
    let : ConnectedSpace W.left := connectedSpace_left_of_isConnected W
    obtain ⟨eη, heη, _⟩ := exists_commonCover_model_baseChange η g (U.ι ≫ d) V W J e he
    let f : W.left ⟶ V.left := J.hom.left ≫ pullback.fst V.hom bη
    let f' : Yη ⟶ (U : Scheme) := pullback.snd η (U.ι ≫ d)
    have H := (abelianProSigmaMap_markedCompleteDVR_fibres_bijective
      R p d I U hU (y ≫ eη.hom) yₛ sigma hpSigma).2
    exact abelianProSigmaMap_bijective_of_iso_square
      (X := W.left) (Y := V.left) (X' := Yη) (Y' := (U : Scheme))
      f f' eη e heη.symm y sigma H

/-- A complete DVR's prime-to-characteristic comparison applies to the
actual pullback of a compactified pointed first-stage cover. -/
theorem abelianProSigmaMap_firstStage_closed_bijective
    {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Algebra E L]
    (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [HenselianRing R (IsLocalRing.maximalIdeal R)]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsAlgClosed (IsLocalRing.ResidueField R)]
    [Algebra R L] [IsScalarTower R E L]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
    {C Z : Scheme} [IsIntegral C] [IsIntegral Z] [IsNormalIntegral Z]
    (c : C ⟶ Spec (.of R)) (O : C.Opens) [Nonempty O]
    (hboundary : ((Set.range O.ι)ᶜ).Nonempty)
    (V : FiniteEtale (O : Scheme)) [IsConnected V]
    (n : Z ⟶ C) [IsFinite n] [IsProper (n ≫ c)] [SmoothOfRelativeDimension 1 (n ≫ c)]
    [GeometricallyConnected (n ≫ c)]
    (i : V.left ⟶ Z) [IsOpenImmersion i] (hPB : IsPullback i V.hom n O.ι)
    (I : Z.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ n ≫ c)]
    (hRange : Set.range i = (I.support : Set Z)ᶜ)
    [Nonempty (pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme)] :
    let s := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    let Xₛ := pullback s (O.ι ≫ c)
    let b := pullback.snd s (O.ι ≫ c)
    ∀ [ConnectedSpace Xₛ] (W : FiniteEtale Xₛ) [IsConnected W]
      (J : W ≅ (FiniteEtale.pullback b).obj V)
      {Ω : Type} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ W.left)
      (sigma : Set ℕ), p ∉ sigma →
    Function.Bijective (AbelianProSigmaQuotient.map sigma
      (fundamentalGroupHom (J.hom.left ≫ pullback.fst V.hom b) y)) := by
  intro s Xₛ b hConn W hW J Ω hΩ hSep y sigma hpSigma
  let : Nonempty (pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
      (O.ι ≫ c) : Scheme) := inferInstanceAs (Nonempty Xₛ)
  exact (abelianProSigmaMap_firstStage_fibres_bijective (L := L) R p c O hboundary V
    n i hPB I hRange sigma hpSigma).1 W J y

end AnabelianGeometry.WeightFiltration
