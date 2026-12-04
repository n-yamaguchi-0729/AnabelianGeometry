/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRResidueCharZeroFibreMaps
public import Nyll.AnabelianGeometry.WeightFiltration.AbelianProSigmaIsoSquare
public import Nyll.AnabelianGeometry.WeightFiltration.PointedCoverArithmeticGeometricSquare
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenCoverSquareBoundary
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Nyll.EtaleFundamentalGroups.GaloisCovers.RelativeResidueCharZeroOpenCovers

/-! # Residue-characteristic-zero abelian comparison on the original first-stage cover -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

open EtaleFundamentalGroups

private theorem relative_open_fibre_integral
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
theorem abelianProSigmaMap_firstStage_fibres_bijective_residueCharZero
    {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Algebra E L]
    (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [HenselianRing R (IsLocalRing.maximalIdeal R)]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsAlgClosed (IsLocalRing.ResidueField R)]
    [Algebra R L] [IsScalarTower R E L]
    [CharZero (IsLocalRing.ResidueField R)]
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
    (sigma : Set ℕ) :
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
    have H := (abelianProSigmaMap_markedCompleteDVR_fibres_bijective_residueCharZero
      R d I U hU yη (y ≫ eₛ.hom) sigma).1
    exact abelianProSigmaMap_bijective_of_iso_square
      (X := W.left) (Y := V.left) (X' := Yₛ) (Y' := (U : Scheme))
      f f' eₛ e heₛ.symm y sigma H
  · intro hConn W hW J Ω hΩ hSep y
    let : ConnectedSpace W.left := connectedSpace_left_of_isConnected W
    obtain ⟨eη, heη, _⟩ := exists_commonCover_model_baseChange η g (U.ι ≫ d) V W J e he
    let f : W.left ⟶ V.left := J.hom.left ≫ pullback.fst V.hom bη
    let f' : Yη ⟶ (U : Scheme) := pullback.snd η (U.ι ≫ d)
    have H := (abelianProSigmaMap_markedCompleteDVR_fibres_bijective_residueCharZero
      R d I U hU (y ≫ eη.hom) yₛ sigma).2
    exact abelianProSigmaMap_bijective_of_iso_square
      (X := W.left) (Y := V.left) (X' := Yη) (Y' := (U : Scheme))
      f f' eη e heη.symm y sigma H

private theorem abelianProSigmaMap_bijective_of_actual_pullback
    {U X : Scheme} [ConnectedSpace U] [ConnectedSpace X] (g : X ⟶ U)
    (V : FiniteEtale U) [ConnectedSpace V.left]
    [ConnectedSpace (pullback V.hom g : Scheme)] (sigma : Set ℕ)
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (hMap : ∀ z : Spec (.of Ω) ⟶ pullback V.hom g,
      Function.Bijective
        (AbelianProSigmaQuotient.map sigma (fundamentalGroupHom (pullback.fst V.hom g) z)))
    {W : Scheme} (a : W ⟶ V.left) (b : W ⟶ X) (h : IsPullback a b V.hom g)
    (z : Spec (.of Ω) ⟶ W) :
    Function.Bijective (AbelianProSigmaQuotient.map sigma (fundamentalGroupHom a z)) := by
  let e := h.isoPullback
  let : ConnectedSpace W := e.hom.homeomorph.connectedSpace_iff.mpr inferInstance
  have he : e.hom ≫ pullback.fst V.hom g = a := h.isoPullback_hom_fst
  exact abelianProSigmaMap_bijective_of_iso_square
    (X := W) (Y := V.left) (X' := (pullback V.hom g : Scheme)) (Y' := V.left)
    a (pullback.fst V.hom g) e (Iso.refl V.left)
    ((Category.comp_id a).trans he.symm) z sigma (hMap (z ≫ e.hom))

/-- In residue characteristic zero, compactifying the actual relative
Galois cover identifies the abelian pro-Sigma groups of both of its
geometric fibres with the abelian pro-Sigma group of the relative cover. -/
theorem abelianProSigmaMap_galoisOpenCover_fibres_bijective_residueCharZero
    {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Algebra E L]
    (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [HenselianRing R (IsLocalRing.maximalIdeal R)]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsAlgClosed (IsLocalRing.ResidueField R)]
    [Algebra R L] [IsScalarTower R E L] [CharZero (IsLocalRing.ResidueField R)]
    {C : Scheme} [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian C]
    (c : C ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 c] [IsProper c]
    (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)]
    (O : C.Opens) [Nonempty O] (hO : (O : Set C) = (I.support : Set C)ᶜ)
    (hboundary : ((Set.range O.ι)ᶜ).Nonempty)
    (V : FiniteEtale (O : Scheme)) [IsGalois V]
    [ConnectedSpace (pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme)]
    [ConnectedSpace (pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
      (O.ι ≫ c) : Scheme)]
    (sigma : Set ℕ) :
    let s := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    let η := Spec.algebraMap R L
    let Xₛ := pullback s (O.ι ≫ c)
    let Xη := pullback η (O.ι ≫ c)
    let bₛ := pullback.snd s (O.ι ≫ c)
    let bη := pullback.snd η (O.ι ≫ c)
    (∀ {W : Scheme} (a : W ⟶ V.left) (b : W ⟶ Xₛ), IsPullback a b V.hom bₛ →
      ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ W),
        Function.Bijective (AbelianProSigmaQuotient.map sigma (fundamentalGroupHom a z))) ∧
    (∀ {W : Scheme} (a : W ⟶ V.left) (b : W ⟶ Xη), IsPullback a b V.hom bη →
      ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ W),
        Function.Bijective (AbelianProSigmaQuotient.map sigma (fundamentalGroupHom a z))) := by
  intro s η Xₛ Xη bₛ bη
  let : IsIntegral (O : Scheme) := isIntegral_of_isOpenImmersion O.ι
  obtain ⟨Z, n, i, hZ, hNorm, hFin, hPB, hOpen, hRange, hSmooth, hProper, hConn, hBd⟩ :=
    exists_smoothProper_compactification_of_galois_openCover_residueCharZero
      (.of R) c I O hO V
  let : IsIntegral Z := hZ
  let : IsNormalIntegral Z := hNorm
  let : IsFinite n := hFin
  let : IsOpenImmersion i := hOpen
  let : SmoothOfRelativeDimension 1 (n ≫ c) := hSmooth
  let : Smooth (n ≫ c) := SmoothOfRelativeDimension.smooth 1 (n ≫ c)
  let : IsProper (n ≫ c) := hProper
  let : GeometricallyConnected (n ≫ c) := hConn
  let : IsFiniteEtale ((I.comap n).radical.subschemeι ≫ n ≫ c) := hBd
  let Vₛ := (FiniteEtale.pullback bₛ).obj V
  let Vη := (FiniteEtale.pullback bη).obj V
  let : IsConnected Vₛ := isConnected_pullback_of_smoothCompactification c O.ι V n i hPB.w s
  let : IsConnected Vη := isConnected_pullback_of_smoothCompactification c O.ι V n i hPB.w η
  let : ConnectedSpace V.left := connectedSpace_left_of_isConnected V
  let : ConnectedSpace (pullback V.hom bₛ : Scheme) := connectedSpace_left_of_isConnected Vₛ
  let : ConnectedSpace (pullback V.hom bη : Scheme) := connectedSpace_left_of_isConnected Vη
  have H := abelianProSigmaMap_firstStage_fibres_bijective_residueCharZero (L := L)
    R c O hboundary V n i hPB (I.comap n).radical hRange sigma
  refine ⟨?_, ?_⟩
  · intro W a b h Ω hField hSep z
    refine abelianProSigmaMap_bijective_of_actual_pullback bₛ V sigma (fun w => ?_) a b h z
    have hId : (Iso.refl Vₛ).hom.left ≫ pullback.fst V.hom bₛ = pullback.fst V.hom bₛ :=
      Category.id_comp _
    let P (f : Vₛ.left ⟶ V.left) :=
      Function.Bijective (AbelianProSigmaQuotient.map sigma (fundamentalGroupHom f w))
    exact Eq.mp (congrArg P hId) (H.1 Vₛ (Iso.refl _) w)
  · intro W a b h Ω hField hSep z
    refine abelianProSigmaMap_bijective_of_actual_pullback bη V sigma (fun w => ?_) a b h z
    have hId : (Iso.refl Vη).hom.left ≫ pullback.fst V.hom bη = pullback.fst V.hom bη :=
      Category.id_comp _
    let P (f : Vη.left ⟶ V.left) :=
      Function.Bijective (AbelianProSigmaQuotient.map sigma (fundamentalGroupHom f w))
    exact Eq.mp (congrArg P hId) (H.2 Vη (Iso.refl _) w)

end AnabelianGeometry.WeightFiltration
