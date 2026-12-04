/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.StrictHenselianGaloisOpenCompactification
public import Nyll.EtaleFundamentalGroups.GaloisCovers.AffineTorsorTensor
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected

/-! # Compactifying the actual product of an unramified and a tame factor -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory Limits TopologicalSpace
open EtaleFundamentalGroups

namespace EtaleFundamentalGroups.Kummer

attribute [local instance] FiniteEtale.finiteEtaleOverCategory
  FiniteEtale.finiteEtaleHasPullbacksAlong FiniteEtale.finiteEtaleIsStableUnderBaseChangeAlong

/-- The two-source version of `coverProductIso`. The actual product projections
are the corresponding projections of the original scheme fibre product. -/
def finiteEtaleBinaryProductLeftIso {X : Scheme.{u}} (U V : FiniteEtale X) :
    (U ⨯ V).left ≅ pullback U.hom V.hom :=
  (Over.forget X).mapIso (PreservesLimitPair.iso (FiniteEtale.forget X) U V) ≪≫
    Over.prodLeftIsoPullback U.toComma V.toComma

@[reassoc]
theorem finiteEtaleBinaryProductLeftIso_hom_fst {X : Scheme.{u}} (U V : FiniteEtale X) :
    (finiteEtaleBinaryProductLeftIso U V).hom ≫ pullback.fst U.hom V.hom =
      (prod.fst : U ⨯ V ⟶ U).left := by
  change ((prodComparison (FiniteEtale.forget X) U V).left ≫
    (Over.prodLeftIsoPullback U.toComma V.toComma).hom) ≫ _ = _
  exact (Category.assoc _ _ _).trans ((congrArg
    (fun f => (prodComparison (FiniteEtale.forget X) U V).left ≫ f)
    (Over.prodLeftIsoPullback_hom_fst U.toComma V.toComma)).trans
      (congrArg (fun f : (FiniteEtale.forget X).obj (U ⨯ V) ⟶ U.toComma => f.left)
        (prodComparison_fst (FiniteEtale.forget X) U V)))

/-- Compactify the actual product of the prime-to-residue-characteristic factor
and the restriction of an actual proper finite étale cover. The marked boundary
is the actual pullback of the normalized prime-to-characteristic boundary. -/
theorem exists_smoothProper_markedCompactification_of_mixedProduct
    (B : CommRingCat.{u}) [IsDomain B] [CharZero B] [IsRegularRing B]
    [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)]
    (X : Scheme.{u}) [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (f : X ⟶ Spec B) [SmoothOfRelativeDimension 1 f] [IsProper f]
    (I : X.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ f)]
    (O : X.Opens) [Nonempty O] (hO : (O : Set X) = (I.support : Set X)ᶜ)
    (Q : FiniteEtale (O : Scheme)) [IsGalois Q] (hUnit : IsUnit ((Nat.card (Aut Q) : ℕ) : B))
    (P : FiniteEtale X) (W : FiniteEtale (O : Scheme)) [IsConnected W]
    (e : W ≅ Q ⨯ (FiniteEtale.pullback O.ι).obj P) :
    ∃ (Z : Scheme.{u}) (nZ : Z ⟶ X) (jZ : W.left ⟶ Z) (J : Z.IdealSheafData) (_ : IsIntegral Z),
      IsNormalIntegral Z ∧ IsFinite nZ ∧ IsPullback jZ W.hom nZ O.ι ∧
      IsOpenImmersion jZ ∧ Set.range jZ = (J.support : Set Z)ᶜ ∧
      SmoothOfRelativeDimension 1 (nZ ≫ f) ∧ IsProper (nZ ≫ f) ∧
      GeometricallyConnected (nZ ≫ f) ∧ IsFiniteEtale (J.subschemeι ≫ nZ ≫ f) := by
  obtain ⟨Y, n, i, hY, hNorm, hFin, hq, hOpen, hRange, hSmooth, hProper, _, hBd⟩ :=
    exists_smoothProper_compactification_of_galois_openCover B X f I O hO Q hUnit
  let : IsIntegral Y := hY
  let : IsNormalIntegral Y := hNorm
  let : IsFinite n := hFin
  let : IsOpenImmersion i := hOpen
  let : SmoothOfRelativeDimension 1 (n ≫ f) := hSmooth
  let : IsProper (n ≫ f) := hProper
  let J₀ := (I.comap n).radical
  let : IsFiniteEtale (J₀.subschemeι ≫ n ≫ f) := hBd
  let P₀ := (FiniteEtale.pullback O.ι).obj P
  let A := pullback Q.hom P₀.hom
  let Z := pullback n P.hom
  let a := pullback.fst n P.hom
  let b := pullback.snd n P.hom
  let nZ := a ≫ n
  let J := J₀.comap a
  let t := pullback.fst Q.hom P₀.hom
  let h := pullback.snd Q.hom P₀.hom ≫ pullback.fst P.hom O.ι
  have hRect : IsPullback t h (i ≫ n) P.hom := by
    rw [hq.w]
    exact (IsPullback.of_hasPullback Q.hom P₀.hom).paste_vert
      (IsPullback.of_hasPullback P.hom O.ι).flip
  let j : A ⟶ Z := pullback.lift (t ≫ i) h (by rw [Category.assoc]; exact hRect.w)
  have ht : j ≫ a = t ≫ i := pullback.lift_fst _ _ _
  have hh : j ≫ b = h := pullback.lift_snd _ _ _
  have hTop : IsPullback t j i a := by
    have h' : IsPullback t (j ≫ b) (i ≫ n) P.hom := by rw [hh]; exact hRect
    exact h'.of_bot ht.symm (IsPullback.of_hasPullback n P.hom)
  have hA : IsPullback j (t ≫ Q.hom) nZ O.ι := hTop.flip.paste_vert hq
  let eW := (FiniteEtale.forget (O : Scheme)).mapIso e
  let eL : W.left ≅ A :=
    (Over.forget (O : Scheme)).mapIso eW ≪≫ finiteEtaleBinaryProductLeftIso Q P₀
  let jZ := eL.hom ≫ j
  have hL : eL.hom ≫ t ≫ Q.hom = W.hom := by
    have h₁ := finiteEtaleBinaryProductLeftIso_hom_fst Q P₀
    change (e.hom.left ≫ (finiteEtaleBinaryProductLeftIso Q P₀).hom) ≫ t ≫ Q.hom = W.hom
    rw [Category.assoc, ← Category.assoc (finiteEtaleBinaryProductLeftIso Q P₀).hom, h₁,
      Over.w (prod.fst : (Q ⨯ P₀ ⟶ Q)).hom, Over.w e.hom.hom]
  have hW : IsPullback jZ W.hom nZ O.ι :=
    hA.of_iso' eL (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp only [jZ, Iso.refl_hom, Category.comp_id])
      (hL.trans (Category.comp_id _).symm)
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
  have hj : IsOpenImmersion j :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hTop inferInstance
  let : IsOpenImmersion j := hj
  let : IsOpenImmersion jZ := inferInstanceAs (IsOpenImmersion (eL.hom ≫ j))
  have hA_range : Set.range j = a ⁻¹' Set.range i := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨t y, (congrArg (fun k : A ⟶ Y ↦ k y) ht).symm⟩
    · intro hz
      exact mem_range_snd_of_isPullback hTop hz
  have hRangeComp : Set.range jZ = Set.range j :=
    Function.Surjective.range_comp eL.hom.homeomorph.surjective j
  have hRangeZ : Set.range jZ = (J.support : Set Z)ᶜ := by
    rw [hRangeComp, hA_range, hRange]
    change a ⁻¹' (J₀.support : Set Y)ᶜ = ((J₀.comap a).support : Set Z)ᶜ
    rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
      Set.preimage_compl]
  let : IsFiniteEtale P.hom := P.prop
  let : IsFiniteEtale a := inferInstanceAs (IsFiniteEtale (pullback.fst n P.hom))
  let : ConnectedSpace Q.left := FiniteEtale.connectedSpace_left_of_isConnected Q
  have hDense : DenseRange jZ := by
    have hi : DenseRange i := i.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace i
    have ha : IsOpenMap a := a.isOpenMap
    change Dense (Set.range jZ)
    rw [hRangeComp, hA_range]
    exact hi.preimage ha
  let : ConnectedSpace W.left := FiniteEtale.connectedSpace_left_of_isConnected W
  let w₀ : W.left := Classical.choice (inferInstance : Nonempty W.left)
  let z₀ : Z := jZ w₀
  let : Nonempty Z := Nonempty.intro z₀
  let : PreconnectedSpace Z := hDense.preconnectedSpace jZ.continuous
  let hConnected : ConnectedSpace Z := ConnectedSpace.mk
    (toPreconnectedSpace := inferInstance) (inferInstance : Nonempty Z)
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian n
  let Z₀ := FiniteEtale.mk a
  let : ConnectedSpace Z₀.left := hConnected
  let : IsConnected Z₀ := FiniteEtale.isConnected_of_connectedSpace_left Z₀
  have hZ : IsIntegral Z := isIntegral_left_of_isConnected_finiteEtale Z₀
  let : IsIntegral Z := hZ
  have hZnorm : IsNormalIntegral Z := isNormalIntegral_left_of_isConnected_finiteEtale Z₀
  have hnZ : IsFinite nZ := inferInstanceAs (IsFinite (a ≫ n))
  have hZsmooth : SmoothOfRelativeDimension 1 (nZ ≫ f) := by
    rw [show nZ = a ≫ n from rfl, Category.assoc]
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (a ≫ n ≫ f))
  let : SmoothOfRelativeDimension 1 (nZ ≫ f) := hZsmooth
  let : Smooth (nZ ≫ f) := SmoothOfRelativeDimension.smooth 1 (nZ ≫ f)
  have hZproper : IsProper (nZ ≫ f) := by
    change IsProper ((a ≫ n) ≫ f)
    rw [Category.assoc]
    infer_instance
  let : IsProper (nZ ≫ f) := hZproper
  have hZBd : IsFiniteEtale (J.subschemeι ≫ nZ ≫ f) := by
    have heq : J.subschemeι ≫ nZ ≫ f =
        (J₀.comapIso a).hom ≫ pullback.snd a J₀.subschemeι ≫ J₀.subschemeι ≫ n ≫ f := by
      change J.subschemeι ≫ (a ≫ n) ≫ f = _
      rw [Category.assoc, ← pullback.condition_assoc,
        Scheme.IdealSheafData.comapIso_hom_fst_assoc]
    let : IsFiniteEtale (pullback.snd a J₀.subschemeι) :=
      MorphismProperty.of_isPullback (P := @IsFiniteEtale)
        (IsPullback.of_hasPullback a J₀.subschemeι) inferInstance
    let : IsFiniteEtale ((J₀.comapIso a).hom) := ⟨⟩
    have hc : IsFiniteEtale
        ((J₀.comapIso a).hom ≫ pullback.snd a J₀.subschemeι ≫ (J₀.subschemeι ≫ n ≫ f)) :=
      inferInstance
    exact heq.symm ▸ hc
  exact ⟨Z, nZ, jZ, J, hZ, hZnorm, hnZ, hW, inferInstance, hRangeZ, hZsmooth, hZproper,
    geometricallyConnected_of_strictHenselian_smoothProper (nZ ≫ f), hZBd⟩

end EtaleFundamentalGroups.Kummer
