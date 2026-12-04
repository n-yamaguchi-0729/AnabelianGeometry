/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRFibreCyclicH1
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.MarkedAbelianCoverCompactification
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverImage

/-! # Lifting original abelian tame covers at a single complete DVR -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory Limits
open CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Cohomology NeronModelInfra GoodReductionJacobian

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth
  finiteEtaleOverCategory finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

/-- The abelian first layer of specialization lifts along the literal
closed fibre of a marked complete DVR family. Its original open cover
extends to a proper smooth family with finite étale boundary. -/
theorem exists_markedCompleteDVR_smoothProper_abelianCoverLift
    {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Algebra E L]
    (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [HenselianRing R (IsLocalRing.maximalIdeal R)]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [IsAlgClosed (IsLocalRing.ResidueField R)] [Algebra R L] [IsScalarTower R E L]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
    {C : Scheme} [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian C]
    {c : C ⟶ Spec (.of R)} [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)]
    (O : C.Opens) [Nonempty O] (hO : (O : Set C) = (I.support : Set C)ᶜ)
    {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {D : RelativePic0Designation R c}
    (hPic : RelPicard.RepresentsRelSubPic c ε (RelPicard.algEquivZeroCut c ε) D)
    [Smooth D.toBase] [IsProper D.toBase]
    {J : Type} [Finite J] (i₀ : J) (m : J → SchemeHomOver (𝟙 (Spec (.of R))) c)
    (hDistinct : ∀ i j, i ≠ j → Disjoint (Set.range (m i).val) (Set.range (m j).val))
    (hRange : (Set.range O.ι)ᶜ = ⋃ i, Set.range (m i).val)
    [Nonempty (Limits.pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme)]
    {F : Type} [Field F] [Algebra (IsLocalRing.ResidueField R) F]
    (M : CurveModel (IsLocalRing.ResidueField R) F) :
    let s := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    let Xₛ := Limits.pullback s (O.ι ≫ c)
    let b := Limits.pullback.snd s (O.ι ≫ c)
    ∀ [IsIntegral Xₛ] [IsNormalIntegral Xₛ] [IsLocallyNoetherian Xₛ]
      (e : M.C ≅ Limits.pullback c s)
      (j : Xₛ ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j],
    b ≫ O.ι = j ≫ e.hom ≫ Limits.pullback.fst c s →
    ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Xₛ)
      (W : FiniteEtale Xₛ) [IsGalois W] (_w : (fiber y).obj W)
      (G : Type) [CommGroup G] [Finite G] (_a : (Aut W)ᵐᵒᵖ ≃* G),
      EtaleFundamentalGroups.Tame.IsTame M.toBase j W →
      ∃ (V : FiniteEtale (O : Scheme)) (_ : (FiniteEtale.pullback b).obj V ≅ W)
        (Z : Scheme) (nZ : Z ⟶ C) (jZ : V.left ⟶ Z) (JZ : Z.IdealSheafData) (_ : IsIntegral Z),
        IsNormalIntegral Z ∧ IsFinite nZ ∧ IsPullback jZ V.hom nZ O.ι ∧
        IsOpenImmersion jZ ∧ Set.range jZ = (JZ.support : Set Z)ᶜ ∧
        SmoothOfRelativeDimension 1 (nZ ≫ c) ∧ IsProper (nZ ≫ c) ∧
        GeometricallyConnected (nZ ≫ c) ∧ IsFiniteEtale (JZ.subschemeι ≫ nZ ≫ c) := by
  intro s Xₛ b hInt hNorm hNoeth e j hOpen hQc hQs hPB Ω hΩ hSep y W hW w G hCG hFin a hTame
  let d := e.hom ≫ Limits.pullback.fst c s
  let : (FiniteEtale.pullback (Limits.pullback.fst c s)).EssSurj :=
    pullback_essSurj_closedFiber_of_isProper_of_isAdicComplete R c
  let : (FiniteEtale.pullback e.hom).IsEquivalence :=
    (MorphismProperty.Over.pullbackIso (@IsFiniteEtale) ⊤ e.symm).isEquivalence_functor
  let : (FiniteEtale.pullback d).EssSurj := by
    let e' := MorphismProperty.Over.pullbackComp (P := @IsFiniteEtale) (Q := ⊤)
      e.hom (Limits.pullback.fst c s)
    constructor
    intro V
    obtain ⟨W, ⟨hW⟩⟩ := Functor.EssSurj.mem_essImage (FiniteEtale.pullback e.hom) V
    obtain ⟨T, ⟨hT⟩⟩ :=
      Functor.EssSurj.mem_essImage (FiniteEtale.pullback (Limits.pullback.fst c s)) W
    exact ⟨T, ⟨e'.app T ≪≫ (FiniteEtale.pullback e.hom).mapIso hT ≪≫ hW⟩⟩
  let : IsIntegral (O : Scheme) := isIntegral_of_isOpenImmersion O.ι
  let : Scheme.IsSeparated (O : Scheme) := ⟨by
    rw [← terminal.comp_from (O.ι ≫ c)]
    infer_instance⟩
  let : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
  let : IsNoetherian C := ⟨⟩
  let : QuasiCompact O.ι := inferInstance
  have hLift (n : ℕ+) (hn : Nat.Coprime p (n : ℕ)) :
      Function.Surjective (constantCohomologyPullback b (AddCommGrpCat.of (ZMod (n : ℕ))) 1) :=
    (markedCompleteDVR_constantCohomologyPullback_cyclic_surjective (L := L) R p hPic
      i₀ m hDistinct O.ι hRange n hn inferInstance inferInstance).1
  exact EtaleFundamentalGroups.Kummer.exists_markedAbelianCover_smoothProper_lift
    (.of R) C c I O hO M j b d hPB p y W w G a hTame hLift

end AnabelianGeometry.WeightFiltration
