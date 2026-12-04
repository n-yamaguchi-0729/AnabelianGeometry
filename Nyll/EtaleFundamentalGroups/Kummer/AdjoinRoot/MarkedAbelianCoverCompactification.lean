/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.TameIntermediateDegree
public import Nyll.EtaleFundamentalGroups.GaloisCovers.IsomorphismTransport
public import Nyll.EtaleFundamentalGroups.GaloisCovers.PrimaryPointedCoverProduct
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ProperFactorClosedFibre
public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteAbelianCoverLift
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.MixedAbelianMarkedCompactification

/-! # Compactification of the original lifted tame abelian marked cover -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory CategoryTheory.PreGaloisCategory Limits
open EtaleFundamentalGroups.Cohomology

namespace EtaleFundamentalGroups.Kummer

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth
  FiniteEtale.finiteEtaleOverCategory FiniteEtale.finiteEtaleHasPullbacksAlong
  FiniteEtale.finiteEtaleIsStableUnderBaseChangeAlong

/-- The actual tame abelian cover of the marked special curve lifts as an
original finite étale cover of the marked family and has a smooth proper
compactification with finite étale marked boundary. The two comparison
inputs are proper closed-fibre lifting and lifting actual finite cyclic
prime-to-residue-characteristic classes on the original open. -/
theorem exists_markedAbelianCover_smoothProper_lift
    (B : CommRingCat) [IsDomain B] [CharZero B] [IsRegularRing B]
    [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)]
    (X : Scheme) [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (f : X ⟶ Spec B) [SmoothOfRelativeDimension 1 f] [IsProper f]
    (I : X.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ f)]
    (O : X.Opens) [Nonempty O] (hO : (O : Set X) = (I.support : Set X)ᶜ)
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {U₀ : Scheme}
    [IsIntegral U₀] [IsNormalIntegral U₀] [IsLocallyNoetherian U₀]
    (j₀ : U₀ ⟶ M.C) [IsOpenImmersion j₀] [QuasiCompact j₀] [QuasiSeparated j₀]
    (b : U₀ ⟶ (O : Scheme)) (d : M.C ⟶ X) (hs : b ≫ O.ι = j₀ ≫ d)
    [(FiniteEtale.pullback d).EssSurj]
    (p : ℕ) [Fact p.Prime] [CharP K p] [CharP (IsLocalRing.ResidueField B) p]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (basePoint : Spec (.of Ω) ⟶ U₀)
    (W : FiniteEtale U₀) [IsGalois W] (w : (FiniteEtale.fiber basePoint).obj W)
    (G : Type) [CommGroup G] [Finite G] (e : (Aut W)ᵐᵒᵖ ≃* G)
    (htame : Tame.IsTame M.toBase j₀ W)
    (hLift : ∀ n : ℕ+, Nat.Coprime p (n : ℕ) →
      Function.Surjective (constantCohomologyPullback b (AddCommGrpCat.of (ZMod (n : ℕ))) 1)) :
    ∃ (V : FiniteEtale (O : Scheme)) (_ : (FiniteEtale.pullback b).obj V ≅ W)
      (Z : Scheme) (nZ : Z ⟶ X) (jZ : V.left ⟶ Z) (J : Z.IdealSheafData) (_ : IsIntegral Z),
      IsNormalIntegral Z ∧ IsFinite nZ ∧ IsPullback jZ V.hom nZ O.ι ∧
      IsOpenImmersion jZ ∧ Set.range jZ = (J.support : Set Z)ᶜ ∧
      SmoothOfRelativeDimension 1 (nZ ≫ f) ∧ IsProper (nZ ≫ f) ∧
      GeometricallyConnected (nZ ≫ f) ∧ IsFiniteEtale (J.subschemeι ≫ nZ ≫ f) := by
  let : IsIntegral (O : Scheme) := isIntegral_of_isOpenImmersion O.ι
  obtain ⟨L, R, hL, hR, l, _, H, _, eL, _, hcop, hP, eW, _, _⟩ :=
    FiniteEtale.exists_pointedPrimeToPrimaryCoverProduct basePoint p W inferInstance w G e
  let : IsGalois L := hL
  let : IsGalois R := hR
  have hRtame : Tame.IsTame M.toBase j₀ R :=
    Tame.isTame_of_hom_from_isTame M.toBase j₀ W R (eW.hom ≫ prod.snd) htame
  obtain ⟨P, ⟨eP⟩⟩ := exists_properFactor_of_tamePrimary M j₀ b O.ι d hs R hRtame p hP
  have hcardH : Nat.card (Aut L) = Nat.card H :=
    Nat.card_congr (MulOpposite.opEquiv.trans eL.toEquiv)
  have hLiftL (n : ℕ+) (hn : (n : ℕ) ∣ Nat.card H) :
      Function.Surjective (constantCohomologyPullback b (AddCommGrpCat.of (ZMod (n : ℕ))) 1) :=
    hLift n (hcop.coprime_dvd_right (hcardH.symm ▸ hn))
  obtain ⟨Q, hQ, _, E, _, eQ, _⟩ :=
    FiniteEtale.exists_pointedAbelianCover_lift_of_cyclicH1 b basePoint L hL l H eL hLiftL
  obtain ⟨eLQ, _⟩ := eQ
  let : IsGalois Q := hQ
  have hcardQ : Nat.card (Aut Q) = Nat.card (Aut L) :=
    Nat.card_congr (MulOpposite.opEquiv.trans (E.toEquiv.trans MulOpposite.opEquiv.symm))
  have hUnit : IsUnit ((Nat.card (Aut Q) : ℕ) : B) := by
    rw [hcardQ]
    exact FiniteEtale.isUnit_natCast_of_coprime_residueChar B p _ hcop
  let P' := (FiniteEtale.pullback O.ι).obj P
  let V := Q ⨯ P'
  let A := FiniteEtale.pullback b
  let : PreservesFiniteLimits A :=
    AffineAnd.preservesFiniteLimits_pullback (@IsFiniteEtale : MorphismProperty Scheme) b
  let eV : A.obj V ≅ W := PreservesLimitPair.iso A Q P' ≪≫
    prod.mapIso eLQ.symm eP ≪≫ eW.symm
  let : IsGalois (A.obj V) := FiniteEtale.isGalois_of_iso eV.symm
  let : IsConnected V := FiniteEtale.isConnected_of_isConnected_pointedPullback b basePoint V
  obtain ⟨Z, nZ, jZ, J, hZ, hNorm, hFin, hSquare, hOpen, hRange, hSmooth, hProper, hConn, hBd⟩ :=
    exists_smoothProper_markedCompactification_of_mixedProduct
      B X f I O hO Q hUnit P V (Iso.refl _)
  exact ⟨V, eV, Z, nZ, jZ, J, hZ, hNorm, hFin, hSquare, hOpen, hRange, hSmooth, hProper, hConn, hBd⟩

end EtaleFundamentalGroups.Kummer
