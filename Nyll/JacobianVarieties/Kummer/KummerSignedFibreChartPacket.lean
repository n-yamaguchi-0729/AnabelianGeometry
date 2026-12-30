/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Kummer.KummerSignedFibreResidues
public import Nyll.JacobianVarieties.Kummer.KummerArbitraryFrameMembership
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerActualFibreRootChart
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerCommonDeckCover

/-! # A signed relative root supplies an actual geometric model and its root character data -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory Limits TopologicalSpace MonoidalCategory
open Scheme.Modules EtaleFundamentalGroups.Kummer

namespace AlgebraicCurve.CurveModel

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth
attribute [local instance] FiniteEtale.finiteEtaleOverCategory
  FiniteEtale.finiteEtaleHasPullbacksAlong FiniteEtale.finiteEtaleIsStableUnderBaseChangeAlong

/-- The actual pullback of the common signed cover has a cartesian generic
root chart with the same root-of-unity scaling, and the equation's order is
computed on each omitted point of the geometric model. -/
theorem exists_nativeSignedFibreChart
    {R K F : Type} [CommRing R] [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X T U : Scheme} [IsIntegral X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j) (n : ℕ+)
    (q : U ⟶ T) (c : U ⟶ Spec (.of R))
    {I J : T.IdealSheafData} (hI : I.IsInvertible) (hJ : J.IsInvertible)
    {L : T.Modules} (hL : Scheme.Modules.IsInvertible L) (β : L.tensorPow
      (n : ℕ) ≅ I.invModule ⊗ J.module)
    (avoidI : ∀ y : U, q y ∉ I.support) (avoidJ : ∀ y : U, q y ∉ J.support)
    (g : X ⟶ U) (z : M.C ⟶ T) (hz : g ≫ q = j ≫ z)
    (hI' : (I.comap z).IsInvertible) (hJ' : (J.comap z).IsInvertible)
    (e : R →+* K) (hc : g ≫ c = (j ≫ M.toBase) ≫ Spec.map (CommRingCat.ofHom e))
    (μ : rootsOfUnity (n : ℕ) R ≃* rootsOfUnity (n : ℕ) K)
    (hμ : ∀ ζ, μ ζ = restrictRootsOfUnity e (n : ℕ) ζ)
    (D : AffineKummerChartData U (n : ℕ))
    (s : ∀ i : U, Γ((Scheme.Modules.pullback q).obj L, D.chartOpen i))
    (hs : ∀ i, IsFrameOn (s i) (D.chartOpen i))
    (hrad : ∀ i, (D.radicand i : Γ(U, D.chartOpen i)) =
      kummerFrameRadicand (signedCartierPunctureTrivialization q hI hJ β avoidI avoidJ) (s i))
    (W : FiniteEtale U) (sc : rootsOfUnity (n : ℕ) R → (W ⟶ W))
    (hW : D.HasNativeDeckCharts c W sc) :
    ∃ w : Pic0.openKummerUnits K F (M.openBoundaryPlaces j) n,
      (∀ x : closedPoints M.C,
        ((M.placeOfPoint x).ord (w.val : F) : ZMod (n : ℕ)) =
          (((M.cartierMultiplicity (J.comap z) hJ' x : ℤ) -
            (M.cartierMultiplicity (I.comap z) hI' x : ℤ)) : ZMod (n : ℕ))) ∧
      let a := j.denseFieldMap hj (M.ffEquiv (w.val : F))
      let r := X.fromSpecStalk (genericPoint X)
      let fW := (FiniteEtale.pullback g).obj W
      let ι := baseToFunctionField (j ≫ M.toBase)
      ∃ b : Spec (.of (AdjoinRoot (Polynomial.X ^ (n : ℕ) - Polynomial.C a))) ⟶ fW.left,
        IsPullback (kummerAffineRootProjection (n : ℕ) a) b r fW.hom ∧
        ∀ ζ : rootsOfUnity (n : ℕ) K,
          kummerAffineScaleMap (n : ℕ) a (restrictRootsOfUnity ι (n : ℕ) ζ) ≫ b =
            b ≫ ((FiniteEtale.pullback g).map (sc (μ.symm ζ))).left := by
  let i := g (genericPoint X)
  let r := X.fromSpecStalk (genericPoint X)
  let U₀ := D.chartOpen i
  let V := g ⁻¹ᵁ U₀
  let : Nonempty V := ⟨⟨genericPoint X, D.mem i⟩⟩
  let f := (X.germToFunctionField V).hom.comp (g.app U₀).hom
  let τ := signedCartierPunctureTrivialization q hI hJ β avoidI avoidJ
  let α := pullbackPowerTrivialization g τ
  let t := pullbackLocalSection g (s i)
  let a₀ := Units.map f.toMonoidHom (D.radicand i)
  have ht : IsFrameOn t V := (hs i).pullbackLocalSection g
  have ha₀ : (a₀ : X.functionField) = X.germToFunctionField V (kummerFrameRadicand α t) := by
    change X.germToFunctionField V (g.app U₀ (D.radicand i)) = _
    rw [hrad i]
    exact congrArg (X.germToFunctionField V)
      (powerTrivialization_radicand_pullback g τ (s i)).symm
  let E := M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion
  let w : Pic0.openKummerUnits K F (M.openBoundaryPlaces j) n :=
    ⟨Units.map E.symm.toMonoidHom a₀,
      M.mem_openKummerUnits_of_frame_genericRadicand j n ((hL.pullback q).pullback g) α ht a₀ ha₀⟩
  have hEq : j.denseFieldMap hj (M.ffEquiv (w.val : F)) = (a₀ : X.functionField) :=
    E.apply_symm_apply _
  refine ⟨w, ?_, ?_⟩
  · exact M.ord_zmod_nativeSignedCartierFrame j n q hI hJ hL β avoidI avoidJ g z hz hI' hJ'
      ht w.val (hEq.trans ha₀)
  · let ι := baseToFunctionField (j ≫ M.toBase)
    let fW := (FiniteEtale.pullback g).obj W
    let r₀ := Spec.map (CommRingCat.ofHom f) ≫ D.cover.f i
    have hr : r₀ = r ≫ g := genericChartCoefficient_factors g U₀ (D.chart_isAffine i) (D.mem i)
    let e₀ := (Spec.preimage (r₀ ≫ c)).hom
    have he₀ : e₀ = ι.comp e := by
      have hcomp : r₀ ≫ c = Spec.map (CommRingCat.ofHom (ι.comp e)) := by
        rw [hr, Category.assoc, hc, ← Category.assoc, fromSpecStalk_genericPoint_comp_base,
          ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      change (Spec.preimage (r₀ ≫ c)).hom = ι.comp e
      exact congrArg CommRingCat.Hom.hom
        ((congrArg Spec.preimage hcomp).trans (Spec.preimage_map _))
    obtain ⟨b, hb, hScale⟩ := hW i X.functionField f
    let p := kummerAffineRootProjection (n : ℕ) (a₀ : X.functionField)
    have hb' : IsPullback p b (r ≫ g) W.hom := by
      rw [← hr]
      exact hb
    let scaling (ζ : rootsOfUnity (n : ℕ) R) :=
      kummerAffineScaleMap (n : ℕ) (a₀ : X.functionField) (restrictRootsOfUnity e₀ (n : ℕ) ζ)
    obtain ⟨b', hP, hScale'⟩ := exists_cartesianChart_of_actualCoverPullback g r W p b hb' sc
      scaling
      (fun ζ ↦ kummerAffineScaleMap_projection (n : ℕ) _ _) hScale
    rw [hEq]
    refine ⟨b', hP, fun ζ ↦ ?_⟩
    have hζ : restrictRootsOfUnity e₀ (n : ℕ) (μ.symm ζ) = restrictRootsOfUnity ι (n : ℕ) ζ := by
      apply Subtype.ext
      apply Units.ext
      change e₀ ((μ.symm ζ : Rˣ) : R) = ι ((ζ : Kˣ) : K)
      rw [he₀]
      exact congrArg (fun y : rootsOfUnity (n : ℕ) K ↦ ι ((y : Kˣ) : K))
        ((hμ (μ.symm ζ)).symm.trans (μ.apply_symm_apply ζ))
    simpa only [scaling, hζ] using hScale' (μ.symm ζ)

end AlgebraicCurve.CurveModel
