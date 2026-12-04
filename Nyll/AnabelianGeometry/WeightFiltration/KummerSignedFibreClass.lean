/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.KummerNativeFiniteResidue
public import Nyll.JacobianVarieties.Kummer.KummerSignedFibreChartPacket
public import Nyll.EtaleFundamentalGroups.Cohomology.KummerNativeTorsor
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint

/-! # The class of the one signed relative cover on either geometric fibre -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory Limits TopologicalSpace MonoidalCategory
open Scheme.Modules EtaleFundamentalGroups.Kummer EtaleFundamentalGroups.Cohomology
open scoped FintypeCatDiscrete

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] FiniteEtale.finiteEtaleOverCategory
  FiniteEtale.finiteEtaleHasPullbacksAlong FiniteEtale.finiteEtaleIsStableUnderBaseChangeAlong
attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- A cartesian generic root chart makes the common relative finite étale cover
an actual finite H¹ class at the composite geometric point. -/
theorem exists_relativeSignedClass_of_fibreChart
    {R K k Ω : Type} [CommRing R] [Field K] [IsAlgClosed K] [Field k]
    [Field Ω] [IsSepClosed Ω] [Algebra k Ω]
    {n : ℕ+} [Finite (rootsOfUnity (n : ℕ) R)] (hn : IsUnit ((n : ℕ) : K))
    {U X : Scheme} [ConnectedSpace U] (g : X ⟶ U) (r : Spec (.of k) ⟶ X)
    (μ : rootsOfUnity (n : ℕ) R ≃* rootsOfUnity (n : ℕ) K) (e : K →+* k)
    (W : FiniteEtale U) (sc : rootsOfUnity (n : ℕ) R → (W ⟶ W))
    (hOne : sc 1 = 𝟙 W) (hMul : ∀ a b, sc (a * b) = sc b ≫ sc a)
    (a : k) (ha : a ≠ 0) (b : Spec (.of (AffineKummerRootAlgebra (n : ℕ) a)) ⟶
      ((FiniteEtale.pullback g).obj W).left)
    (hP : IsPullback (kummerAffineRootProjection (n : ℕ) a) b r ((FiniteEtale.pullback g).obj
      W).hom)
    (hScale : ∀ ζ : rootsOfUnity (n : ℕ) K,
      kummerAffineScaleMap (n : ℕ) a (restrictRootsOfUnity e (n : ℕ) ζ) ≫ b =
        b ≫ ((FiniteEtale.pullback g).map (sc (μ.symm ζ))).left) :
    let basePoint := Spec.algebraMap k Ω ≫ r
    let B := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) R))
    ∃ c : Sheaf.H ((constantSheaf U.smallEtaleTopology AddCommGrpCat).obj B) 1,
      ∀ (σ : Aut (FiniteEtale.fiber (basePoint ≫ g))) (x : (FiniteEtale.fiber (basePoint ≫ g)).obj
        W),
        σ.asIso.hom.app W x = (FiniteEtale.fiber (basePoint ≫ g)).map
          (sc ((finiteH1CharacterEquiv B (basePoint ≫ g) c).toMul σ)) x := by
  intro basePoint B
  let fW := (FiniteEtale.pullback g).obj W
  let μSc (ζ : rootsOfUnity (n : ℕ) K) := (FiniteEtale.pullback g).map (sc (μ.symm ζ))
  have hUnit : IsUnit ((n : ℕ) : Ω) := by
    simpa only [map_natCast] using hn.map ((algebraMap k Ω).comp e)
  have : NeZero ((n : ℕ) : Ω) := ⟨hUnit.ne_zero⟩
  obtain ⟨β, hβ⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap k Ω a) (n : ℕ)
  let z := affineKummerRootPoint (n : ℕ) a β hβ
  have hz : (z ≫ b) ≫ fW.hom = basePoint := by
    rw [Category.assoc, ← hP.w, ← Category.assoc,
      affineKummerRootPoint_over (n : ℕ) a β hβ]
  have hpoint : Nonempty ((FiniteEtale.fiber basePoint).obj fW) :=
    ⟨(FiniteEtale.fiberObjEquivHom basePoint fW).symm (Over.homMk (z ≫ b) hz)⟩
  apply exists_relativeDeckClass_of_actualFibre W sc hOne hMul g basePoint hpoint
  intro x y
  obtain ⟨ζ, hζ, huniq⟩ := existsUnique_cartesianRootFiberScale (Ω := Ω) a e n hn ha
    fW μSc r b hP hScale x y
  exact ⟨μ.symm ζ, hζ, fun η hη ↦ μ.injective (by
    rw [μ.apply_symm_apply]
    apply huniq
    change (FiniteEtale.fiber basePoint).map ((FiniteEtale.pullback g).map (sc (μ.symm (μ η)))) x
      = y
    rw [μ.symm_apply_apply]
    exact hη)⟩

/-- An actual common relative H¹ class from the deck action has the signed
Cartier residue vector on each geometric fibre. The proof transports the same
class and cover, then reads its actual generic root coordinate. -/
theorem finiteResidue_pullbackRelativeSignedDeckClass
    {R K F : Type} [CommRing R] [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X T U : Scheme} [IsIntegral X] [IsNormalIntegral X]
    [CompactSpace X] [ConnectedSpace U]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j) (n : ℕ+)
    [Finite (rootsOfUnity (n : ℕ) R)] (hn : IsUnit ((n : ℕ) : K))
    (q : U ⟶ T) (c : U ⟶ Spec (.of R))
    {I J : T.IdealSheafData} (hI : I.IsInvertible) (hJ : J.IsInvertible)
    {L : T.Modules} (hL : IsInvertible L) (β : L.tensorPow (n : ℕ) ≅ I.invModule ⊗ J.module)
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
    (hW : D.HasNativeDeckCharts c W sc)
    {Ω₀ : Type} [Field Ω₀] [IsSepClosed Ω₀] (basePoint₀ : Spec (.of Ω₀) ⟶ U) :
    let B := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) R))
    let C := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K))
    let co : B ⟶ C := AddCommGrpCat.ofHom μ.toMonoidHom.toAdditive
    ∀ a : Sheaf.H ((constantSheaf U.smallEtaleTopology AddCommGrpCat).obj B) 1,
      (∀ (σ : Aut (FiniteEtale.fiber basePoint₀)) (x : (FiniteEtale.fiber basePoint₀).obj W),
        σ.asIso.hom.app W x = (FiniteEtale.fiber basePoint₀).map
          (sc ((finiteH1CharacterEquiv B basePoint₀ a).toMul σ)) x) →
      let Ω := SeparableClosure X.functionField
      let x := Spec.algebraMap X.functionField Ω ≫ X.fromSpecStalk (genericPoint X)
      let aX := Sheaf.H.map ((constantSheaf X.smallEtaleTopology AddCommGrpCat).map co) 1
        (constantCohomologyPullback g B 1 a)
      ∀ (p : M.openBoundaryPlaces j) (y : closedPoints M.C), p.val = M.placeOfPoint y →
        finiteResidue M n j hj hn x aX p =
          (((M.cartierMultiplicity (J.comap z) hJ' y : ℤ) -
            (M.cartierMultiplicity (I.comap z) hI' y : ℤ)) : ZMod (n : ℕ)) := by
  intro B C co a hAct Ω x aX p y hp
  have : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  have : NeZero ((n : ℕ) : K) := ⟨hn.ne_zero⟩
  have : Finite C := inferInstance
  obtain ⟨t⟩ := FiniteEtale.nonempty_fiber_iso basePoint₀ (x ≫ g)
  have hAct' := finiteEtaleDeckDisplacement_basePoint basePoint₀ W sc (x ≫ g) t a hAct
  have hAct'' := finiteEtaleDeckDisplacement_pullback W sc g x a hAct'
  let fW := (FiniteEtale.pullback g).obj W
  let sc₁ (a : rootsOfUnity (n : ℕ) R) : fW ⟶ fW := (FiniteEtale.pullback g).map (sc a)
  have hActX := finiteEtaleDeckDisplacement_mapCoefficients x fW sc₁ μ
    (constantCohomologyPullback g B 1 a) hAct''
  obtain ⟨w, hOrd, b, hP, hScale⟩ := M.exists_nativeSignedFibreChart j hj n q c hI hJ hL
    β avoidI avoidJ g z hz hI' hJ' e hc μ hμ D s hs hrad W sc hW
  let ι := baseToFunctionField (j ≫ M.toBase)
  have hnΩ : IsUnit ((n : ℕ) : Ω) := by
    simpa only [map_natCast] using hn.map ((algebraMap X.functionField Ω).comp ι)
  have : NeZero ((n : ℕ) : Ω) := ⟨hnΩ.ne_zero⟩
  obtain ⟨r, hr⟩ := IsSepClosed.exists_pow_nat_eq
    (algebraMap X.functionField Ω (j.functionFieldMap hj (M.ffEquiv (w.val : F)))) (n : ℕ)
  let sc₂ (ζ : rootsOfUnity (n : ℕ) K) : fW ⟶ fW := sc₁ (μ.symm ζ)
  have hRes := finiteResidue_of_cartesianRootDisplacement M n j hj hn w fW sc₂ (Ω := Ω)
    r hr b hP hScale aX hActX p
  rw [hp] at hRes
  exact hRes.trans (hOrd y)

end AnabelianGeometry.WeightFiltration
