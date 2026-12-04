/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BalancedGeometricResidueLift
public import Nyll.AnabelianGeometry.WeightFiltration.KummerAuxiliaryProduct

/-! # The relative Kummer classes for all marked auxiliary coordinates -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory Limits TopologicalSpace MonoidalCategory
open NeronModelInfra GoodReductionJacobian Scheme.Modules
open EtaleFundamentalGroups.Kummer EtaleFundamentalGroups.Cohomology
open scoped BigOperators

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth
attribute [local instance] FiniteEtale.finiteEtaleOverCategory
  FiniteEtale.finiteEtaleHasPullbacksAlong FiniteEtale.finiteEtaleIsStableUnderBaseChangeAlong

/-- All contrast coordinates come from actual relative horizontal-root classes. -/
theorem exists_relativeKummerContrastFamily
    {R : Type} [CommRing R] [IsDomain R] [HenselianLocalRing R]
    [IsAlgClosed (IsLocalRing.ResidueField R)]
    {C : Scheme} {c : C ⟶ Spec (.of R)}
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {D : RelativePic0Designation R c}
    (hPic : RelPicard.RepresentsRelSubPic c ε (RelPicard.algEquivZeroCut c ε) D)
    [Smooth D.toBase] [IsProper D.toBase]
    {ι : Type} [Finite ι] [DecidableEq ι] (i₀ : ι)
    (m : ι → SchemeHomOver (𝟙 (Spec (.of R))) c)
    (n : ℕ+) (hnR : IsUnit ((n : ℕ) : R)) [Finite (rootsOfUnity (n : ℕ) R)]
    (K F : Bool → Type) [∀ b, Field (K b)] [∀ b, IsAlgClosed (K b)] [∀ b, Field (F b)]
    [∀ b, Algebra (K b) (F b)]
    (M : ∀ b, CurveModel (K b) (F b)) (X : Bool → Scheme)
    [∀ b, IsIntegral (X b)] [∀ b, IsNormalIntegral (X b)] [∀ b, CompactSpace (X b)]
    (j : ∀ b, X b ⟶ (M b).C) [∀ b, IsOpenImmersion (j b)]
    (hj : ∀ b, DenseRange (j b))
    (e : ∀ b, R →+* K b) (μ : ∀ b, rootsOfUnity (n : ℕ) R ≃* rootsOfUnity (n : ℕ) (K b))
    (hμ : ∀ b ζ, μ b ζ = restrictRootsOfUnity (e b) (n : ℕ) ζ)
    (p : ∀ b, ι → SchemeHomOver (𝟙 (Spec (.of (K b)))) (M b).toBase)
    [∀ b i, IsClosedImmersion (p b i).val]
    (hp : ∀ b, Function.Injective (fun i ↦ (p b i).val (IsLocalRing.closedPoint (K b))))
    (y : ∀ b, ι → closedPoints (M b).C)
    (hy : ∀ b i, (y b i).val = (p b i).val (IsLocalRing.closedPoint (K b)))
    (v : ∀ b, ι → (M b).openBoundaryPlaces (j b))
    (hv : ∀ b i, (v b i).val = (M b).placeOfPoint (y b i)) :
    let t := 𝟙 (Spec (.of R))
    let T := pullback c t
    let I (i : ι) := (RelEffCartierDiv.ofPoint c (m i).val (m i).property).I
    ∀ {U : Scheme} [U.IsSeparated] [ConnectedSpace U] (q : U ⟶ T),
      (∀ w : U, ∀ i, q w ∉ (I i).support) →
      ∀ (g : ∀ b, X b ⟶ U) (z : ∀ b, (M b).C ⟶ T),
        (∀ b, g b ≫ q = j b ≫ z b) →
        (∀ b, g b ≫ (q ≫ pullback.snd c t) =
          (j b ≫ (M b).toBase) ≫ Spec.map (CommRingCat.ofHom (e b))) →
        (∀ b i, (I i).comap (z b) = (p b i).val.ker) →
        let B := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) R))
        ∃ a : {i : ι // i ≠ i₀} →
            Sheaf.H ((constantSheaf U.smallEtaleTopology AddCommGrpCat).obj B) 1,
          ∀ (k : {i : ι // i ≠ i₀}) b i, let Ω := SeparableClosure (X b).functionField
            let x := Spec.algebraMap (X b).functionField Ω ≫
              (X b).fromSpecStalk (genericPoint (X b))
            let B₁ := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) (K b)))
            let C₁ : B ⟶ B₁ := AddCommGrpCat.ofHom (μ b).toMonoidHom.toAdditive
            let a₁ := Sheaf.H.map ((constantSheaf (X b).smallEtaleTopology AddCommGrpCat).map C₁) 1
              (constantCohomologyPullback (g b) B 1 (a k))
            let hn := show IsUnit ((n : ℕ) : K b) by simpa only [map_natCast] using hnR.map (e b)
            finiteResidue (M b) n (j b) (hj b) hn x a₁ (v b i) =
              markedKummerContrast (n : ℕ) i₀ k i := by
  intro t T I U hSep hConn q hAvoid g z hSq hBase hMarks B
  let : Fintype ι := Fintype.ofFinite ι
  have hClass (k : {i : ι // i ≠ i₀}) :=
    exists_relativeKummerClass_with_balancedGeometricResidues hPic i₀ m n hnR
      (markedKummerContrast (n : ℕ) i₀ k) (sum_markedKummerContrast (n : ℕ) i₀ k)
      K F M X j hj e μ hμ p hp y hy v hv q hAvoid g z hSq hBase hMarks
  choose a ha using hClass
  exact ⟨a, ha⟩

end AnabelianGeometry.WeightFiltration
