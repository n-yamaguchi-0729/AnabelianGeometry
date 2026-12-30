/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.StrictHenselianBoundaryNormalization
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapDataLeIsUnit
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurvePolynomialIsUnitAevalImpEtaleLevelSet
public import Nyll.JacobianVarieties.Picard.GroupLaw.RelativeGroupLawAbelJacobi
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Existence
public import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral

/-! # The relative Jacobian from a mark on a smooth proper curve -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry.RelPicard
open AlgebraicGeometry.SmoothProperCurve NeronModelInfra GoodReductionJacobian

namespace AnabelianGeometry.GeometricFundamentalGroup

universe u

/-- The actual finite étale boundary supplies a section over the strictly
Henselian base. Finite maps of invertible degree on the original curve
construct its relative Picard scheme with group law and Abel--Jacobi map. -/
theorem exists_relativePic0_of_finiteEtale_marked_smoothProper
    (R : Type u) [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R]
    [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    {C : Scheme.{u}} (c : C ⟶ Spec (.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c]
    (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)] [Nonempty I.subscheme] :
    ∃ (ε : SchemeHomOver (𝟙 (Spec (.of R))) c) (D : RelativePic0Designation R c)
      (hD : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
      (L : RelativeGroupLaw R D.toBase) (aj : SchemeHomOver c D.toBase),
      (∃ v : Spec (.of R) ⟶ I.subscheme, ε.val = v ≫ I.subschemeι) ∧
        AbelianSchemePropertyBundle R D.toBase ∧
        (∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (x y : SchemeHomOver t D.toBase),
          L.mul t x y = L.mul t y x) ∧
        (L.one (𝟙 (Spec (.of R)))).val = D.zeroSection ∧ ε.val ≫ aj.val = D.zeroSection ∧
        ∀ (K : Type u) [Field K] (t : Spec (.of K) ⟶ Spec (.of R)) (x : SchemeHomOver t c),
          Nonempty ((hD.poincare.pullbackAlong
              ⟨x.val ≫ aj.val, (Category.assoc _ _ _).trans
                ((congrArg (x.val ≫ ·) aj.property).trans x.property)⟩).L
            ≅ (RelEffCartierDiv.ofPoint c x.val x.property).lineBundle ⊗
              (RelEffCartierDiv.ofPoint c (t ≫ ε.val)
                ((Category.assoc _ _ _).trans
                  ((congrArg (t ≫ ·) ε.property).trans (Category.comp_id t)))).idealModule) := by
  let : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let : GeometricallyIntegral c := Smooth.geometricallyIntegral_of_geometricallyConnected c
  let z := Classical.choice (inferInstance : Nonempty I.subscheme)
  obtain ⟨v, _, hv, _⟩ :=
    EtaleFundamentalGroups.Kummer.exists_openSection_of_finiteEtale_strictHenselian
      (I.subschemeι ≫ c) z
  let ε : SchemeHomOver (𝟙 (Spec (.of R))) c :=
    ⟨v ≫ I.subschemeι, (Category.assoc v I.subschemeι c).trans hv⟩
  have hData (m₀ : ℕ) :
      ∃ F : FiniteMapData c ε, m₀ ≤ F.m ∧ F.LevelSetsGenericallyEtale := by
    obtain ⟨F, hm, hu⟩ := exists_finiteMapData_le_isUnit R c ε m₀
    exact ⟨F, hm, exists_polynomial_isUnit_aeval_imp_etale_levelSet R c ε F.U F.isAffineOpen_U
      F.mem_U_iff F.f F.m hu F.levelSet_free⟩
  obtain ⟨D, ⟨hD⟩, hs, hp, hg⟩ := exists_representsRelSubPic_of_local_finiteMapData R c ε hData
  obtain ⟨L, aj, hb, hc, hone, haj, hclass, _⟩ :=
    exists_relativeGroupLaw_abelJacobi_of_representsRelSubPic.{u, u} R c ε D hD hs hp hg
  exact ⟨ε, D, hD, L, aj, ⟨v, rfl⟩, hb, hc, hone, haj, hclass⟩

end AnabelianGeometry.GeometricFundamentalGroup
