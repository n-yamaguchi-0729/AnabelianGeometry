/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicPointsEquivariance
public import Nyll.JacobianVarieties.Picard.BaseChange.ConormAlgebraicPoints
public import Nyll.JacobianVarieties.Picard.Torsion.DivisionPointDivisors
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianUnitMultiplicationAlgebraicPoints
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianUnitMonodromy
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianUnitTorsionFiber
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AlgebraicCurves.Models.ConstantExtension.CurveModelSemilinearFixedField

/-!
# Divisors of actual Abel--Jacobi division points

The Picard comparison and its coefficient equivariance are constructed from
the representing Picard scheme and the Abel--Jacobi point formula. A point
of the actual invertible-index multiplication fibre supplies a moving divisor and a
division function. Its coefficient displacement is proved to be the actual
multiplication-monodromy point, with no assumed action comparison.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.RelPicard AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve NeronModelInfra GoodReductionJacobian
open JacobianVarieties.Pic0.Proofs.ConormInjectivity.AlgebraicCurve.ConDesc
open scoped Pointwise

namespace JacobianVarieties.Picard

attribute [local instance]
  IsCurveOver.toHasPrincipalDivisors
  AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup
  AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace
  AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor
  AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0

/-- The actual division divisor difference is the conorm of the original
multiplication-monodromy point in the Picard coordinates furnished by the
Abel--Jacobi point formula. The index is invertible in the constants;
both the action and conorm comparisons are proved in arbitrary characteristic. -/
theorem exists_abelJacobi_division_divisor_displacement
    {K L Ω F₀ F : Type u} [Field K] [IsAlgClosed K]
    [Field L] [Algebra K L] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    [Algebra L Ω] [IsScalarTower K L Ω] [IsSepClosed Ω]
    [Field F₀] [Algebra K F₀] [IsCurveOver K F₀]
    [Field F] [Algebra Ω F] [IsCurveOver Ω F]
    [Algebra F₀ F] [Algebra K F]
    [IsScalarTower K F₀ F] [IsScalarTower K Ω F]
    (hfg : ∃ t : F₀, Transcendental K t ∧
      FiniteDimensional (IntermediateField.adjoin K ({t} : Set F₀)) F₀)
    (hfg' : ∃ t : F, Transcendental Ω t ∧
      FiniteDimensional (IntermediateField.adjoin Ω ({t} : Set F)) F)
    (hgen : IntermediateField.adjoin Ω (Set.range (algebraMap F₀ F)) = ⊤)
    (M₀ : CurveModel K F₀)
    [IsProper M₀.toBase] [SmoothOfRelativeDimension 1 M₀.toBase] [GeometricallyIntegral M₀.toBase]
    (ε : SchemeHomOver (𝟙 (Spec (.of K))) M₀.toBase)
    (D : RelativePic0Designation K M₀.toBase)
    (hD : RepresentsRelSubPic M₀.toBase ε (algEquivZeroCut M₀.toBase ε) D)
    [Smooth D.toBase] [IsProper D.toBase] [GeometricallyConnected D.toBase]
    (aj : SchemeHomOver M₀.toBase D.toBase)
    (hclass : ∀ (L : Type u) [Field L] (t : Spec (.of L) ⟶ Spec (.of K))
      (x : SchemeHomOver t M₀.toBase),
      Nonempty ((hD.poincare.pullbackAlong
        ⟨x.val ≫ aj.val, (Category.assoc _ _ _).trans
          ((congrArg (x.val ≫ ·) aj.property).trans x.property)⟩).L ≅
        (RelEffCartierDiv.ofPoint M₀.toBase x.val x.property).lineBundle ⊗
          (RelEffCartierDiv.ofPoint M₀.toBase (t ≫ ε.val)
            ((Category.assoc _ _ _).trans
              ((congrArg (t ≫ ·) ε.property).trans (Category.comp_id t)))).idealModule))
    (M : CurveModel Ω F) (eC : M.C ≅ pullback M₀.toBase (specMap K Ω))
    (heC : eC.hom ≫ pullback.snd M₀.toBase (specMap K Ω) = M.toBase)
    (hsq : ∀ (U : M₀.C.Opens) [Nonempty (Scheme.Opens.toScheme U)]
        [Nonempty (Scheme.Opens.toScheme
          ((eC.hom ≫ pullback.fst M₀.toBase (specMap K Ω)) ⁻¹ᵁ U))]
        (r : Γ(M₀.C, U)),
      M.ffEquiv.symm (M.C.germToFunctionField
        ((eC.hom ≫ pullback.fst M₀.toBase (specMap K Ω)) ⁻¹ᵁ U)
        (((eC.hom ≫ pullback.fst M₀.toBase (specMap K Ω)).app U).hom r)) =
      algebraMap F₀ F (M₀.ffEquiv.symm (M₀.C.germToFunctionField U r)))
    (u : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K L))) M₀.toBase)
    (x s : SchemeHomOver (𝟙 (Spec (.of Ω))) M.toBase)
    (hx : x.val ≫ eC.hom ≫ pullback.fst M₀.toBase (specMap K Ω) =
      Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫ u.val)
    (hs : s.val ≫ eC.hom ≫ pullback.fst M₀.toBase (specMap K Ω) =
      specMap K Ω ≫ ε.val)
    (n : ℕ+) (hn : IsUnit ((n : ℕ) : K)) :
    let G := RepresentsRelSubPic.relativeGroupLaw
      (P := algEquivZeroGroupCut M₀.toBase ε) hD
    let hc : G.IsCommutative := RepresentsRelSubPic.relativeGroupLaw_isCommutative
      (P := algEquivZeroGroupCut M₀.toBase ε) hD
    let j : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K L))) D.toBase :=
      ⟨u.val ≫ aj.val, (Category.assoc _ _ _).trans
        ((congrArg (u.val ≫ ·) aj.property).trans u.property)⟩
    let ξ := RelativeGroupLaw.AlgPoints.mapPoint (IsScalarTower.toAlgHom K L Ω) j
    ∀ (e₀ : Pic0 K F₀ ≃+ G.AlgPoints hc K),
      (∀ a : SchemeHomOver (𝟙 (Spec (.of K))) M₀.toBase,
        ∃ Dv : Divisor.degZero (K := K) (F := F₀),
          (Dv : Divisor K F₀) = Finsupp.single (M₀.pointEquivPlace a) 1 -
            Finsupp.single (M₀.pointEquivPlace ε) 1 ∧
          (RelativeGroupLaw.AlgPoints.toPoint (e₀ (Pic0.mk Dv))).val = a.val ≫ aj.val) →
    ∀ (τ : FiniteEtale.fiber ξ.val ≅ FiniteEtale.fiber (G.one (𝟙 (Spec (.of K)))).val)
      (z : (FiniteEtale.fiber ξ.val).obj (RelativeGroupLaw.UnitMultiplication.cover G hc ⟨n, hn⟩))
      (S : Finset (Place Ω F)),
    ∃ (e : Pic0 Ω F ≃+ G.AlgPoints hc Ω)
      (B E : Divisor.degZero (K := Ω) (F := F)) (f : F),
      (∀ a b : SchemeHomOver (𝟙 (Spec (.of Ω))) M.toBase,
        b.val ≫ eC.hom ≫ pullback.fst M₀.toBase (specMap K Ω) = specMap K Ω ≫ ε.val →
        ∃ Dv : Divisor.degZero (K := Ω) (F := F),
          (Dv : Divisor Ω F) = Finsupp.single (M.pointEquivPlace a) 1 -
            Finsupp.single (M.pointEquivPlace b) 1 ∧
          (RelativeGroupLaw.AlgPoints.toPoint (e (Pic0.mk Dv))).val =
            a.val ≫ eC.hom ≫ pullback.fst M₀.toBase (specMap K Ω) ≫ aj.val) ∧
      (B : Divisor Ω F) = Finsupp.single (M.pointEquivPlace x) 1 -
        Finsupp.single (M.pointEquivPlace s) 1 ∧
      e (Pic0.mk E) = RelativeGroupLaw.UnitMultiplication.fiberAlgPoint G hc ξ ⟨n, hn⟩ z ∧
      (∀ v ∈ (E : Divisor Ω F).support, v ∉ S) ∧
      f ≠ 0 ∧
      (∀ v : Place Ω F, v.ord f = (n : ℤ) * (E : Divisor Ω F) v -
        (B : Divisor Ω F) v) ∧
      ∀ σ : Ω ≃ₐ[L] Ω, ∃ (θ : M.C ≅ M.C) (γ : SemilinearAut Ω F),
        θ.hom ≫ eC.hom ≫ pullback.fst M₀.toBase (specMap K Ω) =
          eC.hom ≫ pullback.fst M₀.toBase (specMap K Ω) ∧
        θ.hom ≫ M.toBase =
          M.toBase ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) ∧
        SemilinearAut.baseAut γ = σ.toRingEquiv ∧
        (∀ (U : M.C.Opens) [Nonempty (Scheme.Opens.toScheme U)]
          [Nonempty (Scheme.Opens.toScheme (θ.hom ⁻¹ᵁ U))] (t : Γ(M.C, U)),
          γ • M.ffEquiv.symm (M.C.germToFunctionField U t) =
            M.ffEquiv.symm (M.C.germToFunctionField (θ.hom ⁻¹ᵁ U)
              ((θ.hom.app U).hom t))) ∧
        (∀ a b : SchemeHomOver (𝟙 (Spec (.of Ω))) M.toBase,
          b.val ≫ θ.hom = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ a.val →
            M.pointEquivPlace b = γ • M.pointEquivPlace a) ∧
        γ • (B : Divisor Ω F) = (B : Divisor Ω F) ∧
        γ • Pic0.mk E - Pic0.mk E =
          conPic0 hfg hfg' hgen (e₀.symm
            (RelativeGroupLaw.UnitMultiplication.monodromy G hc ⟨n, hn⟩
              (continuousConjAut τ
                (FiniteEtale.fundamentalGroupHom j.val
                  (Spec.map (CommRingCat.ofHom (algebraMap L Ω)))
                  (toAut (FiniteEtale.fiber
                    (Spec.map (CommRingCat.ofHom (algebraMap L Ω))))
                    (Ω ≃ₐ[L] Ω) σ)))).val) := by
  intro G hc j ξ e₀ hpoint₀ τ z S
  obtain ⟨e, hpoint, hequiv⟩ :=
    exists_pic0_algPoints_equivariant_of_abelJacobi M₀.toBase ε D hD aj hclass M eC heC
  obtain ⟨B, hB, hpB⟩ := hpoint x s hs
  have heB : e (Pic0.mk B) = RelativeGroupLaw.AlgPoints.ofPoint ξ := by
    apply RelativeGroupLaw.AlgPoints.toPoint_injective
    apply Subtype.ext
    change (RelativeGroupLaw.AlgPoints.toPoint (e (Pic0.mk B))).val = ξ.val
    rw [hpB]
    change x.val ≫ eC.hom ≫ pullback.fst M₀.toBase (specMap K Ω) ≫ aj.val =
      Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫ u.val ≫ aj.val
    simpa only [Category.assoc] using congrArg (fun v => v ≫ aj.val) hx
  have hQ : (n : ℕ) • RelativeGroupLaw.UnitMultiplication.fiberAlgPoint G hc ξ ⟨n, hn⟩ z =
      e (Pic0.mk B) :=
    (RelativeGroupLaw.UnitMultiplication.nsmul_fiberAlgPoint G hc ξ ⟨n, hn⟩ z).trans heB.symm
  obtain ⟨E, f, heE, havoid, hf, hord⟩ :=
    exists_divisor_of_algPoint_division G hc e (n : ℕ)
      (RelativeGroupLaw.UnitMultiplication.fiberAlgPoint G hc ξ ⟨n, hn⟩ z) B hQ S
  refine ⟨e, B, E, f, hpoint, hB, heE, havoid, hf, hord, ?_⟩
  intro σ
  obtain ⟨θ, γ, hproj, hbase, hγ, hfun, hplaces, he⟩ :=
    hequiv (σ.restrictScalars K)
  have hσL :
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap L Ω)) =
      Spec.map (CommRingCat.ofHom (algebraMap L Ω)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg (fun a : L →+* Ω => Spec.map (CommRingCat.ofHom a))
    exact RingHom.ext σ.commutes
  have hσK :
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ specMap K Ω = specMap K Ω :=
    RelativeGroupLaw.AlgPoints.specMap_comp_algebraMap (σ.restrictScalars K).toAlgHom
  have hxfix :
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
        x.val ≫ eC.hom ≫ pullback.fst M₀.toBase (specMap K Ω) =
      x.val ≫ eC.hom ≫ pullback.fst M₀.toBase (specMap K Ω) := by
    rw [hx, ← Category.assoc, hσL]
  have hsfix :
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
        s.val ≫ eC.hom ≫ pullback.fst M₀.toBase (specMap K Ω) =
      s.val ≫ eC.hom ≫ pullback.fst M₀.toBase (specMap K Ω) := by
    rw [hs, ← Category.assoc, hσK]
  have hγx := M.point_fixed_of_projection_fixed M₀.toBase (specMap K Ω) eC heC
    θ σ.toRingEquiv γ hproj hbase hplaces x hxfix
  have hγs := M.point_fixed_of_projection_fixed M₀.toBase (specMap K Ω) eC heC
    θ σ.toRingEquiv γ hproj hbase hplaces s hsfix
  have hγB : γ • (B : Divisor Ω F) = (B : Divisor Ω F) := by
    rw [hB, smul_sub, SemilinearAut.smul_single, SemilinearAut.smul_single, hγx, hγs]
  refine ⟨θ, γ, hproj, hbase, hγ, hfun, hplaces, hγB, ?_⟩
  apply e.injective
  rw [map_sub, he, heE,
    conorm_algPoints_of_point_formulas hfg hfg' hgen M₀ M eC heC hsq ε
      G hc aj e₀ e hpoint₀ hpoint, e₀.apply_symm_apply]
  exact RelativeGroupLaw.UnitMultiplication.fiberAlgPoint_field_displacement G hc j ⟨n, hn⟩ τ σ z

end JacobianVarieties.Picard
