/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianTateBasePoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PrimePowerMonodromyResidual
public import Nyll.JacobianVarieties.Kummer.AbelJacobiTate
public import Nyll.ProCGroups.Abelian.MaximalAbelianProP
public import Nyll.ProCGroups.FiniteGroups.PrimeSigma

/-! # The kernel of prime-power Abel–Jacobi monodromy -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.RelPicard
open AlgebraicCurve CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.PreGaloisCategory
open GoodReductionJacobian NeronModelInfra ProCGroups ProCGroups.ProC ProCGroups.Abelian
open GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication

namespace JacobianVarieties.Kummer

private theorem sigmaSingleton_class_eq_one_iff
    (p : ℕ) [Fact p.Prime] {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (g : H) :
    QuotientGroup.mk'
        (proCResidualCore (FiniteGroupClass.sigmaGroup ({p} : Set ℕ))
          (TopologicalAbelianization H)) (TopologicalAbelianization.mk H g) = 1 ↔
      g ∈ AbelianProPQuotient.kernel p H := by
  let a := TopologicalAbelianization.mk H g
  calc
    _ ↔ a ∈ proCResidualCore (FiniteGroupClass.sigmaGroup ({p} : Set ℕ))
        (TopologicalAbelianization H) := QuotientGroup.eq_one_iff a
    _ ↔ a ∈ proCResidualCore (FiniteGroupClass.pGroup p) (TopologicalAbelianization H) := by
      rw [FiniteGroupClass.sigmaGroup_singleton_eq_pGroup p]
    _ ↔ _ := (QuotientGroup.eq_one_iff a).symm

/-- At any geometric point of the proper curve, actual Abel–Jacobi followed
by native prime-power multiplication monodromy kills exactly the original
maximal abelian pro-p kernel. -/
theorem abelJacobi_primePowerMonodromy_ker_eq
    {K F : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F) [GeometricallyIntegral M.toBase]
    (mark : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase)
    (D : RelativePic0Designation K M.toBase)
    (hD : RepresentsRelSubPic M.toBase mark (algEquivZeroCut M.toBase mark) D)
    [Smooth D.toBase] [IsProper D.toBase] [GeometricallyConnected D.toBase]
    (aj : SchemeHomOver M.toBase D.toBase)
    (hclass : ∀ (L : Type u) [Field L] (t : Spec (.of L) ⟶ Spec (.of K))
      (x : SchemeHomOver t M.toBase),
      Nonempty ((hD.poincare.pullbackAlong
        ⟨x.val ≫ aj.val, (Category.assoc _ _ _).trans
          ((congrArg (x.val ≫ ·) aj.property).trans x.property)⟩).L ≅
        (RelEffCartierDiv.ofPoint M.toBase x.val x.property).lineBundle ⊗
          (RelEffCartierDiv.ofPoint M.toBase (t ≫ mark.val)
            ((Category.assoc _ _ _).trans
              ((congrArg (t ≫ ·) mark.property).trans (Category.comp_id t)))).idealModule))
    (p : ℕ) [Fact p.Prime]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (basePoint : Spec (.of Ω) ⟶ M.C) :
    let G := RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut M.toBase mark) hD
    let hc : RelativeGroupLaw.IsCommutative G := fun {T} t x y =>
      RepresentsRelSubPic.relativeGroupLaw_isCommutative
        (P := algEquivZeroGroupCut M.toBase mark) hD (T := T) t x y
    ∀ β : fiber (basePoint ≫ aj.val) ≅ fiber (G.one (𝟙 (Spec (.of K)))).val,
      ((toPrimePowerTateHom p G hc).comp
        ((ContinuousMonoidHom.ofClass (continuousConjAut β)).comp
          (fundamentalGroupHom aj.val basePoint))).toMonoidHom.ker =
        AbelianProPQuotient.kernel p (π₁ᵉᵗ(basePoint)) := by
  intro G hc β
  let sigma : Set ℕ := {p}
  let hI (n : sigmaTorsionIndices sigma) : IsUnit ((n.val : ℕ) : K) := unitIndex_charZero n.val
  obtain ⟨E, hE⟩ := exists_abelJacobi_sigmaTate_equiv M mark D hD aj hclass sigma hI Ω basePoint
  ext γ
  let τ := continuousConjAut β (fundamentalGroupHom aj.val basePoint γ)
  change toPrimePowerTateHom p G hc τ = 1 ↔ γ ∈ AbelianProPQuotient.kernel p (π₁ᵉᵗ(basePoint))
  have hunit : toPrimePowerTateHom p G hc τ = 1 ↔ toSigmaTateHom G hc sigma hI τ = 1 := by
    change τ ∈ (toPrimePowerTateHom p G hc).toMonoidHom.ker ↔
      τ ∈ (toSigmaTateHom G hc sigma hI).toMonoidHom.ker
    rw [toPrimePowerTateHom_ker_eq_residualCore, toSigmaTateHom_ker_eq_residualCore]
    change τ ∈ proCResidualCore (FiniteGroupClass.pGroup p) _ ↔
      τ ∈ proCResidualCore (FiniteGroupClass.sigmaGroup ({p} : Set ℕ)) _
    rw [FiniteGroupClass.sigmaGroup_singleton_eq_pGroup p]
  let q := QuotientGroup.mk'
    (proCResidualCore (FiniteGroupClass.sigmaGroup sigma)
      (TopologicalAbelianization (π₁ᵉᵗ(basePoint))))
    (TopologicalAbelianization.mk (π₁ᵉᵗ(basePoint)) γ)
  have hq : E q = toSigmaTateHom G hc sigma hI τ :=
    (hE γ).trans (fundamentalGroupSigmaEquivTateAt_eq G hc sigma hI (basePoint ≫ aj.val) β
      (fundamentalGroupHom aj.val basePoint γ))
  have hsigma : toSigmaTateHom G hc sigma hI τ = 1 ↔ q = 1 := by
    constructor
    · intro h
      exact E.injective (hq.trans (h.trans E.map_one.symm))
    · intro h
      exact hq.symm.trans ((congrArg E h).trans E.map_one)
  exact hunit.trans (hsigma.trans (sigmaSingleton_class_eq_one_iff p γ))

end JacobianVarieties.Kummer
