/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OverQuotient.CoefficientProjection
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.DescendedOpenPrimaryGalois
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.DescendedOpenTateInertiaRepresentatives
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GeometricPrimaryLinearEquivariance
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAbelJacobiPrimaryComposite

/-! # The Abel–Jacobi coordinate for valuation inertia on the descended open -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory Limits
open AlgebraicGeometry.RelPicard EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open GoodReductionJacobian GoodReductionJacobian.RelativeGroupLaw
open GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.GeometricFundamentalGroup

open CategoryTheory.PreGaloisCategory CategoryTheory.MonoidalCategory
open NeronModelInfra JacobianVarieties.Kummer

namespace AnabelianGeometry.WeightFiltration

variable {R E K Ω : Type} [CommRing R]
  [Field E] [Field K] [CharZero E] [CharZero K] [IsAlgClosed K]
  [Algebra R E] [Algebra E K] [Algebra R K] [IsScalarTower R E K]
  [IsSepClosure E K] [Field Ω] [IsSepClosed Ω]
  [Algebra E Ω] [Algebra K Ω] [IsScalarTower E K Ω]
  {C U : Scheme} (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyConnected c]
  (i : U ⟶ Limits.pullback c (Spec.algebraMap R E)) [IsOpenImmersion i]
  [CompactSpace U] [QuasiSeparatedSpace U]
  [IsIntegral (Limits.pullback c (Spec.algebraMap R K))]

local notation "bRE" => Spec.algebraMap R E
local notation "bRK" => Spec.algebraMap R K
local notation "bEK" => Spec.algebraMap E K
local notation "cE" => pullback.snd c bRE
local notation "cK" => pullback.snd c bRK
local notation "sE" => i ≫ cE
local notation "Ubar" => Limits.pullback bEK sE

variable [IsIntegral (Limits.pullback (Spec.algebraMap E K)
  (i ≫ Limits.pullback.snd c (Spec.algebraMap R E)))]
variable (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap E K)
  (i ≫ Limits.pullback.snd c (Spec.algebraMap R E)))
variable (V : ValuationSubring K) (p : ℕ) [Fact p.Prime]
variable (mark : SchemeHomOver (𝟙 (Spec (.of R))) c)
  (D : RelativePic0Designation R c) (hD : RepresentsRelSubPic c mark (algEquivZeroCut c mark) D)
  [Smooth D.toBase] [IsProper D.toBase] [GeometricallyConnected D.toBase]
  (aj : SchemeHomOver c D.toBase)

local notation "G" => RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c mark) hD
local notation "hc" => RepresentsRelSubPic.relativeGroupLaw_isCommutative
  (P := algEquivZeroGroupCut c mark) hD

attribute [local instance] AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd

/-- The actual Abel–Jacobi linear map intertwines valuation inertia
on the descended geometric open with the indicated coefficient correction. -/
theorem exists_descendedOpen_jacobianPrimaryInertiaCoordinate
    (h : bRK = bEK ≫ bRE)
    (hcls : ∀ (L : Type) [Field L] (t : Spec (.of L) ⟶ Spec (.of R))
      (x : SchemeHomOver t c),
      Nonempty ((hD.poincare.pullbackAlong
        ⟨x.val ≫ aj.val, (Category.assoc _ _ _).trans
          ((congrArg (x.val ≫ ·) aj.property).trans x.property)⟩).L ≅
        (RelEffCartierDiv.ofPoint c x.val x.property).lineBundle ⊗
          (RelEffCartierDiv.ofPoint c (t ≫ mark.val)
            ((Category.assoc _ _ _).trans
              ((congrArg (t ≫ ·) mark.property).trans (Category.comp_id t)))).idealModule))
    (haj : mark.val ≫ aj.val = ((G).one (𝟙 (Spec (.of R)))).val)
    (hcoef : x ≫ pullback.fst bEK sE = ξ K Ω)
    (hbase : (x ≫ pullback.snd bEK sE) ≫ sE = ξ E Ω)
    (f : (V.inertiaSubgroup E) →* (V.inertiaSubgroup E)) :
    let δ := coefficientProjectionConjugator E K Ω sE (x ≫ pullback.snd bEK sE) hbase
    (∀ d : V.inertiaSubgroup E, (f d).val.val = δ * d.val.val * δ⁻¹) →
    let jη := descendedOpenEtaInclusion c bRE bRK h i
    let _ : IsOpenImmersion jη := descendedOpen_isOpenImmersion c bRE bRK h i
    ∀ path : fiber (x ≫ jη) ≅ fiber (markedProperFiberPoint c mark bRK),
    let e := tameProjectionEquivOfCharZero cK jη x
    let l := ((V.decompositionSubgroup E).subtype.comp (V.inertiaSubgroup E).subtype).comp f
    let ρ := (geometricPrimaryGaloisRepresentation E K sE x p (TwoPrimeSet.primaryCongr p e)).comp l
    let a := @tameGenericMarkedAbelJacobiHom R K _ _ _ _ C D.P c _ D.toBase G mark aj haj
      (Ubar) _ _ Ω _ _ jη _ x (x ≫ jη) rfl path
    let op := (fundamentalGroupHom jη x).comp (ContinuousMonoidHom.ofClass e.symm)
    ∃ A : Additive (AbelianProPQuotient p (π₁ᵗ(cK, jη, x))) →ₗ[ℤ_[p]]
        TateModule p ((G).AlgPoints hc K),
      Function.Surjective A ∧
      (∀ g : π₁ᵗ(cK, jη, x),
        A (Additive.ofMul (AbelianProPQuotient.mk p (π₁ᵗ(cK, jη, x)) g)) =
          (originalPrimePowerTateHom G hc p (a g)).toAdd) ∧
      LinearMap.ker A ≤ LinearMap.ker (AbelianProPQuotient.mapLinear p (π₁ᵗ(cK, jη, x)) op) ∧
      ∀ (d : V.inertiaSubgroup E) (g : π₁ᵗ(cK, jη, x)),
        let q := Additive.ofMul (AbelianProPQuotient.mk p (π₁ᵗ(cK, jη, x)) g)
        A (ρ d q) = valuationInertiaTateRepresentation V G hc E p d (A q) := by
  intro δ hf jη hj path e l ρ a op
  let : IsOpenImmersion jη := hj
  have hTate := exists_descendedOpen_tate_inertia_representatives
    (R := R) (E := E) (K := K) (Ω := Ω) (C := C) (J := D.P) (U := U)
    c D.toBase aj.val aj.property G hc p i x V h hcoef hbase
  obtain ⟨β, hβ⟩ := hTate
  obtain ⟨A, hAsurj, hAvalues, hAker, hValue⟩ :=
    exists_tameGenericMarkedAbelJacobiPrimaryLinear_composite c mark D hD aj p jη x hcls haj path β
  refine ⟨A, hAsurj, hAvalues, hAker, ?_⟩
  intro d γ q
  let aK := properFamilyFiberMap c D.toBase aj.val aj.property bRK
  let σ := valuationInertiaTateRepresentation V G hc E p
  let Fcoord (g : π₁ᵉᵗ(x)) : TateModule p ((G).AlgPoints hc K) :=
    (originalPrimePowerTateHom G hc p (β.conjAut (fundamentalGroupHom (jη ≫ aK) x g))).toAdd
  have hAact (d : V.inertiaSubgroup E) (g : π₁ᵉᵗ(x)) :
      ∃ g', geometricPrimaryGaloisAut E K sE x p (l d)
        (AbelianProPQuotient.mk p (π₁ᵉᵗ(x)) g) = AbelianProPQuotient.mk p (π₁ᵉᵗ(x)) g' ∧
        Fcoord g' = σ d (Fcoord g) := by
    obtain ⟨g', hγ, hg'⟩ := hβ d g
    let act (γ : Gal(K/E)) := geometricPrimaryGaloisAut E K sE x p γ
      (AbelianProPQuotient.mk p (π₁ᵉᵗ(x)) g)
    have hLabel : l d = δ * d.val.val * δ⁻¹ := hf d
    have hMove : act (δ * d.val.val * δ⁻¹) = AbelianProPQuotient.mk p (π₁ᵉᵗ(x)) g' := hγ
    exact ⟨g', (congrArg act hLabel).trans hMove, hg'⟩
  obtain ⟨g, rfl⟩ := e.surjective γ
  have hg := geometricPrimaryLinear_equivariant_of_representatives
    (T := π₁ᵗ(cK, jη, x)) sE x p e l σ A Fcoord hValue hAact d g
  exact hg

end AnabelianGeometry.WeightFiltration
