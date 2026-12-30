/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericPrimaryTateLinear
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperAbelJacobiPrimaryQuotient
public import Nyll.EtaleFundamentalGroups.Tame.MarkedAbelJacobiPrimaryReductionKernel

/-! # The reduction kernel of characteristic-primary tame specialization -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Tame GoodReductionJacobian NeronModelInfra
open GoodReductionJacobian.RelativeGroupLaw
open GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
open ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.GeometricFundamentalGroup

universe u

attribute [local instance] FiniteEtale.finiteEtaleOverCategory
  FiniteEtale.finiteEtaleHasPullbacksAlong FiniteEtale.finiteEtaleIsStableUnderBaseChangeAlong
attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

section Valuation

variable {R K : Type} [CommRing R] [IsDomain R] [HenselianLocalRing R]
  [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsAlgClosed (IsLocalRing.ResidueField R)] [Field K] [IsSepClosed K] [CharZero K] [Algebra R K]
  {C J : Scheme} (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyConnected c]
  {j : J ⟶ Spec (.of R)} [IsProper j] [Smooth j] [GeometricallyConnected j]
  (G : RelativeGroupLaw R j) (hc : G.IsCommutative)
  (V : ValuationSubring K) [Algebra R V] [IsScalarTower R V K]
  [Algebra R (IsLocalRing.ResidueField V)] [IsScalarTower R V (IsLocalRing.ResidueField V)]
  [Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField V)]
  [IsScalarTower R (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField V)]
  (mark : SchemeHomOver (𝟙 (Spec (.of R))) c)
  (aj : SchemeHomOver c j) (haj : mark.val ≫ aj.val = (G.one (𝟙 (Spec (.of R)))).val)
  (p : ℕ) [Fact p.Prime]

local notation "genericMark" => markedProperFiberPoint c mark (Spec.algebraMap R K)
local notation "genericUnit" => Subtype.val (RelativeGroupLaw.one
  (RelativeGroupLaw.baseChange (Spec.algebraMap R K) G) (𝟙 (Spec (CommRingCat.of K))))
local notation "genericAJ" => properFamilyFiberMap c j (Subtype.val aj) (Subtype.property aj)
  (Spec.algebraMap R K)

section Open

variable {Uη : Scheme} [IsIntegral Uη] [IsIntegral (Limits.pullback c (completeGenericBaseMap R K))]
  {L : Type} [Field L] [IsSepClosed L]
  (jη : Uη ⟶ Limits.pullback c (completeGenericBaseMap R K)) [IsOpenImmersion jη]
  (xη : Spec (.of L) ⟶ Uη) (yη : Spec (.of L) ⟶ Limits.pullback c (completeGenericBaseMap R K))
  (hη : xη ≫ jη = yη)

local notation "tameGenericGroup" => π₁ᵗ(pullback.snd c (completeGenericBaseMap R K), jη, xη)

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CharP k p]
  (s : Spec (.of k) ⟶ Spec (.of R)) (ι : IsLocalRing.ResidueField R →+* k)
  (hs : s = Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
  {Uₛ : Scheme} [IsIntegral Uₛ] [IsNormalIntegral Uₛ] [IsLocallyNoetherian Uₛ]
  [IsNormalIntegral (Limits.pullback c (completeGenericBaseMap R K))]
  (M : CurveModel k F) [IsNormalIntegral M.C] (eₛ : M.C ≅ Limits.pullback c s)
  (jₛ : Uₛ ⟶ M.C) [IsOpenImmersion jₛ] [QuasiCompact jₛ] [QuasiSeparated jₛ]
  (yₛ : Spec (.of (SeparableClosure Uₛ.functionField)) ⟶ Limits.pullback c s)
  (hₛ : (characteristicPrimaryGenericPoint Uₛ ≫ jₛ) ≫ eₛ.hom = yₛ)
  (t : fiber (yη ≫ pullback.fst c (completeGenericBaseMap R K)) ≅ fiber (yₛ ≫ pullback.fst c s))

local notation "specialTameGroup" =>
  π₁ᵗ(M.toBase, jₛ, characteristicPrimaryGenericPoint Uₛ)

/-- The literal geometric tame specialization with its canonical p-adic linear structure. -/
def characteristicPrimarySpecializationLinear :
    Additive (AbelianProPQuotient p tameGenericGroup) →ₗ[ℤ_[p]]
      Additive (AbelianProPQuotient p specialTameGroup) :=
  continuousHom_padicLinearMap p
    (AbelianProPQuotient.hasOpenNormalBasisInClass p tameGenericGroup)
    (AbelianProPQuotient.hasOpenNormalBasisInClass p specialTameGroup)
    (characteristicPrimarySpecialization R c s ι hs
      (completeGenericBaseMap R K) jη xη M eₛ jₛ p yη yₛ hη hₛ t)

local notation "nativeLinear" => characteristicPrimarySpecializationLinear
  c p jη xη yη hη s ι hs M eₛ jₛ yₛ hₛ t

local notation "nativeSp" => characteristicPrimarySpecialization R c s ι hs
  (completeGenericBaseMap R K) jη xη M eₛ jₛ p yη yₛ hη hₛ t

omit [IsNormalIntegral (Limits.pullback c (completeGenericBaseMap R K))] in
/-- The original characteristic-primary specialization kills only elements
whose original marked Abel–Jacobi Tate coordinates have zero reduction. -/
theorem characteristicPrimarySpecializationLinear_ker_le_reduction
    (path : fiber yη ≅ fiber genericMark) (hA : AbelianSchemePropertyBundle R j)
    (A : Additive (AbelianProPQuotient p tameGenericGroup) →ₗ[ℤ_[p]]
      TateModule p (G.AlgPoints hc K)) :
    let ajMap := @tameGenericMarkedAbelJacobiHom R K _ _ _ _ C J c _ j G mark aj haj
      Uη _ _ L _ _ jη _ xη yη hη path
    (∀ γ : tameGenericGroup,
      A (Additive.ofMul (AbelianProPQuotient.mk p tameGenericGroup γ)) =
        (originalPrimePowerTateHom (Ω := K) G hc p (ajMap γ)).toAdd) →
    LinearMap.ker nativeLinear ≤ LinearMap.ker ((valuationTateSpecialization V G hc p).comp A) := by
  intro ajMap hAcoord x hx
  obtain ⟨γ, hγ⟩ := AbelianProPQuotient.surjective_mk p tameGenericGroup x.toMul
  have hγx : Additive.ofMul (AbelianProPQuotient.mk p tameGenericGroup γ) = x :=
    congrArg Additive.ofMul hγ
  have hγSpec : nativeSp (AbelianProPQuotient.mk p tameGenericGroup γ) = 1 :=
    (congrArg nativeSp hγ).trans (congrArg Additive.toMul (LinearMap.mem_ker.mp hx))
  have hred := tameGenericMarkedAbelJacobiTateReduction_eq_one (K := K) (L := L)
    c G hc V mark aj haj p jη xη yη hη s ι hs M eₛ jₛ yₛ hₛ t path hA γ hγSpec
  have hredAdd : valuationTateSpecialization V G hc p
      ((originalPrimePowerTateHom (Ω := K) G hc p (ajMap γ)).toAdd) = 0 :=
    congrArg Multiplicative.toAdd hred
  apply LinearMap.mem_ker.mpr
  change valuationTateSpecialization V G hc p (A x) = 0
  exact (congrArg (valuationTateSpecialization V G hc p)
    ((congrArg A hγx).symm.trans (hAcoord γ))).trans hredAdd

end Open
end Valuation
end AnabelianGeometry.GeometricFundamentalGroup
