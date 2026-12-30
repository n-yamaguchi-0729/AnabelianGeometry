/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Tame.MarkedAbelJacobiPrimaryReduction

/-! # The original Tate reduction vanishes on the tame specialization kernel -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Tame GoodReductionJacobian NeronModelInfra
open GoodReductionJacobian.RelativeGroupLaw
open GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
open ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.GeometricFundamentalGroup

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
  (hη : xη ≫ jη = yη) (r : fiber yη ≅ fiber genericMark)

local notation "tameGenericGroup" => π₁ᵗ(pullback.snd c (completeGenericBaseMap R K), jη, xη)

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CharP k p]
  (s : Spec (.of k) ⟶ Spec (.of R)) (ι : IsLocalRing.ResidueField R →+* k)
  (hs : s = Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
  {Uₛ : Scheme} [IsIntegral Uₛ] [IsNormalIntegral Uₛ] [IsLocallyNoetherian Uₛ]
  [IsNormalIntegral (Limits.pullback c (completeGenericBaseMap R K))]
  (M : CurveModel k F) [IsNormalIntegral M.C] (eₛ : M.C ≅ pullback c s)
  (jₛ : Uₛ ⟶ M.C) [IsOpenImmersion jₛ] [QuasiCompact jₛ] [QuasiSeparated jₛ]
  (yₛ : Spec (.of (SeparableClosure Uₛ.functionField)) ⟶ pullback c s)
  (hₛ : (characteristicPrimaryGenericPoint Uₛ ≫ jₛ) ≫ eₛ.hom = yₛ)
  (t : fiber (yη ≫ pullback.fst c (completeGenericBaseMap R K)) ≅ fiber (yₛ ≫ pullback.fst c s))

omit [IsNormalIntegral (Limits.pullback c (completeGenericBaseMap R K))] in
include haj hη in
/-- The original tame specialization kernel kills the valuation-reduced
Tate coordinates of the original marked Abel–Jacobi map. -/
theorem tameGenericMarkedAbelJacobiTateReduction_eq_one
    (path : fiber yη ≅ fiber genericMark)
    (hA : AbelianSchemePropertyBundle R j) (γ : tameGenericGroup)
    (hγ : characteristicPrimarySpecialization R c s ι hs
      (completeGenericBaseMap R K) jη xη M eₛ jₛ p yη yₛ hη hₛ t
      (AbelianProPQuotient.mk p tameGenericGroup γ) = 1) :
    let w := tameGenericMarkedAbelJacobiTateReduction (K := K) (L := L)
      c G hc V mark aj haj p jη xη yη hη path
    w.toMonoidHom.toFun γ = 1 := by
  intro w
  let old := (tameProjectionEquivOfCharZero (k := K) (Ω := L) (U := Uη)
    (Limits.pullback.snd c (completeGenericBaseMap R K)) jη xη).symm
  let q := pointedFundamentalGroupHom jη xη yη hη
  have hb := proper_primary_class_eq_one_of_tame_specialization (K := K) (L := L)
    c p jη xη yη hη s ι hs M eₛ jₛ yₛ hₛ t γ hγ
  let b : π₁ᵉᵗ(yη) := q (old γ)
  have hred := valuationTateSpecialization_abelJacobi_of_proper_primary_specialization_eq_one
    c G hc V mark aj haj p hA s ι hs yη yₛ path t b hb
  have happ := tameGenericMarkedAbelJacobiHom_apply (K := K) (L := L)
    c G mark aj haj jη xη yη hη path γ
  let eval (a : π₁ᵉᵗ(genericUnit)) :
      TateModule p (G.AlgPoints hc (IsLocalRing.ResidueField V)) :=
    valuationTateSpecialization V G hc p ((originalPrimePowerTateHom (Ω := K) G hc p a).toAdd)
  apply Multiplicative.toAdd.injective
  exact (congrArg eval happ).trans hred

end Open
end Valuation
end AnabelianGeometry.GeometricFundamentalGroup
