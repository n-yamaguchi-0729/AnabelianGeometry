/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Tame.MarkedAbelJacobiPrimaryMap
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricFiberMarkedTransport
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperGroupScheme

/-! # Comparison at the unit of the actual generic Abel–Jacobi image -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Tame GoodReductionJacobian NeronModelInfra
open GoodReductionJacobian.RelativeGroupLaw
open GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
open ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.GeometricFundamentalGroup

attribute [local instance] instIsProperBaseChangeStrAlgebraMap instSmoothBaseChangeStrAlgebraMap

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

omit [IsDomain R] [HenselianLocalRing R] [IsNoetherianRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsAlgClosed (IsLocalRing.ResidueField R)]
  [IsProper c] [GeometricallyConnected c] in
include haj hη in
/-- On each original tame representative, any comparison to the geometric
Jacobian unit gives the same marked Abel–Jacobi value. -/
theorem tameGenericMarkedAbelJacobiHom_eq_of_unitPath
    (path : fiber yη ≅ fiber genericMark)
    (t : fiber (yη ≫ genericAJ) ≅ fiber genericUnit) (γ : tameGenericGroup) :
    let old := (tameProjectionEquivOfCharZero (k := K) (Ω := L) (U := Uη)
      (Limits.pullback.snd c (completeGenericBaseMap R K)) jη xη).symm
    let q := pointedFundamentalGroupHom jη xη yη hη
    (@tameGenericMarkedAbelJacobiHom R K _ _ _ _ C J c _ j G mark aj haj
       Uη _ _ L _ _ jη _ xη yη hη path) γ =
      t.conjAut (fundamentalGroupHom genericAJ yη (q (old γ))) := by
  intro old q
  let r := fiberIsoPushAlong genericAJ yη genericMark path
  have hUnit : genericMark ≫ genericAJ = genericUnit :=
    markedProperFiberPoint_abelJacobi_eq_unit c mark (completeGenericBaseMap R K) G aj haj
  let s := r ≪≫ eqToIso (congrArg fiber hUnit)
  let b := q (old γ)
  have hb := fundamentalGroupHom_conjAut genericAJ yη genericMark path b
  change r.conjAut (fundamentalGroupHom genericAJ yη b) =
    fundamentalGroupHom genericAJ genericMark (path.conjAut b) at hb
  have hc (y : Spec (.of K) ⟶ Limits.pullback j (completeGenericBaseMap R K))
      (hy : genericMark ≫ genericAJ = y) (d : π₁ᵉᵗ(genericMark)) :
      pointedFundamentalGroupHom genericAJ genericMark y hy d =
        (eqToIso (congrArg fiber hy)).conjAut (fundamentalGroupHom genericAJ genericMark d) := by
    subst y
    rfl
  rw [tameGenericMarkedAbelJacobiHom_apply]
  change pointedFundamentalGroupHom genericAJ genericMark genericUnit hUnit
      (path.conjAut b) = t.conjAut (fundamentalGroupHom genericAJ yη b)
  rw [hc, ← hb, ← Iso.trans_conjAut]
  change s.conjAut _ = t.conjAut _
  let Gη := RelativeGroupLaw.baseChange (Spec.algebraMap R K) G
  have : GeometricallyConnected (baseChangeStr (Spec.algebraMap R K) j) :=
    inferInstanceAs (GeometricallyConnected (Limits.pullback.snd j (Spec.algebraMap R K)))
  have hcomm (a b : π₁ᵉᵗ(genericUnit)) : a * b = b * a :=
    Gη.fundamentalGroup_mul_comm a b
  have H := continuousConjAut_eq_conj t s (fundamentalGroupHom genericAJ yη b)
  change s.conjAut _ = _ at H
  rw [H, MulAut.conj_apply]
  let d : π₁ᵉᵗ(genericUnit) := Aut.of (t.symm ≪≫ s)
  let z := t.conjAut (fundamentalGroupHom genericAJ yη b)
  change d * z * d⁻¹ = z
  rw [hcomm d z, mul_inv_cancel_right]

end Open

end Valuation

end AnabelianGeometry.GeometricFundamentalGroup
