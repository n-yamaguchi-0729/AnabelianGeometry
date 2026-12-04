/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.CuspPowerCovers
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveProPRank
public import Nyll.ProCGroups.Abelian.AbelianFinitePowerQuotient
public import Nyll.ProCGroups.Abelian.AbelianModPower

/-! # Finiteness of the power quotients of geometric abelianizations -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicCurve
open ProCGroups ProCGroups.Abelian AnabelianGeometry.CuspidalInertia

namespace AnabelianGeometry.GeometricFundamentalGroup

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The actual geometric abelianization of a characteristic-zero open curve
has a finite quotient by every positive power subgroup. -/
theorem finite_abelianModPower_of_geometricCurve
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
    (n : ℕ) (hn : 0 < n) : Finite (abelianModPower (Aut (FiniteEtale.fiber ξ)) n) := by
  let G := Aut (FiniteEtale.fiber ξ)
  let A := TopologicalAbelianization G
  let : TotallyDisconnectedSpace A :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)
  change Finite (A ⧸ (powMonoidHom (α := A) n).range)
  apply finite_powerQuotient_of_primary A n hn.ne'
  intro p hp _
  let P := AbelianProPQuotient p G
  change Finite (P ⧸ (powMonoidHom (α := P) n).range)
  have hpK : IsUnit (p : K) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hfin : Module.Finite ℤ_[p] (Additive P) := (finite_free_abelianProP_curve M j p hpK ξ).2
  have hG := topologicallyFinitelyGenerated_of_finite_padicModule p
    (AbelianProPQuotient.hasOpenNormalBasisInClass p G) hfin
  exact Subgroup.quotient_finite_of_isOpen _
    (isOpen_powRange_of_topologicallyFinitelyGenerated hG n hn)

end AnabelianGeometry.GeometricFundamentalGroup
