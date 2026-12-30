/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricFiberMarkedTransport
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedFiberPathNaturality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PrimePowerMultiplicationTower

/-! # Pointed comparison through the original prime-power multiplication tower -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian ProCGroups
open GoodReductionJacobian.RelativeGroupLaw

namespace GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication

attribute [local instance] instIsProperBaseChangeStrAlgebraMap instSmoothBaseChangeStrAlgebraMap

variable {R E K Ω : Type} [CommRing R] [Field E] [Field K] [CharZero E] [CharZero K]
  [Algebra R E] [Algebra E K] [Algebra R K] [IsScalarTower R E K]
  [IsSepClosed K] [Field Ω]
  {J : Scheme} {j : J ⟶ Spec (.of R)} [IsProper j] [Smooth j]
  (G : RelativeGroupLaw R j) (hc : G.IsCommutative) (p : ℕ) [Fact p.Prime]

local notation "bRE" => Spec.algebraMap R E
local notation "bEK" => Spec.algebraMap E K
local notation "bRK" => Spec.algebraMap R K
local notation "jE" => pullback.snd j bRE
local notation "gE" => RelativeGroupLaw.baseChange (Spec.algebraMap R E) G
local notation "hcE" => IsCommutative.baseChange (Spec.algebraMap R E) hc
local notation "eJ" => relativeGroupBaseChangeTowerIso (F := E) (K := K) (j := j)
local notation "eSym" => pullbackSymmetry jE bEK
local notation "uEK" => relativeGroupBaseChangeTowerIteratedUnit (F := E) (K := K) G
local notation "uK" => relativeGroupBaseChangeTowerDirectUnit (K := K) G
local notation "uZ" => uEK ≫ Iso.hom eSym

omit [CharZero E] in
/-- The prime-power monodromy obtained through the intermediate coefficient
field agrees with the direct relative monodromy at the original unit. -/
theorem exists_originalPrimePowerTateHom_direct_of_towerImage
    {U : Scheme} (q : U ⟶ pullback bEK jE) (a : U ⟶ pullback j bRK)
    (h : q ≫ (Iso.inv eSym ≫ Iso.hom eJ) = a)
    (x : Spec (.of Ω) ⟶ U) (t : fiber (x ≫ q) ≅ fiber uZ) :
    let s := pointedFundamentalGroupHom (Iso.inv eSym) uZ uEK
      ((Category.assoc _ _ _).trans
        ((congrArg (uEK ≫ ·) (Iso.hom_inv_id eSym)).trans (Category.comp_id uEK)))
    ∃ β : fiber (x ≫ a) ≅ fiber uK, ∀ γ : π₁ᵉᵗ(x),
      (originalPrimePowerTateHom G hc p (β.conjAut (fundamentalGroupHom a x γ))).toAdd =
        TateModule.congr p (G.algPointsBaseChangeEquivOfTower (S := E) hc)
          (originalPrimePowerTateHom gE hcE p
            (s (t.conjAut (fundamentalGroupHom q x γ)))).toAdd := by
  intro s
  let m := Iso.inv eSym ≫ Iso.hom eJ
  have h₁ : uZ ≫ Iso.inv eSym = uEK := by
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h₂ : uEK ≫ Iso.hom eJ = uK := relativeGroupBaseChangeTowerIso_unit G
  have h₃ : uZ ≫ m = uK :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Iso.hom eJ) h₁).trans h₂)
  have hx : (x ≫ q) ≫ m = x ≫ a :=
    (Category.assoc _ _ _).trans (congrArg (x ≫ ·) h)
  let β := pointedFiberPathMap m (x ≫ q) uZ (x ≫ a) uK hx h₃ t
  refine ⟨β, fun γ => ?_⟩
  let v := t.conjAut (fundamentalGroupHom q x γ)
  let r := pointedFundamentalGroupHom (Iso.hom eJ) uEK uK h₂
  have hw : pointedFundamentalGroupHom m uZ uK h₃ v =
      β.conjAut (fundamentalGroupHom a x γ) :=
    pointedFundamentalGroupHom_comp_conjAut_pointedFiberPathMap
      m uZ uK h₃ q a h x t γ
  have hr : r (s v) = pointedFundamentalGroupHom m uZ uK h₃ v :=
    DFunLike.congr_fun (pointedFundamentalGroupHom_comp (Iso.inv eSym) (Iso.hom eJ)
      uZ uEK uK h₁ h₂) v
  have ht := originalPrimePowerTateHom_baseChangeTower G hc p (s v)
  change (originalPrimePowerTateHom G hc p (r (s v))).toAdd = _ at ht
  rw [hr, hw] at ht
  exact ht

end GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
