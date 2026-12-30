module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Inertia.Tame.TameMixedInertiaArithmeticIndices
public import Nyll.AlgebraicCurves.Places.Ramification.TameMixedInertiaConstantIndices
public import Nyll.AlgebraicCurves.Places.Ramification.TamePlaceStabilizer
public import Nyll.EtaleFundamentalGroups.Inertia.GenericPlaceInertiaClosedImage

/-! # Cyclic geometric stabilizers from the original arithmetic tame cover -/

public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups.Tame

attribute [local instance] CurveModel.isIntegral CurveModel.smooth

/-- The actual geometric stabilizers over the boundary are cyclic whenever
the original arithmetic cover is tame and the geometric chart is its
constant extension. The characteristic may belong to the deck prime set. -/
theorem geometricStabilizer_isCyclic_of_arithmeticTame
    {k κ : Type} [Field k] [Field κ] [IsAlgClosed κ]
    [Algebra k κ] [Algebra.IsAlgebraic k κ] [Algebra.IsSeparable k κ]
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    [Algebra k X.functionField]
    (M : CurveModel k X.functionField) (j : X ⟶ M.C) [IsOpenImmersion j]
    (hgeneric : X.fromSpecStalk (genericPoint X) ≫ j =
      Spec.map (CommRingCat.ofHom M.ffEquiv.symm.toRingHom) ≫
        M.C.fromSpecStalk (genericPoint M.C))
    (W : FiniteEtale X) [IsConnected W] (htame : IsTame M.toBase j W) :
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let F := X.functionField
    let B := W.left.functionField
    let : Algebra F B := finiteEtaleFunctionFieldAlgebra W
    let : FiniteDimensional F B := finiteDimensional_functionField_of_finiteEtale_isConnected W
    ∀ {G L : Type} [Field G] [Field L]
      [Algebra k B] [Algebra k G] [Algebra k L] [Algebra κ G] [Algebra κ L]
      [Algebra B L] [Algebra F G] [Algebra G L] [Algebra F L]
      [IsScalarTower k κ G] [IsScalarTower k κ L] [IsScalarTower k F B] [IsScalarTower k B L]
      [IsScalarTower k F G] [IsScalarTower k G L] [IsScalarTower k F L]
      [IsScalarTower κ G L] [IsScalarTower F B L] [IsScalarTower F G L]
      [Algebra.IsIntegral B L] [Algebra.IsIntegral F G]
      [FiniteDimensional G L] [_root_.IsGalois G L] [IsCurveOver κ G]
      (_hgen : Algebra.adjoin B (Set.range (algebraMap κ L)) = ⊤)
      (S : Set (Place κ G)),
      (∀ v ∈ S, v.restrictConstants F (K := k) ∈ M.openBoundaryPlaces j) →
      ∀ x : Place.galoisPlacePreimage (L := L) S,
        IsCyclic (MulAction.stabilizer Gal(L/G) x) := by
  intro integral F B algFB finFB G L fG fL kB kG kL κG κL BL FG GL FL
    kκG kκL kFB kBL kFG kGL kFL κGL FBL FGL iBL iFG finGL gal curve hgen S hS x
  let : Algebra.IsIntegral F L := Algebra.IsIntegral.trans B
  apply Place.galoisPlacePreimage_stabilizer_isCyclic_of_isUnit_ramificationIndex S x
  rcases CharP.exists' k with hzero | ⟨p, hprime, hp⟩
  · let : CharZero k := hzero
    let : CharZero κ := charZero_of_injective_ringHom (algebraMap k κ).injective
    exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr x.val.ramificationIndex_pos.ne')
  · let : Fact p.Prime := hprime
    let : CharP k p := hp
    let : CharP κ p := charP_of_injective_ringHom (algebraMap k κ).injective p
    let w := x.val.restrictConstants B (K := k)
    have he : w.restrict F = (x.val.restrict G).restrictConstants F (K := k) := by
      apply Place.ext
      change (x.val.toValuationSubring.comap (algebraMap B L)).comap (algebraMap F B) =
        (x.val.toValuationSubring.comap (algebraMap G L)).comap (algebraMap F G)
      rw [ValuationSubring.comap_comap, ValuationSubring.comap_comap,
        ← IsScalarTower.algebraMap_eq F B L, ← IsScalarTower.algebraMap_eq F G L]
    have hw : w.restrict F ∈ M.openBoundaryPlaces j := he.symm ▸ hS _ x.property
    have hcop := ramificationIndex_coprime_of_isTame M j hgeneric W htame p w hw
    have hdiv : x.val.ramificationIndex G ∣ w.ramificationIndex F :=
      x.val.ramificationIndex_dvd_of_constantSquare hgen
    have hp' : p.Prime := Fact.out
    exact (CharP.isUnit_natCast_iff hp').mpr
      (hp'.coprime_iff_not_dvd.mp (hcop.coprime_dvd_right hdiv))

end EtaleFundamentalGroups.Tame
