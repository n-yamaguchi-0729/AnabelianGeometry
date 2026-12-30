/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.RelativeCurveChart
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.RootScalingInvariants
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SplitCoverInvariants

/-! # Invariants on a split orbit over a Kummer chart -/

@[expose] public section

noncomputable section

open Polynomial JacobianVarieties.Kummer

namespace EtaleFundamentalGroups.Kummer

universe u v

variable {R : Type u} [CommRing R]

/-- The actual root scalings form an action by algebra automorphisms. -/
def kummerRootScalingMulHom (a : R) (n : ℕ) :
    rootsOfUnity n R →* (AdjoinRoot (X ^ n - C a) ≃ₐ[R] AdjoinRoot (X ^ n - C a)) where
  toFun := kummerRootScaleEquiv n a
  map_one' := by
    apply AlgEquiv.ext
    intro x
    change kummerRootScale n a 1 x = x
    rw [kummerRootScale_one]
    rfl
  map_mul' ζ η := by
    apply AlgEquiv.ext
    intro x
    change kummerRootScale n a (ζ * η) x = kummerRootScale n a ζ (kummerRootScale n a η x)
    rw [kummerRootScale_mul]
    rfl

/-- Over an orbit of split factors, the invariant algebra of the Kummer
scaling action is the chart obtained by taking the lower-degree root.
The stabilizer generator specifies the power identifying the two charts. -/
def splitKummerCoverInvariantAlgEquiv [IsDomain R] (a : R) {e m : ℕ}
    (he : 0 < e) (hm : 0 < m) {I : Type v} [MulAction (rootsOfUnity (e * m) R) I]
    [MulAction.IsPretransitive (rootsOfUnity (e * m) R) I] (i : I)
    (ζ : rootsOfUnity (e * m) R) (hζ : IsPrimitiveRoot (ζ.val : R) e) (hi : ζ • i = i)
    (hgen : ∀ g : rootsOfUnity (e * m) R, g • i = i → g ∈ Subgroup.zpowers ζ) :
    equivariantFunctionsSubalgebra (I := I) (kummerRootScalingMulHom a (e * m)) ≃ₐ[R]
      AdjoinRoot (X ^ m - C a) :=
  let ρ := kummerRootScalingMulHom a (e * m)
  let h := stabilizerFixedSubalgebra_eq_equalizer_of_generator ρ i ζ hi hgen
  (equivariantFunctionsEvalAlgEquiv ρ i).trans
    ((Subalgebra.equivOfEq _ _ h).trans (kummerRootScaleFixedAlgEquiv a he hm ζ hζ).symm)

/-- At an étale coordinate, the quotient of a split orbit is smooth over
the original relative curve base. -/
theorem smooth_splitKummerCoverInvariantAlgebra
    (B : Type u) [CommRing B] [IsDomain R] [Algebra B R] [Algebra B[X] R]
    [IsScalarTower B B[X] R] [Algebra.Etale B[X] R] {e m : ℕ}
    (he : 0 < e) (hm : 0 < m) {I : Type v} [MulAction (rootsOfUnity (e * m) R) I]
    [MulAction.IsPretransitive (rootsOfUnity (e * m) R) I] (i : I)
    (ζ : rootsOfUnity (e * m) R) (hζ : IsPrimitiveRoot (ζ.val : R) e) (hi : ζ • i = i)
    (hgen : ∀ g : rootsOfUnity (e * m) R, g • i = i → g ∈ Subgroup.zpowers ζ) :
    let a := algebraMap B[X] R X
    Algebra.Smooth B
      (equivariantFunctionsSubalgebra (I := I) (kummerRootScalingMulHom a (e * m))) := by
  intro a
  let E := splitKummerCoverInvariantAlgEquiv a he hm i ζ hζ hi hgen
  let : Algebra.Smooth B (AdjoinRoot (X ^ m - C a)) := smooth_adjoinRoot_of_etale_coordinate B R m
  exact Algebra.Smooth.of_equiv (E.symm.restrictScalars B)

end EtaleFundamentalGroups.Kummer
