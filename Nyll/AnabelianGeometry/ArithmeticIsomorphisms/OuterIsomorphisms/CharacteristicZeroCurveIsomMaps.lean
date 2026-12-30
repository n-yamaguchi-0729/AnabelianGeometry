/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.TameGeometricOuterCharZero

/-! # Isomorphism maps on the original curves over the coefficient field -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups.Tame ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u

variable (k : Type u) [Field k] [CharZero k]
  {C D X Y : Scheme.{u}} [IsIntegral C] [IsIntegral D] [IsIntegral X] [IsIntegral Y]
  (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
  (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
  [GeometricallyConnected (i ≫ d)]
  {Ω Λ : Type u} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
  (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y)

local notation "K" => AlgebraicClosure k
local notation "p" => arithmeticFundamentalGroupHom k K (j ≫ c) x
local notation "q" => arithmeticFundamentalGroupHom k K (i ≫ d) y
local notation "pT" => tameArithmeticProjection k K c j x
local notation "qT" => tameArithmeticProjection k K d i y
local notation "IsomK" => (Over.mk (j ≫ c) ≅ Over.mk (i ≫ d))

/-- The canonical map from curve isomorphisms over the field to the geometric
outer étale isomorphisms over its absolute Galois group. -/
def etaleCurveIsomMap (I : IsomK) :
    OuterEquiv (p).toMonoidHom (q).toMonoidHom :=
  geometricOuterOfSchemeIso k (j ≫ c) (i ≫ d) x y
    ((Over.forget _).mapIso I) I.hom.w

/-- The canonical tame map uses the actual étale-to-tame comparison. -/
def tameCurveIsomMap (I : IsomK) :
    OuterEquiv (pT).toMonoidHom (qT).toMonoidHom :=
  etaleTameGeometricOuterEquivOfCharZero k K c j x d i y
    (etaleCurveIsomMap k c d j i x y I)

/-- The canonical étale three-step map retains the full arithmetic labels. -/
def etaleThreeStepCurveIsomMap (I : IsomK) :
    OuterEquiv (arithmeticThreeStepProjection p).toMonoidHom
      (arithmeticThreeStepProjection q).toMonoidHom :=
  OuterEquiv.threeStep p q (etaleCurveIsomMap k c d j i x y I)

/-- The corresponding tame three-step map at the original geometric points. -/
def tameThreeStepCurveIsomMap (I : IsomK) :
    OuterEquiv (arithmeticThreeStepProjection pT).toMonoidHom
      (arithmeticThreeStepProjection qT).toMonoidHom :=
  etaleTameThreeStepOuterEquivOfCharZero k K c j x d i y
    (etaleThreeStepCurveIsomMap k c d j i x y I)

end AnabelianGeometry.ArithmeticIsomorphisms
