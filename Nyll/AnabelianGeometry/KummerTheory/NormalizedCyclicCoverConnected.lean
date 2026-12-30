/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.KummerTheory.NamedRationalCyclicCoverModel
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected

/-!
# Connectedness of the original normalized cyclic cover

The actual named cover is the open inverse image in the integral projective
line. Its original generic root field supplies nonemptiness of that open.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open CategoryTheory.PreGaloisCategory AnabelianGeometry.KummerTheory
open scoped RatFunc

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

namespace AnabelianGeometry.KummerTheory

/-- The actual Kummer cover with equation (z^n=X) of the named model open
is connected. This holds over the original coefficient field. -/
theorem normalizedCyclicKummerCover_isConnected
    {k : Type} [Field k] {U : Scheme} [IsIntegral U] [CompactSpace U]
    (j : U ⟶ (projectiveLineRatFuncModel k).C)
    [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j] (hj : DenseRange j)
    (n : ℕ+) (S : Set (Place k (RatFunc k)))
    (u : Pic0.openKummerUnits k (RatFunc k) S n)
    (hi : ∀ (y : U) (x : closedPoints (projectiveLineRatFuncModel k).C),
      x.val = j y → (projectiveLineRatFuncModel k).placeOfPoint x ∉ S)
    (hn : IsUnit ((n : ℕ) : k)) (hu : (u.val : RatFunc k) = RatFunc.X) :
    IsConnected ((projectiveLineRatFuncModel k).openKummerCover S n hn u j hj hi) := by
  let M := projectiveLineRatFuncModel k
  let c := M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion
  let A := AdjoinRoot (Polynomial.X ^ (n : ℕ) - Polynomial.C (c (u.val : RatFunc k)))
  let W := M.openKummerCover S n hn u j hj hi
  let g : Spec (.of A) ⟶ U := M.openKummerGenericMap S n u j hj
  obtain ⟨eRoot, _, _, p, _, _, _, _, _, _, E, _, _⟩ :=
    namedRationalCyclicCover_exists_modelOpen j hj n S u hi hn hu
  let : IsDomain A := eRoot.toMulEquiv.isDomain (RatFunc k)
  let Y := (pullback p j : Scheme)
  let gY : Spec (.of A) ⟶ Y := g.toNormalization ≫ E.hom
  let : Nonempty Y := Nonempty.map gY (inferInstance : Nonempty (Spec (.of A)))
  let : IsIntegral M.C := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 1
  let : IsIntegral Y := isIntegral_of_isOpenImmersion (pullback.fst p j)
  let : ConnectedSpace W.left := E.hom.homeomorph.connectedSpace_iff.mpr inferInstance
  exact FiniteEtale.isConnected_of_connectedSpace_left W

end AnabelianGeometry.KummerTheory
