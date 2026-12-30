/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.AlgebraicPoints
public import Nyll.EtaleFundamentalGroups.GaloisCovers.Basic
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FundamentalGroup
public import Mathlib.GroupTheory.OrderOfElement

/-! # Algebraic point maps of finite étale isogenies -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra

universe u

namespace GoodReductionJacobian.RelativeGroupLaw.AlgPoints

variable {k K : Type u} [Field k] [Field K] [IsSepClosed K] [Algebra k K]
  {A B : Scheme.{u}} {f : A ⟶ Spec (.of k)} {g : B ⟶ Spec (.of k)}
  {L : RelativeGroupLaw k f} {L' : RelativeGroupLaw k g}
  {hc : L.IsCommutative} {hc' : L'.IsCommutative}
  (φ : SchemeHomOver f g) (hφ : L.IsHom L' φ) [IsFiniteEtale φ.val]

/-- The solutions of the algebraic point map above a given point are precisely the
points of the actual finite étale geometric fibre. -/
private def postcompFiberEquiv (y : L'.AlgPoints hc' K) :
    {x : L.AlgPoints hc K // postcomp φ hφ K x = y} ≃
      (FiniteEtale.fiber (toPoint y).val).obj (FiniteEtale.mk φ.val) := by
  let W := FiniteEtale.mk φ.val
  let e := FiniteEtale.fiberObjEquivHom (toPoint y).val W
  apply Equiv.trans _ e.symm
  refine
    { toFun := fun x => Over.homMk (toPoint x.val).val ?_
      invFun := fun q => ?_
      left_inv := fun x => ?_
      right_inv := fun q => ?_ }
  · exact congrArg (fun z : L'.AlgPoints hc' K => (toPoint z).val) x.property
  · let q' : Spec (.of K) ⟶ A := q.left
    have hq : q' ≫ φ.val = (toPoint y).val := q.w
    let x : SchemeHomOver (Spec.algebraMap k K) f := ⟨q', calc
      q' ≫ f = q' ≫ φ.val ≫ g := congrArg (fun z => q' ≫ z) φ.property.symm
      _ = (q' ≫ φ.val) ≫ g := (Category.assoc _ _ _).symm
      _ = (toPoint y).val ≫ g := congrArg (fun z => z ≫ g) hq
      _ = Spec.algebraMap k K := (toPoint y).property⟩
    exact ⟨ofPoint x, toPoint_injective (Subtype.ext hq)⟩
  · exact Subtype.ext (toPoint_injective (Subtype.ext rfl))
  · ext
    rfl

/-- The points of a fibre of the additive map have cardinality equal to
the rank of the finite étale morphism at the given point. -/
theorem natCard_postcompFiber (y : L'.AlgPoints hc' K) :
    Nat.card {x : L.AlgPoints hc K // postcomp φ hφ K x = y} =
      φ.val.finrank ((toPoint y).val (IsLocalRing.closedPoint K)) :=
  (Nat.card_congr (postcompFiberEquiv φ hφ y)).trans
    (FiniteEtale.natCard_fiber_eq_finrank (toPoint y).val (FiniteEtale.mk φ.val))

/-- A finite étale group morphism of positive constant degree is surjective on
separably closed points, and its pointwise kernel is killed by the degree. -/
theorem postcomp_surjective_and_kernel_killed_of_finrank
    (d : ℕ) (hd : 0 < d) (hRank : ∀ b, φ.val.finrank b = d) :
    Function.Surjective (postcomp (hc := hc) (hc' := hc') φ hφ K) ∧
      ∀ x, postcomp (hc := hc) (hc' := hc') φ hφ K x = 0 → d • x = 0 := by
  let a : L.AlgPoints hc K →+ L'.AlgPoints hc' K := postcomp φ hφ K
  have hCard (y : L'.AlgPoints hc' K) : Nat.card {x // a x = y} = d :=
    (natCard_postcompFiber (hc := hc) φ hφ y).trans (hRank _)
  constructor
  · intro y
    have hPos : 0 < Nat.card {x // a x = y} := (hCard y).symm ▸ hd
    obtain ⟨⟨x, hx⟩⟩ := (Nat.card_pos_iff.mp hPos).1
    exact ⟨x, hx⟩
  · intro x hx
    let z : a.ker := ⟨x, hx⟩
    have hKer : Nat.card a.ker = d := hCard 0
    have hz : d • z = 0 := hKer ▸ card_nsmul_eq_zero' (x := z)
    exact congrArg (fun u : a.ker => u.val) hz

end GoodReductionJacobian.RelativeGroupLaw.AlgPoints
