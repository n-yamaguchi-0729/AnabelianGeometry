/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.AlgebraicPoints

/-! # Integral linear combinations of points over any test scheme -/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw

variable {K : Type u} [Field K] {J : Scheme.{u}} {f : J ⟶ Spec (.of K)}
  (G : RelativeGroupLaw K f) (hc : G.IsCommutative)
  {T U : Scheme.{u}} {t : T ⟶ Spec (.of K)} {u : U ⟶ Spec (.of K)}
  {I : Type*} [Fintype I] (n : I → ℤ)

/-- Evaluation of a row of integral coefficients in the relative group law. -/
def pointSum (q : I → SchemeHomOver t f) : SchemeHomOver t f :=
  let _ := G.pointCommGroup hc t
  ∏ i, (q i) ^ (n i)

theorem pointSum_natural (s : SchemeHomOver u t) (q : I → SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp s (G.pointSum hc n q) =
      G.pointSum hc n (fun i => NeronModelInfra.schemeHomOverComp s (q i)) := by
  let _ := G.pointCommGroup hc t
  let _ := G.pointCommGroup hc u
  let h := G.restrictionHom t u s.val s.property
  change h (∏ i, (q i) ^ (n i)) = ∏ i, h (q i) ^ (n i)
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => map_zpow h (q i) (n i)

/-- For an affine test over an algebra, this sum is the ordinary additive
sum in the group of algebra-valued points. -/
theorem pointSum_algPoints {A : Type u} [CommRing A] [Algebra K A]
    (q : I → G.AlgPoints hc A) :
    G.pointSum hc n (fun i => AlgPoints.toPoint (q i)) =
      AlgPoints.toPoint (∑ i, n i • q i) := rfl

theorem pointSum_val {A : Type u} [CommRing A] [Algebra K A]
    {a : Spec (.of A) ⟶ Spec (.of K)} (ha : a = Spec.algebraMap K A)
    (z : I → SchemeHomOver a f) (q : I → G.AlgPoints hc A)
    (hz : ∀ i, (z i).val = (AlgPoints.toPoint (q i)).val) :
    (G.pointSum hc n z).val = (AlgPoints.toPoint (∑ i, n i • q i)).val := by
  subst a
  have he : z = (fun i => AlgPoints.toPoint (q i)) := funext fun i => Subtype.ext (hz i)
  rw [he, pointSum_algPoints]

end GoodReductionJacobian.RelativeGroupLaw
