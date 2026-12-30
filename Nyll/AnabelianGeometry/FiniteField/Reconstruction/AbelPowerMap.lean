/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelRelativeSum
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSchemePower

/-! # The morphism of powers defined by a matrix of Abel sums -/

@[expose] public noncomputable section

universe u

open CategoryTheory NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry.SchemePower

variable {K : Type u} [Field K] {C J : Scheme.{u}}
  {c : C ⟶ Spec (.of K)} {f : J ⟶ Spec (.of K)}
  {I B : Type*} [Fintype I] (X : SchemePower c I) (Y : SchemePower f B)
  (G : RelativeGroupLaw K f) (hc : G.IsCommutative)
  (aj : SchemeHomOver c f) (n : B → I → ℤ)

local infixl:80 " ⊚ " => NeronModelInfra.schemeHomOverComp

/-- Apply the given map in each factor and then take the indicated
integral sums in the commutative group scheme. -/
def abelMatrix : SchemeHomOver X.base Y.base :=
  (Y.points X.base).symm fun j => G.pointSum hc (n j) fun i => X.proj i ⊚ aj

theorem abelMatrix_proj {T : Scheme.{u}} {t : T ⟶ Spec (.of K)}
    (x : SchemeHomOver t X.base) (j : B) :
    x.val ≫ (X.abelMatrix Y G hc aj n).val ≫ (Y.proj j).val =
      (G.pointSum hc (n j) (fun i => x ⊚ (X.proj i ⊚ aj))).val := by
  unfold abelMatrix
  rw [Y.lift_proj]
  exact congrArg Subtype.val (G.pointSum_natural hc (n j) x (fun i => X.proj i ⊚ aj))

theorem abelMatrix_proj_algPoints {A : Type u} [CommRing A] [Algebra K A]
    {a : Spec (.of A) ⟶ Spec (.of K)} (ha : a = Spec.algebraMap K A)
    (x : SchemeHomOver a X.base) (q : I → G.AlgPoints hc A)
    (hq : ∀ i, (X.points a x i).val ≫ aj.val =
      (RelativeGroupLaw.AlgPoints.toPoint (q i)).val) (j : B) :
    x.val ≫ (X.abelMatrix Y G hc aj n).val ≫ (Y.proj j).val =
      (RelativeGroupLaw.AlgPoints.toPoint (∑ i, n j i • q i)).val := by
  rw [X.abelMatrix_proj]
  apply G.pointSum_val hc (n j) ha _ q
  intro i
  change x.val ≫ (X.proj i).val ≫ aj.val = _
  rw [← Category.assoc]
  exact hq i

end AlgebraicGeometry.SchemePower
