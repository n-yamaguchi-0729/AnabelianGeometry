/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTangentCoordinatesSystem

/-! # Joint injectivity for a matrix of integral Abel sums -/

@[expose] public section

universe u

open AlgebraicGeometry AlgebraicGeometry.RelPicard CategoryTheory
open NeronModelInfra GoodReductionJacobian
open AlgebraicCurve AlgebraicCurve.LSpace AlgebraicCurve.Divisor

namespace AlgebraicGeometry.RelPicard

variable {K : Type u} [Field K] {C J : Scheme.{u}} {c : C ⟶ Spec (.of K)}
  {f : J ⟶ Spec (.of K)}

/-- Trivial joint kernel of the tangent maps of all rows. The same
tuple of tangent vectors is tested in each row. -/
def AbelTangentIndependent (G : RelativeGroupLaw K f) (hc : G.IsCommutative)
    (aj : SchemeHomOver c f) {I B : Type*} [Fintype I] (n : B → I → ℤ)
    (x : I → SchemeHomOver (𝟙 (Spec (.of K))) c) : Prop :=
  ∀ v : ∀ i, TangentPoints c (x i).val K,
    (∀ j, (∑ i, n j i • abelTangentPoint G hc aj (v i)) =
      ∑ i, n j i • abelTangentPoint G hc aj (tangentConstant (x i))) →
    ∀ i, v i = tangentConstant (x i)

end AlgebraicGeometry.RelPicard

namespace JacobianVarieties.Picard

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]
  (M : CurveModel K F)
  (ε : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase) (D : RelativePic0Designation K M.toBase)
  (hD : RepresentsRelSubPic M.toBase ε (algEquivZeroCut M.toBase ε) D)
  (hc : (hD.relativeGroupLaw (P := algEquivZeroGroupCut M.toBase ε)).IsCommutative)
  (aj : SchemeHomOver M.toBase D.toBase)

local notation "G" => hD.relativeGroupLaw (P := algEquivZeroGroupCut M.toBase ε)

/-- Simultaneous independence for integral Abel sums can be checked on
canonical sections, including when some coefficients vanish in the field. -/
theorem abelTangentIndependent_iff (haj : AbelDualClass hD aj)
    {W : Divisor K F} (hw : IsCanonicalClass W)
    {I B : Type*} [Fintype I] (n : B → I → ℤ) (P : I → Place K F) :
    AbelTangentIndependent G hc aj n (fun i => M.pointEquivPlace.symm (P i)) ↔
      ∀ u : I → K, (∀ j, ∀ α : LSpace W,
        ∑ i, (n j i : K) * u i * evalAtPoint W (P i) α = 0) → u = 0 := by
  let x := fun i => M.pointEquivPlace.symm (P i)
  obtain ⟨e, hzero, hsum⟩ := exists_abel_tangent_coordinates M ε D hD hc aj haj hw P
  constructor
  · intro h u hu
    let v : ∀ i, TangentPoints M.toBase (x i).val K := fun i => (e i).symm (u i)
    have hv : ∀ i, v i = tangentConstant (x i) := by
      apply h v
      intro j
      apply (hsum (n j) v).mpr
      simpa only [v, Equiv.apply_symm_apply] using hu j
    funext i
    exact ((e i).apply_symm_apply (u i)).symm.trans
      ((congrArg (e i) (hv i)).trans (hzero i))
  · intro h v hv i
    have hu := h (fun k => e k (v k)) fun j => (hsum (n j) v).mp (hv j)
    exact (e i).injective ((congrFun hu i).trans (hzero i).symm)

end JacobianVarieties.Picard
