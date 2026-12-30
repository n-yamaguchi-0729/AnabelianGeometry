/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Divisors.StalkModulusComparison
public import Nyll.SchemeTheory.LocalGeometry.StalkPullbackLocalization
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.RingTheory.Ideal.GoingUp

/-! # A geometric cusp valuation ring is the localized original stalk tensor -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace AlgebraicCurve.CurveModel

universe u

/-- The original center of the chosen geometric point is closed, because
the base extension by algebraic constants is integral. -/
theorem constantPullbackProjection_isClosedPoint
    {k κ L : Type u} [Field k] [Field κ] [Field L] [Algebra k κ] [Algebra κ L]
    [Algebra.IsAlgebraic k κ]
    {C : Scheme.{u}} (c : C ⟶ Spec (.of k)) (M : CurveModel κ L)
    (e : M.C ≅ pullback c (Spec.map (CommRingCat.ofHom (algebraMap k κ))))
    (x : closedPoints M.C) :
    IsClosed ({(e.hom ≫ pullback.fst c
      (Spec.map (CommRingCat.ofHom (algebraMap k κ)))) x.val} : Set C) := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap k κ))
  let : IsIntegralHom b := IsIntegralHom.SpecMap_iff.mpr Algebra.IsIntegral.isIntegral
  let π := e.hom ≫ pullback.fst c b
  have hcl : IsClosed ({x.val} : Set M.C) := mem_closedPoints_iff.mp x.property
  simpa only [Set.image_singleton] using π.isClosedMap _ hcl

/-- The valuation ring at the specified closed point of the geometric
model is the prime localization of the tensor of the original stalk with
the constant field. The isomorphism identifies the actual original stalk
map with the tensor inclusion. -/
theorem exists_stalkValuationEquiv_constantPullbackLocalization
    {k κ L : Type u} [Field k] [Field κ] [Field L] [Algebra k κ] [Algebra κ L]
    [Algebra.IsAlgebraic k κ]
    {C : Scheme.{u}} (c : C ⟶ Spec (.of k)) (M : CurveModel κ L)
    (e : M.C ≅ pullback c (Spec.map (CommRingCat.ofHom (algebraMap k κ))))
    (x : closedPoints M.C) :
    let b := Spec.map (CommRingCat.ofHom (algebraMap k κ))
    let d := pullback.fst c b
    let z := e.hom x.val
    let y := d z
    let A := C.presheaf.stalk y
    let : Algebra k A :=
      ((C.presheaf.germ ⊤ y trivial).hom.comp
        (c.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)).toAlgebra
    let π := e.hom ≫ d
    ∃ (P : Ideal (A ⊗[k] κ)) (_ : P.IsMaximal)
      (ψ : (M.placeOfPoint x).toValuationSubring ≃+* Localization.AtPrime P),
      P.under A = IsLocalRing.maximalIdeal A ∧
      ∀ a : A, ψ (M.stalkValuationEquiv x ((π.stalkMap x.val).hom a)) =
        algebraMap (A ⊗[k] κ) (Localization.AtPrime P) (a ⊗ₜ[k] 1) := by
  intro b d z y A kA π
  obtain ⟨P, hP, w, hPover, hcoeff, _⟩ :=
    exists_ringEquiv_stalk_pullback_localization_tensorProduct_stalk_of_germ_snd C c κ z
  change Ideal (A ⊗[k] κ) at P
  have : P.IsPrime := hP
  have hp : P.under A = IsLocalRing.maximalIdeal A := hPover
  have : P.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A) P
      (hp.symm ▸ (inferInstance : (IsLocalRing.maximalIdeal A).IsMaximal))
  let E := (asIso (e.hom.stalkMap x.val)).commRingCatIsoToRingEquiv
  let V := M.stalkValuationEquiv x
  let ψ := V.symm.trans (E.symm.trans w)
  refine ⟨P, ‹P.IsMaximal›, ψ, hp, ?_⟩
  intro a
  have hf : (π.stalkMap x.val).hom a = E ((d.stalkMap z).hom a) :=
    congrArg (fun f : A ⟶ M.C.presheaf.stalk x.val => f.hom a)
      (Scheme.Hom.stalkMap_comp e.hom d x.val)
  calc
    ψ (V ((π.stalkMap x.val).hom a)) = w (E.symm ((π.stalkMap x.val).hom a)) :=
      congrArg (fun t => w (E.symm t)) (V.symm_apply_apply _)
    _ = w ((d.stalkMap z).hom a) :=
      congrArg w ((congrArg E.symm hf).trans (E.symm_apply_apply _))
    _ = algebraMap (A ⊗[k] κ) (Localization.AtPrime P) (a ⊗ₜ[k] 1) := hcoeff a

end AlgebraicCurve.CurveModel
