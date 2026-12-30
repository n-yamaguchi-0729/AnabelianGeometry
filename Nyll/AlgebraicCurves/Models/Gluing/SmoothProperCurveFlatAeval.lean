/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Gluing.SmoothProperCurveInjectiveAevalTensor
public import Nyll.SchemeTheory.RingTheory.Flat.ModuleFlatFinitePresentation
import Nyll.SchemeTheory.Morphisms.AffineChartCoefficientTensor
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.Flat.TorsionFree

/-! # Flatness of a pole coordinate by the fibrewise criterion -/

@[expose] public section

open CategoryTheory NeronModelInfra Polynomial
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.SmoothProperCurve

private theorem flatPolynomialFibre {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (b : B) (K : Type u) [Field K] [Algebra R K] [IsDomain (K ⊗[R] B)]
    (inj : Function.Injective (aeval ((1 : K) ⊗ₜ[R] b) : K[X] →ₐ[K] K ⊗[R] B)) :
    (Algebra.TensorProduct.map (AlgHom.id K K) (aeval b : R[X] →ₐ[R] B)).toRingHom.Flat := by
  let t := Algebra.TensorProduct.map (AlgHom.id K K) (aeval b : R[X] →ₐ[R] B)
  let e := polyEquivTensor' R K
  let a := (aeval ((1 : K) ⊗ₜ[R] b) : K[X] →ₐ[K] K ⊗[R] B)
  have onPoly : t.comp e.toAlgHom = a := by
    apply Polynomial.algHom_ext
    change t (polyEquivTensor R K X) = a X
    simp only [a, t, polyEquivTensor_apply, eval₂_X, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, aeval_X]
  have eq : t.toRingHom = a.toRingHom.comp e.symm.toRingEquiv.toRingHom := by
    rw [← onPoly]
    apply RingHom.ext
    intro y
    exact congrArg t (e.apply_symm_apply y).symm
  let _ : Algebra K[X] (K ⊗[R] B) := a.toRingHom.toAlgebra
  have : Module.IsTorsionFree K[X] (K ⊗[R] B) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr inj
  change t.toRingHom.Flat
  rw [eq]
  exact (RingHom.Flat.of_bijective (f := e.symm.toRingEquiv.toRingHom) e.symm.bijective).comp
    (show a.toRingHom.Flat from inferInstanceAs (Module.Flat K[X] (K ⊗[R] B)))

theorem flat_aeval_of_twoChartPoleDatum
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U V : C.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (hUε : ∀ x : C, x ∈ U ↔ x ∉ Set.range ε.val.base)
    (f : Γ(C, U)) (g : Γ(C, V))
    (hf : U ⊓ V = C.basicOpen f) (hg : U ⊓ V = C.basicOpen g)
    (hfg : (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom f *
      (C.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom g = 1) :
    let _ := Scheme.TwoAffineOpenCover.algebraOfHom c U
    (Polynomial.aeval f : Polynomial R →ₐ[R] Γ(C, U)).toRingHom.Flat := by
  intro A
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  obtain ⟨flat, ft⟩ := affineChartSections_flat_finiteType c U hU
  have : Algebra.FinitePresentation R Γ(C, U) := Algebra.FinitePresentation.of_finiteType.mp ft
  let a : R[X] →ₐ[R] Γ(C, U) := aeval f
  let _ : Algebra R[X] Γ(C, U) := a.toRingHom.toAlgebra
  have : IsScalarTower R R[X] Γ(C, U) := IsScalarTower.of_algHom a
  change Module.Flat R[X] Γ(C, U)
  apply Module.Flat.of_finitePresentation_of_forall_flat_residueField_tensorProduct
    (R := R) (A := R[X]) (B := Γ(C, U))
  intro p hp
  have inj := injective_pole_coordinate R c ε U V hU hV hUV hUε f g hf hg hfg p.ResidueField
  have : IsDomain (p.ResidueField ⊗[R] Γ(C, U)) :=
    isDomain_tensorProduct_sections_of_geometricallyIntegral c U hU p.ResidueField inj.nontrivial
  exact flatPolynomialFibre f p.ResidueField inj

end AlgebraicGeometry.SmoothProperCurve
