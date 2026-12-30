/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.AlgebraicCurves.Models.Gluing.SmoothProperCurveFlatAeval
public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.AlgebraLevelSetFiniteFreeFinrank
public import Nyll.SchemeTheory.RingTheory.Dimension.AlgebraFinrankQuotientSpanSubEq
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.PolynomialAlgebra

/-! # Degree of a pole chart, measured on its reciprocal zero fibre -/

@[expose] public section

open CategoryTheory NeronModelInfra Polynomial
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.SmoothProperCurve

section Tensor

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (L : Type u) [Field L] [Algebra R L]

private theorem zeroRank [Nontrivial R] (a : A) [Module.Free R (A ⧸ Ideal.span {a})] :
    Module.finrank L (L ⊗[R] A ⧸ Ideal.span {(1 : L) ⊗ₜ[R] a}) =
      Module.finrank R (A ⧸ Ideal.span {a}) := by
  have eq := (Algebra.TensorProduct.tensorQuotientEquiv (R := R)
    L A L (Ideal.span {a})).toLinearEquiv.symm.finrank_eq
  rw [Ideal.map_span, Set.image_singleton] at eq
  exact eq.trans Module.finrank_baseChange

private theorem overlapLocalization {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
    {U W : C.Opens} (hU : IsAffineOpen U) (a : Γ(C, U)) (i : W ≤ U)
    (eq : W = C.basicOpen a) :
    let _ := Scheme.TwoAffineOpenCover.algebraOfHom c U
    let _ := Scheme.TwoAffineOpenCover.algebraOfHom c W
    let _ := (Algebra.TensorProduct.map (AlgHom.id L L)
      (Scheme.TwoAffineOpenCover.restrictAlgHom c i)).toRingHom.toAlgebra
    IsLocalization.Away ((1 : L) ⊗ₜ[R] a) (L ⊗[R] Γ(C, W)) := by
  subst W
  intro AU AW ext
  let ρ := Scheme.TwoAffineOpenCover.restrictAlgHom c i
  let _ := ρ.toRingHom.toAlgebra
  have : IsScalarTower R Γ(C, U) Γ(C, C.basicOpen a) := IsScalarTower.of_algHom ρ
  have : IsLocalization.Away a Γ(C, C.basicOpen a) := hU.isLocalization_basicOpen a
  have loc := IsLocalization.tensorProduct_tensorProduct_right R L (Submonoid.powers a)
    Γ(C, C.basicOpen a) (by
      apply RingHom.ext
      intro b
      change (Algebra.TensorProduct.map (AlgHom.id L L) ρ) ((1 : L) ⊗ₜ[R] b) =
        (1 : L) ⊗ₜ[R] ρ b
      rw [Algebra.TensorProduct.map_tmul]
      rfl)
  rw [Submonoid.map_powers] at loc
  exact loc

end Tensor

theorem finrank_levelSet_field_of_twoChartPoleDatum
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U V : C.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (hUε : ∀ x : C, x ∈ U ↔ x ∉ Set.range ε.val.base)
    (f : Γ(C, U)) (g : Γ(C, V))
    (hf : U ⊓ V = C.basicOpen f) (hg : U ⊓ V = C.basicOpen g)
    (hfg : (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom f *
      (C.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom g = 1)
    (m : ℕ)
    (hfree : let _ := Scheme.TwoAffineOpenCover.algebraOfHom c V;
      Module.Free R (Γ(C, V) ⧸ Ideal.span {g}))
    (hrank : let _ := Scheme.TwoAffineOpenCover.algebraOfHom c V;
      Module.finrank R (Γ(C, V) ⧸ Ideal.span {g}) = m)
    (hfin : let _ := Scheme.TwoAffineOpenCover.algebraOfHom c U;
      (Polynomial.aeval f : Polynomial R →ₐ[R] Γ(C, U)).toRingHom.Finite)
    (hfinV : let _ := Scheme.TwoAffineOpenCover.algebraOfHom c V;
      (Polynomial.aeval g : Polynomial R →ₐ[R] Γ(C, V)).toRingHom.Finite)
    (L : Type u) [Field L] [Algebra R L] (x : L) :
    let _ := Scheme.TwoAffineOpenCover.algebraOfHom c U
    Module.finrank L (L ⊗[R] Γ(C, U) ⧸ Ideal.span {(1 : L) ⊗ₜ[R] f - x ⊗ₜ[R] (1 : Γ(C,
      U))}) = m := by
  intro AU
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom c V
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom c (U ⊓ V)
  have outside (x : C) (hx : x ∈ Set.range ε.val.base) : x ∈ V := by
    have mem : x ∈ U ⊔ V := by rw [hUV]; trivial
    exact Or.resolve_left mem (fun h => (hUε x).mp h hx)
  obtain ⟨trU, trV⟩ := transcendental_app_of_twoChart_of_section_mem R c ε U V hUV hUε
    outside f g hf hg hfg
  have inj := injective_tensor_of_transcendental_app c hU f L (trU L)
  have : IsDomain (L ⊗[R] Γ(C, U)) :=
    isDomain_tensorProduct_sections_of_geometricallyIntegral c U hU L inj.nontrivial
  have : IsDomain (L ⊗[R] Γ(C, V)) :=
    isDomain_tensorProduct_sections_of_geometricallyIntegral c V hV L
      (injective_tensor_of_transcendental_app c hV g L (trV L)).nontrivial
  let u := Scheme.TwoAffineOpenCover.restrictAlgHom c (inf_le_left : U ⊓ V ≤ U)
  let v := Scheme.TwoAffineOpenCover.restrictAlgHom c (inf_le_right : U ⊓ V ≤ V)
  have inv : u f * v g = 1 := hfg
  have : Module.Free R (Γ(C, V) ⧸ Ideal.span {g}) := hfree
  refine Eq.trans ?_ ((zeroRank L g).trans hrank)
  refine Algebra.finrank_quotient_span_sub_eq_of_isLocalization_away_of_mul_eq_one
    (Algebra.TensorProduct.map (AlgHom.id L L) u) (Algebra.TensorProduct.map (AlgHom.id L L) v)
    ((1 : L) ⊗ₜ[R] f) ((1 : L) ⊗ₜ[R] g)
    (overlapLocalization L c hU f inf_le_left hf) (overlapLocalization L c hV g inf_le_right hg)
    ?_ (polynomialFinite L f hfin) (polynomialFinite L g hfinV) inj x
  rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, inv, map_one, one_mul]
  rfl

theorem levelSet_free_of_twoChartPoleDatum
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U V : C.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (hUε : ∀ x : C, x ∈ U ↔ x ∉ Set.range ε.val.base)
    (f : Γ(C, U)) (g : Γ(C, V))
    (hf : U ⊓ V = C.basicOpen f) (hg : U ⊓ V = C.basicOpen g)
    (hfg : (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom f *
      (C.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom g = 1)
    (m : ℕ)
    (hfree : let _ := Scheme.TwoAffineOpenCover.algebraOfHom c V
      Module.Free R (Γ(C, V) ⧸ Ideal.span {g}))
    (hrank : let _ := Scheme.TwoAffineOpenCover.algebraOfHom c V
      Module.finrank R (Γ(C, V) ⧸ Ideal.span {g}) = m)
    (hfin : let _ := Scheme.TwoAffineOpenCover.algebraOfHom c U;
      (Polynomial.aeval f : Polynomial R →ₐ[R] Γ(C, U)).toRingHom.Finite)
    (hfinV : let _ := Scheme.TwoAffineOpenCover.algebraOfHom c V;
      (Polynomial.aeval g : Polynomial R →ₐ[R] Γ(C, V)).toRingHom.Finite) :
    ∀ (S : Type u) [CommRing S] [Algebra R S] [IsLocalRing S] (s : S),
      let _ := Scheme.TwoAffineOpenCover.algebraOfHom c U
      Module.Finite S (S ⊗[R] Γ(C, U) ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : Γ(C, U))}) ∧
        Module.Free S (S ⊗[R] Γ(C, U) ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : Γ(C, U))}) ∧
        Module.finrank S (S ⊗[R] Γ(C, U) ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : Γ(C, U))}) =
          m := by
  intro S _ _ _ s A
  refine Algebra.levelSet_finite_free_finrank_of_flat_polynomial R Γ(C, U) f m hfin
    (flat_aeval_of_twoChartPoleDatum R c ε U V hU hV hUV hUε f g hf hg hfg) ?_ S s
  exact finrank_levelSet_field_of_twoChartPoleDatum
    R c ε U V hU hV hUV hUε f g hf hg hfg m hfree hrank hfin hfinV

end AlgebraicGeometry.SmoothProperCurve
