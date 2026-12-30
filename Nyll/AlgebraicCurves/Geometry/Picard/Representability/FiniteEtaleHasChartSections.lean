/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.ChartSections
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.SchemeTheory.RingTheory.Etale.EtaleSplitting
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.CanonicalDivisorGenusRiemannRoch
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.LocalSections.RROpensInjectiveEllSubSumSingleEqOne
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveCurveModelIsoPullback
public import Nyll.AlgebraicCurves.Geometry.Curves.FiniteMapFibreRiemannRochGenus
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteEtaleClosedImmersionLeFinrank
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveSectionsInjective

public import Nyll.AlgebraicCurves.Models.Construction.LiteralArithmeticCurveModel

/-! # Charts indexed by distinct sections of a split étale fibre -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open AlgebraicCurve hiding genus
open AlgebraicGeometry.SmoothProperCurve

namespace AlgebraicGeometry.RelPicard

/-- Lift a Riemann–Roch selection through the enumeration of the fibre. -/
private theorem selectRow {k L : Type u} [Field k] [IsAlgClosed k] [Field L]
    [Algebra k L] [IsCurveOver k L] {A : Divisor k L} {g r d : ℕ}
    (rr : ∀ D : Divisor k L, (ell D : ℤ) - ell (A - D) = Divisor.degree D + 1 - g)
    (large : 2 * g < r) (bound : r + 1 ≤ d) (v : Fin d ↪ Place k L)
    (D : Divisor k L) (deg : Divisor.degree D = r) :
    ∃ row : {f : Fin (r - g) → Fin d // Function.Injective f},
      ell (D - ∑ j, Finsupp.single (v (row.val j)) 1) = 1 := by
  classical
  obtain ⟨p, inj, mem, dim⟩ :=
    RROpens.exists_injective_ell_sub_sum_single_eq_one_of_le_card rr (r := r) (by omega)
      (Finset.univ.map v) (fun x _ => IsCurveOver.deg_eq_one_of_isAlgClosed x)
      (by simpa only [Finset.card_map, Finset.card_univ, Fintype.card_fin] using bound) D deg
  choose row _valid lift using fun i => Finset.mem_map.mp (mem i)
  have eq : v ∘ row = p := funext lift
  subst p
  exact ⟨⟨row, fun _ _ h => inj (congrArg v h)⟩, dim⟩

theorem exists_finite_etale_hasChartSections_of_finiteMapData
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m ∧
      𝔉.LevelSetsGenericallyEtale) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Module.Finite R R')
      (_ : Algebra.Etale R R') (_ : Module.FaithfullyFlat R R') (_ : IsNoetherianRing R')
      (n g r : ℕ) (_ : 2 * g < r)
      (γ : Fin n → Fin (r - g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of R'))) (baseChange R c R')),
      HasChartSections (baseChange R c R') γ := by
  classical
  obtain ⟨source, _⟩ := h𝔉 0
  obtain ⟨g, genusSpec⟩ :=
    exists_genus_forall_geometricFibre_riemannRoch_imp_eq_of_finiteMapData R c ε source
  let r := 2 * g + 1
  obtain ⟨S, _, _, _, _, _, _, _, B, _, _, _, _, inclusion, closed, baseEq, rank⟩ :=
    exists_finite_etale_isClosedImmersion_le_finrank_of_finiteMapData R c ε h𝔉 (r + 1)
  obtain ⟨T, ring, coeff, fin, et, flat, noeth, ⟨splitIso⟩⟩ :=
    Algebra.Etale.exists_finite_etale_faithfullyFlat_tensorProduct_algEquiv_pi S B
  let coeffR : Algebra R T := Algebra.compHom T (algebraMap R S)
  have tower : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have finiteT : Module.Finite R T := Module.Finite.trans S T
  let d := Module.finrank S B
  obtain ⟨sections, separate⟩ :=
    exists_sections_injective_of_tensorProduct_algEquiv_pi R c S B inclusion baseEq T d splitIso
  let Rows := {f : Fin (r - g) → Fin d // Function.Injective f}
  let indexRows := Fintype.equivFin Rows
  refine ⟨T, ring, coeffR, finiteT, Algebra.Etale.comp R S T,
    Module.FaithfullyFlat.trans R S T, noeth, Fintype.card Rows, g, r, Nat.lt_succ_self _,
    fun i j => sections ((indexRows.symm i).val j), ?_⟩
  intro k _ _ s
  let X := pullback (baseChange R c T) s
  let π := pullback.snd (baseChange R c T) s
  have integral : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  let _ := (baseToFunctionField π).toAlgebra
  obtain ⟨curve, finite⟩ := literalCurveModel_functionField_properties π
  let M := literalCurveModel π
  obtain ⟨A, genusX, rr⟩ := exists_canonicalDivisor_genus_riemannRoch k X.functionField
  have compare := genusSpec k (s ≫ specMap R T) X.functionField M
    (pullbackLeftPullbackSndIso c (specMap R T) s) (pullbackLeftPullbackSndIso_hom_snd _ _ _)
    A genusX rr
  subst genusX
  refine ⟨X.functionField, inferInstance, inferInstance, M, Iso.refl X, Category.id_comp π,
    ⟨A, rr⟩, ?_⟩
  let points (i : Fin d) := sectionFibrePoint (sections i) s
  have distinct : Function.Injective points := by
    intro i j h
    apply separate k s
    have projected := congrArg (fun z : SchemeHomOver (𝟙 _) π =>
      z.val ≫ pullback.fst (baseChange R c T) s) h
    simpa only [points, sectionFibrePoint, pullback.lift_fst] using projected
  let v : Fin d ↪ Place k X.functionField :=
    ⟨M.pointEquivPlace ∘ points, M.pointEquivPlace.injective.comp distinct⟩
  intro D _ deg
  obtain ⟨row, dim⟩ := selectRow rr (r := r) (Nat.lt_succ_self _) rank v D deg
  refine ⟨indexRows row, ?_⟩
  unfold chartRemoval
  simp only [Equiv.symm_apply_apply, Iso.refl_inv]
  exact dim

end AlgebraicGeometry.RelPicard
