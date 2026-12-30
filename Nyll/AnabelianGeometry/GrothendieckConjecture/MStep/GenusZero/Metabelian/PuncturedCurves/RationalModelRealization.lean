/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GenusZeroHyperbolicCurve
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusFFRatFuncEqZeroAlgClosed
public import Nyll.AlgebraicCurves.Models.Rational.PuncturedProjectiveLineBoundaryPlaces
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.CurveProPSchreier
public import Nyll.SchemeTheory.ProjectiveSpace.RationalPuncturePointInjective
public import Nyll.SchemeTheory.ProjectiveSpace.PuncturedProjectiveLineGeometry
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.CurveArithmeticMetabelianKernel

/-! # Rational configurations that realize the free geometric ranks -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ProjSpace
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve TopologicalSpace
open AnabelianGeometry.ProjectiveLine

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra projectiveLine_smoothOfRelativeDimension

variable (k : Type) [Field k] [CharZero k]

/-- The first `n` distinct rational integers in the standard affine chart. -/
def rationalIntegerPunctures (n : ℕ) : Finset (Projectivization k (k × k)) :=
  (Finset.range n).map ⟨(fun a : ℕ => affinePoint (a : k)), fun _ _ h =>
    Nat.cast_injective (affinePoint_injective h)⟩

/-- The puncture set contains exactly the indicated number of points. -/
theorem rationalIntegerPunctures_card (n : ℕ) : (rationalIntegerPunctures k n).card = n := by
  rw [rationalIntegerPunctures, Finset.card_map, Finset.card_range]

local notation "κ" => AlgebraicClosure k
local notation "b" => specMap k κ
local notation "c" => π k 1

attribute [local instance] Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj
  projectiveSpace_geometricallyIntegral

omit [CharZero k] in
/-- The geometric genus of the literal projective line over the original base. -/
theorem geometricGenus_projectiveLine : geometricGenus k c = 0 := by
  let Z := pullback c b
  let d := pullback.snd c b
  let : IsIntegral Z := IsIntegral.of_isIso (projectiveLineBaseChangeIso k κ).hom
  let : Algebra κ Z.functionField := (baseToFunctionField d).toAlgebra
  let : Algebra κ (projectiveLineScheme κ).functionField := (baseToFunctionField (π κ 1)).toAlgebra
  let E := projectiveLineBaseChangeIso k κ
  have he : E.inv ≫ π κ 1 = d := by
    calc
      _ = E.inv ≫ E.hom ≫ d := congrArg (E.inv ≫ ·)
        (projectiveLineBaseChangeIso_hom_snd k κ).symm
      _ = d := E.inv_hom_id_assoc _
  obtain ⟨e⟩ := nonempty_algEquiv_functionField_of_iso d (π κ 1) E.symm he
  exact (geometricGenus_eq_genusFF_baseChange k c κ).trans
    ((genusFF_eq_of_algEquiv (e.trans (projectiveLineRatFuncAlgEquiv κ).symm)).trans
      (genusFF_ratFunc_eq_zero_of_isAlgClosed κ))

variable (s : Finset (Projectivization k (k × k)))

/-- The closed points omitted in the literal compactification pullback
are exactly the rational labels. -/
def rationalConfigurationClosedBoundaryEquiv :
    s ≃ {x : closedPoints (pullback c b : Scheme) //
      x.val ∉ pullback.fst c b ⁻¹ᵁ rationalConfigurationOpen s} := by
  let e := projectiveLineBaseChangeIso k κ
  let pr := pullback.fst c b
  have hcomp : e.hom ≫ pr = map k κ 1 := (isPullback_map k κ 1).isoPullback_hom_fst
  have hboundary (x : projectiveLineScheme κ) :
      x ∉ Set.range (rationalConfigurationBaseChangeChart k κ s) ↔
        pr (e.hom x) ∉ rationalConfigurationOpen s := by
    rw [rationalConfigurationBaseChangeChart_range]
    exact not_congr (Iff.of_eq (congrArg (fun f => f x ∈ rationalConfigurationOpen s) hcomp.symm))
  let f (a : s) :
      {x : closedPoints (pullback c b : Scheme) //
        x.val ∉ pullback.fst c b ⁻¹ᵁ rationalConfigurationOpen s} :=
    ⟨⟨e.hom (rationalConfigurationGeometricPoint k κ a.val),
        CurveModel.mem_closedPoints_of_iso e.hom
          (rationalConfigurationGeometricPoint_isClosed k κ a.val)⟩,
      (hboundary _).mp ((not_mem_range_rationalConfigurationBaseChangeChart_iff k κ s _).mpr
        ⟨a.val, a.property, rfl⟩)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a a' haa
    apply Subtype.ext
    exact rationalConfigurationGeometricPoint_injective k κ
      (e.hom.homeomorph.injective (congrArg (fun z => z.val.val) haa))
  · intro y
    obtain ⟨x, hx⟩ := e.hom.homeomorph.surjective y.val.val
    have hmem : pr (e.hom x) ∉ rationalConfigurationOpen s := by
      intro h
      apply y.property
      change pr y.val.val ∈ rationalConfigurationOpen s
      exact (congrArg pr hx) ▸ h
    obtain ⟨a, ha, hxa⟩ := (not_mem_range_rationalConfigurationBaseChangeChart_iff k κ s x).mp
      ((hboundary x).mpr hmem)
    exact ⟨⟨a, ha⟩, Subtype.ext (Subtype.ext ((congrArg e.hom hxa).symm.trans hx))⟩

/-- A split configuration with three or more punctures is a hyperbolic
genus-zero curve over its original field. -/
@[expose]
def rationalConfigurationGenusZeroHyperbolicCurve (hs : 3 ≤ s.card) :
    GenusZeroHyperbolicCurve k where
  compactification := projectiveLineScheme k
  compactificationToBase := π k 1
  openCurve := rationalConfigurationOpen s
  openNonempty := by
    obtain ⟨x⟩ := rationalConfigurationOpen_nonempty k s
    exact ⟨x.val, x.property⟩
  genusZero := geometricGenus_projectiveLine k
  hyperbolic := by
    rw [← Nat.card_congr (rationalConfigurationClosedBoundaryEquiv k s),
      Nat.card_eq_fintype_card, Fintype.card_coe]
    exact hs

open CategoryTheory.PreGaloisCategory AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.FreeProC ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.GeometricFundamentalGroup

local notation "U" => (rationalConfigurationOpen s : Scheme)
local notation "f" => Scheme.Opens.ι (rationalConfigurationOpen s) ≫ c
local notation "Y" => (pullback b f : Scheme)

/-- The geometric group of the punctured projective line is free pro-p in
the rank given by the number of punctures minus one. -/
theorem exists_freeProPSource_rationalConfiguration (hs : 0 < s.card)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Y) (p : ℕ) [Fact p.Prime] :
    ∃ D : EpimorphicallyFreeProCGroupOnConvergingSetData.{1, 1} (FiniteGroupClass.pGroup p),
      Cardinal.mk D.basis = ((s.card - 1 : ℕ) : Cardinal) ∧
      Nonempty (D.carrier ≃ₜ* (Aut (fiber z) ⧸
        proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber z)))) := by
  let M := projectiveLineRatFuncModel κ
  let j : Y ⟶ M.C := rationalConfigurationBaseChangeChart k κ s
  have : IsOpenImmersion j := rationalConfigurationBaseChangeChart_isOpenImmersion k κ s
  have : QuasiCompact j := rationalConfigurationBaseChangeChart_quasiCompact k κ s
  have : QuasiSeparated j := rationalConfigurationBaseChangeChart_quasiSeparated k κ s
  have hne : (M.openBoundaryPlaces j).Nonempty := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hs
    exact ⟨(rationalConfigurationBoundaryPlace k κ s ⟨a, ha⟩).val,
      (rationalConfigurationBoundaryPlace k κ s ⟨a, ha⟩).property⟩
  obtain ⟨D, hD, h⟩ := exists_freeProPSource_curve M j hne z p
  rw [genusFF_ratFunc_eq_zero_of_isAlgClosed κ, mul_zero, zero_add,
    rationalConfigurationBoundaryPlaces_card k κ s] at hD
  exact ⟨D, hD, h⟩

/-- The metabelian quotient of the constructed free source is the actual
arithmetic geometric kernel at the original marked point. -/
theorem exists_freeProPMetabelianKernel_rationalConfiguration (hs : 0 < s.card)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Y) (p : ℕ) [Fact p.Prime] :
    ∃ D : EpimorphicallyFreeProCGroupOnConvergingSetData.{1, 1} (FiniteGroupClass.pGroup p),
      Cardinal.mk D.basis = ((s.card - 1 : ℕ) : Cardinal) ∧
      Nonempty (MaxSolvQuot D.carrier 2 ≃ₜ*
        (arithmeticProPMetabelianProjection p
          (arithmeticFundamentalGroupHom k κ f (z ≫ pullback.snd b f))).toMonoidHom.ker) := by
  obtain ⟨D, hD, ⟨e⟩⟩ := exists_freeProPSource_rationalConfiguration k s hs z p
  exact ⟨D, hD, ⟨(topMaxSolvQuotCongr e 2).trans
    (geometricProPMetabelianKernelEquiv k κ U f z p)⟩⟩

end AnabelianGeometry.WeightFiltration
