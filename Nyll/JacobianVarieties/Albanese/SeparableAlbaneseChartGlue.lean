/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Albanese.LinearPencilSums
public import Nyll.JacobianVarieties.Albanese.DivisorPicardSumsField
public import Nyll.JacobianVarieties.Albanese.LineBundleSumBaseChange
public import Nyll.JacobianVarieties.Albanese.SeparableDivisorCharts
public import Nyll.JacobianVarieties.Albanese.SameDivisorDescent
public import Nyll.JacobianVarieties.Albanese.FiniteSums
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.IsUniversal
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.RelEffCartierDivFunctor
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.RelEffCartierDivTwist2
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.TwistModulePullbackIsoPullback
public import Nyll.AlgebraicCurves.Models.Charts.IsAffineOpenMemFinsetField
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-! # Gluing the actual divisor sums on Picard charts

Riemann--Roch supplies a finite open cover of the Picard scheme by families of
effective divisors of a common degree. Their sum morphisms agree on the actual
overlaps, since their twists are restrictions of the same Poincare bundle.
The resulting morphism has a calculation rule on every reduced family.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.RelPicard AlgebraicGeometry.SmoothProperCurve
open NeronModelInfra GoodReductionJacobian

namespace JacobianVarieties.Albanese

private def pullback_twist_iso
    {K : Type u} [Field K] {C P T T' : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of K)) [IsSeparated c]
    [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) c)
    {p : P ⟶ Spec (CommRingCat.of K)} (L : RigidifiedLineBundle c ε p)
    {t : T ⟶ Spec (CommRingCat.of K)} (a : SchemeHomOver t p)
    {r : ℕ} (D : RelEffCartierDiv c r t)
    (e : D.twistModule c ε ≅ (L.pullbackAlong a).L)
    {t' : T' ⟶ Spec (CommRingCat.of K)} (v : SchemeHomOver t' t) :
    (D.pullbackAlong v.val v.property).twistModule c ε ≅
      (L.pullbackAlong (postComp a v)).L :=
  (RelEffCartierDiv.nonempty_twistModule_pullbackAlong_iso_pullback c ε v D).some ≪≫
    (Scheme.Modules.pullback (baseChangeSnd c v)).mapIso e ≪≫
    L.pullbackAlongPullbackAlongIso a v

/-- Glue a sum map for any given degree and finite divisor cover. -/
theorem glueDivisorCharts
    {L : Type u} [Field L] {C B : Scheme.{u}}
    (cL : C ⟶ Spec (CommRingCat.of L)) [IsProper cL]
    [SmoothOfRelativeDimension 1 cL] [GeometricallyIntegral cL]
    (εL : SchemeHomOver (𝟙 (Spec (CommRingCat.of L))) cL)
    {P : RelativePic0Designation L cL} [LocallyOfFiniteType P.toBase] [IsReduced P.P]
    (h : RepresentsRelSubPic cL εL (algEquivZeroCut cL εL) P)
    {b : B ⟶ Spec (CommRingCat.of L)} [Smooth b] [IsProper b]
    [GeometricallyIntegral b] (G : RelativeGroupLaw L b) (q : SchemeHomOver cL b)
    {r n : ℕ} (V : Fin n → P.P.Opens) (hV : TopologicalSpace.IsOpenCover V)
    (hE : ∀ i, ∃ E : RelEffCartierDiv cL r ((V i).ι ≫ P.toBase),
      Nonempty (E.twistModule cL εL ≅ (h.poincare.pullbackAlong
        (⟨(V i).ι, rfl⟩ : SchemeHomOver ((V i).ι ≫ P.toBase) P.toBase)).L)) :
        ∃ (Y : Scheme.{u}) (y : Y ⟶ Spec (CommRingCat.of L))
          (U : RelEffCartierDiv cL r y) (hU : U.IsUniversal)
          (σ : finFibrePow cL r ⟶ Y) (hσ : σ ≫ y = finFibrePow.toBase cL r)
          (sum : SchemeHomOver y b) (ψ : SchemeHomOver P.toBase b),
          U.I.comap (mapOnProdOver cL σ hσ) = fibrePowOver.tautIdeal cL r ∧
          σ ≫ sum.val = (G.finiteSumMap cL q r).val ∧
          (∀ (F : Type u) [Field F] (s : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of L))
            (D : RelEffCartierDiv cL r s) (a : SchemeHomOver s P.toBase),
            Nonempty (D.twistModule cL εL ≅ (h.poincare.pullbackAlong a).L) →
              a.val ≫ ψ.val = hU.lift D ≫ sum.val) ∧
          ∀ (T : Scheme.{u}) (t : T ⟶ Spec (CommRingCat.of L))
            [LocallyOfFiniteType t] [IsReduced T] (D : RelEffCartierDiv cL r t)
            (a : SchemeHomOver t P.toBase),
            Nonempty (D.twistModule cL εL ≅ (h.poincare.pullbackAlong a).L) →
              a.val ≫ ψ.val = hU.lift D ≫ sum.val := by
  classical
  have : GeometricallyConnected cL := GeometricallyIrreducible.geometricallyConnected cL
  choose E eE using hE
  obtain ⟨Y, y, U, hU⟩ := universalDivisorOverField cL r
  obtain ⟨σ, hσ, sum, hI, _, _, _, hsum, _⟩ :=
    exists_finiteSumMap_desc cL εL.val εL.property G q hU
  let 𝒰 : P.P.OpenCover := P.P.openCoverOfIsOpenCover V hV
  let f : ∀ i : Fin n, (V i : Scheme.{u}) ⟶ B := fun i => hU.lift (E i) ≫ sum.val
  have compare {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of L))
      [LocallyOfFiniteType t] [IsReduced T] (D : RelEffCartierDiv cL r t)
      (a : SchemeHomOver t P.toBase)
      (e : D.twistModule cL εL ≅ (h.poincare.pullbackAlong a).L) (i : Fin n) :
      pullback.fst a.val (V i).ι ≫ hU.lift D ≫ sum.val =
        pullback.snd a.val (V i).ι ≫ f i := by
    let W := pullback a.val (V i).ι
    let u : W ⟶ Spec (.of L) := pullback.fst a.val (V i).ι ≫ t
    let left : SchemeHomOver u t := ⟨pullback.fst _ _, rfl⟩
    let chart : SchemeHomOver ((V i).ι ≫ P.toBase) P.toBase := ⟨(V i).ι, rfl⟩
    let right : SchemeHomOver u ((V i).ι ≫ P.toBase) :=
      ⟨pullback.snd _ _, by rw [← Category.assoc, ← pullback.condition, Category.assoc, a.property]⟩
    have same : postComp a left = postComp chart right := Subtype.ext pullback.condition
    have : IsReduced W := isReduced_of_isOpenImmersion (pullback.fst a.val (V i).ι)
    have : LocallyOfFiniteType u := inferInstance
    let first := pullback_twist_iso cL εL h.poincare a D e left
    let second := pullback_twist_iso cL εL h.poincare chart (E i) (eE i).some right
    have result := lift_comp_eq_of_twistModule_iso_of_field cL εL hU G sum u
      (D.pullbackAlong left.val left.property) ((E i).pullbackAlong right.val right.property)
      (first ≪≫ eqToIso (congrArg (fun z : SchemeHomOver u P.toBase =>
        (h.poincare.pullbackAlong z).L) same) ≪≫ second.symm)
    rw [universalLiftPullback, universalLiftPullback, Category.assoc, Category.assoc] at result
    exact result
  have hf (i j : Fin n) : pullback.fst (V i).ι (V j).ι ≫ f i =
      pullback.snd (V i).ι (V j).ι ≫ f j := by
    have : IsReduced (V i : Scheme.{u}) := isReduced_of_isOpenImmersion (V i).ι
    exact compare ((V i).ι ≫ P.toBase) (E i) ⟨(V i).ι, rfl⟩ (eE i).some j
  let ψ₀ : P.P ⟶ B := 𝒰.glueMorphisms f hf
  have hψ : ∀ i : Fin n, (V i).ι ≫ ψ₀ = f i :=
    fun i => 𝒰.ι_glueMorphisms f hf i
  have hψb : ψ₀ ≫ b = P.toBase := by
    apply 𝒰.hom_ext
    change ∀ i : Fin n, (V i).ι ≫ (ψ₀ ≫ b) = (V i).ι ≫ P.toBase
    intro i
    rw [← Category.assoc, hψ]
    change (hU.lift (E i) ≫ sum.val) ≫ b = (V i).ι ≫ P.toBase
    rw [Category.assoc, sum.property, hU.lift_comp]
  let ψ : SchemeHomOver P.toBase b := ⟨ψ₀, hψb⟩
  have hpoint : ∀ (F : Type u) [Field F]
      (s : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of L))
      (D : RelEffCartierDiv cL r s) (a : SchemeHomOver s P.toBase),
      Nonempty (D.twistModule cL εL ≅ (h.poincare.pullbackAlong a).L) →
        a.val ≫ ψ.val = hU.lift D ≫ sum.val := by
    intro F _ s D a ⟨e⟩
    have hp : a.val (IsLocalRing.closedPoint F) ∈ ⨆ i, V i := by
      rw [hV.iSup_eq_top]
      trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
    have haV : Set.range ⇑a.val ⊆ Set.range ⇑(V i).ι := by
      rintro _ ⟨z, rfl⟩
      have hz : z = IsLocalRing.closedPoint F := Subsingleton.elim _ _
      exact ⟨⟨a.val z, hz ▸ hi⟩, rfl⟩
    let x := IsOpenImmersion.lift (V i).ι a.val haV
    have hx : x ≫ (V i).ι = a.val := IsOpenImmersion.lift_fac _ _ haV
    let v : SchemeHomOver s ((V i).ι ≫ P.toBase) :=
      ⟨x, by rw [← Category.assoc, hx, a.property]⟩
    let ei := pullback_twist_iso cL εL h.poincare ⟨(V i).ι, rfl⟩ (E i) (eE i).some v
    have ep : (h.poincare.pullbackAlong
        (postComp (⟨(V i).ι, rfl⟩ : SchemeHomOver ((V i).ι ≫ P.toBase) P.toBase) v)).L =
        (h.poincare.pullbackAlong a).L := by
      apply congrArg (fun z : SchemeHomOver s P.toBase => (h.poincare.pullbackAlong z).L)
      exact Subtype.ext hx
    let ee : ((E i).pullbackAlong v.val v.property).twistModule cL εL ≅ D.twistModule cL εL :=
      ei ≪≫ eqToIso ep ≪≫ e.symm
    obtain ⟨el⟩ := nonempty_lineBundle_iso_of_twistModule_iso_of_fieldMap cL εL F s
      ((E i).pullbackAlong v.val v.property) D ee
    have heq := lift_comp_eq_of_lineBundle_iso_of_fieldMap cL hU G sum F s
      ((E i).pullbackAlong v.val v.property) D el
    rw [universalLiftPullback, Category.assoc] at heq
    calc
      a.val ≫ ψ.val = x ≫ ((V i).ι ≫ ψ₀) := by rw [← Category.assoc, hx]
      _ = x ≫ f i := by rw [hψ]
      _ = hU.lift D ≫ sum.val := heq
  refine ⟨Y, y, U, hU, σ, hσ, sum, ψ, hI, hsum, hpoint, ?_⟩
  intro T t _ _ D a ⟨e⟩
  let 𝒱 : T.OpenCover := 𝒰.pullback₁ a.val
  apply 𝒱.hom_ext
  change ∀ i : Fin n, pullback.fst a.val (V i).ι ≫ (a.val ≫ ψ.val) =
    pullback.fst a.val (V i).ι ≫ (hU.lift D ≫ sum.val)
  intro i
  rw [← Category.assoc, pullback.condition, Category.assoc]
  change pullback.snd a.val (V i).ι ≫ ((V i).ι ≫ ψ₀) = _
  rw [hψ]
  exact (compare t D a e i).symm

/-- After a finite separable extension constructed from the pointed curve, the
actual divisor sums glue on the Picard scheme. The calculation rule holds on
every reduced finite-type test scheme over that extension. -/
theorem exists_finite_separable_divisorSum_glue
    (K : Type u) [Field K] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of K)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) c) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Module.Finite K L)
      (_ : Algebra.IsSeparable K L),
      let cL := SmoothProperCurve.baseChange K c L
      let εL := sectionBaseChange L ε
      ∀ (P : RelativePic0Designation L cL)
        [LocallyOfFiniteType P.toBase] [IsReduced P.P]
        (h : RepresentsRelSubPic cL εL (algEquivZeroCut cL εL) P)
        (B : Scheme.{u}) (b : B ⟶ Spec (CommRingCat.of L)) [Smooth b] [IsProper b]
        [GeometricallyIntegral b] (G : RelativeGroupLaw L b) (q : SchemeHomOver cL b),
        ∃ (r : ℕ) (_ : 0 < r) (Y : Scheme.{u}) (y : Y ⟶ Spec (CommRingCat.of L))
          (U : RelEffCartierDiv cL r y) (hU : U.IsUniversal)
          (σ : finFibrePow cL r ⟶ Y) (hσ : σ ≫ y = finFibrePow.toBase cL r)
          (sum : SchemeHomOver y b) (ψ : SchemeHomOver P.toBase b),
          U.I.comap (mapOnProdOver cL σ hσ) = fibrePowOver.tautIdeal cL r ∧
          σ ≫ sum.val = (G.finiteSumMap cL q r).val ∧
          (∀ (F : Type u) [Field F] (s : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of L))
            (D : RelEffCartierDiv cL r s) (a : SchemeHomOver s P.toBase),
            Nonempty (D.twistModule cL εL ≅ (h.poincare.pullbackAlong a).L) →
              a.val ≫ ψ.val = hU.lift D ≫ sum.val) ∧
          ∀ (T : Scheme.{u}) (t : T ⟶ Spec (CommRingCat.of L))
            [LocallyOfFiniteType t] [IsReduced T] (D : RelEffCartierDiv cL r t)
            (a : SchemeHomOver t P.toBase),
            Nonempty (D.twistModule cL εL ≅ (h.poincare.pullbackAlong a).L) →
              a.val ≫ ψ.val = hU.lift D ≫ sum.val := by
  classical
  obtain ⟨L, hL, hKL, hfin, hsep, hcharts⟩ := exists_finite_separable_divisor_charts K c ε
  refine ⟨L, hL, hKL, hfin, hsep, ?_⟩
  intro cL εL P _ _ h B b _ _ _ G q
  obtain ⟨r, hr, n, V, cover, charts⟩ := hcharts P h
  exact ⟨r, hr, glueDivisorCharts cL εL h G q V cover charts⟩

end JacobianVarieties.Albanese
