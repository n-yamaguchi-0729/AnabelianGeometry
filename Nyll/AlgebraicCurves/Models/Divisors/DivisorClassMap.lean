/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Models.Points.Places
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Places.Restriction.PlaceEquivOrdEqEllMapDomainEq
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleDivisorRangeEqLSpaceOn
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.UnitRangeEqLSpaceOnZero
public import Nyll.AlgebraicCurves.Cohomology.FinrankH0H1SectionsOfRangeEqLSpaceOn
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.EllAddEqOrd
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.PrincipalSubSub
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.PrincipalSubSingle
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule

import Nyll.AlgebraicCurves.Divisors.ClassGroup.PicardDegree
import Nyll.SchemeTheory.Modules.LocallyFreeOfRank

/-! # The Picard class and Euler characteristic of a line bundle on a curve -/

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicCurves.Places.Proofs.Exists_placeEquiv_ord_eq_and_ell_mapDomain_eq.AlgebraicCurve

universe u v

namespace AlgebraicCurve.CurveModel

private theorem ell_of_class {K F : Type*} [Field K] [Field F] [Algebra K F]
    {A B : Divisor K F} (e : (QuotientAddGroup.mk A : Pic K F) = QuotientAddGroup.mk B) :
    ell A = ell B := by
  obtain ⟨f, h, orders⟩ := (Divisor.mem_principal.mp (QuotientAddGroup.eq_iff_sub_mem.mp e))
  have cancel : B + (A - B) = A := by abel
  exact (congrArg ell cancel.symm).trans (ell_add_of_forall_eq_ord B h orders)

theorem exists_divisorClassMap
    {k : Type u} [Field k] [IsAlgClosed k] {F : Type v} [Field F] [Algebra k F] [IsCurveOver k F]
      (M : CurveModel k F) :
    ∃ cl : M.C.Modules → Pic k F,
      (∀ L L' : M.C.Modules, Scheme.Modules.IsInvertible L → Nonempty (L ≅ L') → cl L = cl L') ∧
      (∀ L L' : M.C.Modules, Scheme.Modules.IsInvertible L → Scheme.Modules.IsInvertible L' →
        cl (L ⊗ L') = cl L + cl L') ∧
      cl (𝟙_ M.C.Modules) = 0 ∧
      (∀ (P : {p : Spec (CommRingCat.of k) ⟶ M.C // p ≫ M.toBase = 𝟙 _}) (n : ℕ),
        cl (((P.val.ker) ^ n).invModule) =
            QuotientAddGroup.mk (n • Finsupp.single (M.pointEquivPlace P) (1 : ℤ)) ∧
          cl (((P.val.ker) ^ n).module) =
            QuotientAddGroup.mk (-(n • Finsupp.single (M.pointEquivPlace P) (1 : ℤ)))) ∧
      (∀ (𝒱 : M.C.TwoAffineOpenCover) (L : M.C.Modules), Scheme.Modules.IsInvertible L →
        ∀ D : Divisor k F, QuotientAddGroup.mk D = cl L →
          Module.Finite k (𝒱.sectionsOf M.toBase L).H0 ∧ Module.Finite k (𝒱.sectionsOf M.toBase
            L).H1 ∧
          Module.finrank k (𝒱.sectionsOf M.toBase L).H0 = ell D ∧
          ((Module.finrank k (𝒱.sectionsOf M.toBase L).H0 : ℤ) - Module.finrank k (𝒱.sectionsOf
            M.toBase L).H1) -
            ((Module.finrank k (𝒱.sectionsOf M.toBase (𝟙_ M.C.Modules)).H0 : ℤ) -
              Module.finrank k (𝒱.sectionsOf M.toBase (𝟙_ M.C.Modules)).H1) =
                Divisor.degree D) := by
  classical
  let _ := M.functionFieldAlgebra
  let σ := M.ffAlgEquiv.symm
  let transfer : Divisor k M.C.functionField →+ Pic k F :=
    (QuotientAddGroup.mk' Divisor.principal).comp
      (Finsupp.mapDomain.addMonoidHom (PlaceTransportGlue.placeEquiv σ))
  have kill {A : Divisor k M.C.functionField} (h : Divisor.IsPrincipal A) : transfer A = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ((PlaceTransportGlue.isPrincipal_mapDomain_iff σ A).mpr h)
  have degree (A : Divisor k M.C.functionField) :
      H1Gm.degree k F (transfer A) = Divisor.degree A :=
    PlaceTransportGlue.degree_mapDomain σ A
  choose D φ res scalar inj image _frames using
    fun L h => Scheme.Modules.IsInvertible.exists_divisor_range_eq_lSpaceOn M.toBase L h
  let cl (L : M.C.Modules) : Pic k F :=
    if h : Scheme.Modules.IsInvertible L then transfer (D L h) else 0
  have read (L : M.C.Modules) (h : Scheme.Modules.IsInvertible L) :
      cl L = transfer (D L h) := dite_eq_left h
  -- Compare all three coordinate systems after identifying the tensor product.
  have pair {L R T : M.C.Modules} (l : Scheme.Modules.IsInvertible L)
      (r : Scheme.Modules.IsInvertible R) (t : Scheme.Modules.IsInvertible T)
      (e : L ⊗ R ≅ T) : cl T = cl L + cl R := by
    let ψ := fun U => (φ T t U).comp (e.hom.app U).hom
    have rel : Divisor.IsPrincipal (D T t - D L l - D R r) := by
      refine Scheme.Modules.isPrincipal_sub_sub_of_presentations_tensor M.toBase L R l r
        (D L l) (D R r) (D T t) (φ L l) (res L l) (scalar L l) (inj L l) (image L l)
        (φ R r) (res R r) (scalar R r) (inj R r) (image R r) ψ ?_ ?_ ?_ ?_
      · intro U V i hv m
        have nat : e.hom.app V ((L ⊗ R).presheaf.map (homOfLE i).op m) =
            T.presheaf.map (homOfLE i).op (e.hom.app U m) :=
          ConcreteCategory.congr_hom (e.hom.mapPresheaf.naturality (homOfLE i).op) m
        exact (congrArg (φ T t V) nat).trans (res T t U V i hv _)
      · intro U h a m
        exact (congrArg (φ T t U) (Scheme.Modules.Hom.app_smul e.hom (U := U) a m)).trans
          (scalar T t U a _)
      · intro U h
        exact (inj T t U h).comp (ConcreteCategory.bijective_of_isIso (e.hom.app U)).1
      · intro _ U hu ne
        have onto := (ConcreteCategory.bijective_of_isIso (e.hom.app U)).2
        exact (onto.range_comp (φ T t U)).trans (image T t U hu ne)
    have v := kill rel
    rw [← sub_add_eq_sub_sub, map_sub, map_add, sub_eq_zero] at v
    exact (read T t).trans (v.trans (congrArg₂ (· + ·) (read L l).symm (read R r).symm))
  have u := Scheme.Modules.IsInvertible.unit M.C
  have trivialClass : cl (𝟙_ M.C.Modules) = 0 :=
    (add_left_cancel ((add_zero _).trans (pair u u u (ρ_ _)))).symm
  refine ⟨cl, ?_, fun L R l r => pair l r (l.tensor r) (Iso.refl _), trivialClass, ?_, ?_⟩
  · rintro L T l ⟨e⟩
    have t := (Scheme.Modules.isLocallyFreeOfRank_one_iff_isInvertible T).mp
      (Scheme.Modules.IsLocallyFreeOfRank.of_iso e
        ((Scheme.Modules.isLocallyFreeOfRank_one_iff_isInvertible L).mpr l))
    exact ((pair l u t ((ρ_ L) ≪≫ e)).trans
      ((congrArg (cl L + ·) trivialClass).trans (add_zero _))).symm
  · intro P n
    have power := (Scheme.Hom.isInvertible_ker_of_comp_eq_id
      (p := M.toBase) P.val P.property).pow n
    have i := power.isInvertible_invModule
    have j := power.isInvertible_module
    let π := PlaceTransportGlue.placeEquiv M.ffAlgEquiv
    let w := π (M.pointEquivPlace P)
    have center : (algebraMap (M.C.presheaf.stalk (P.val (IsLocalRing.closedPoint k)))
        M.C.functionField).range = w.toValuationSubring.toSubring := by
      rw [← pointEquivClosedPoint_apply_coe]
      exact M.transportedPlace_stalkRange π (PlaceTransportGlue.coe_placeMap M.ffAlgEquiv)
        (pointEquivClosedPoint M.toBase P)
    obtain ⟨plus, minus⟩ := Scheme.Modules.isPrincipal_sub_single_of_presentation_ker_pow
      M.toBase P.val P.property n w center (D _ i) (D _ j)
      (φ _ i) (res _ i) (scalar _ i) (inj _ i) (image _ i)
      (φ _ j) (res _ j) (scalar _ j) (inj _ j) (image _ j)
    have coeff : transfer (n • Finsupp.single w 1) =
        QuotientAddGroup.mk (n • Finsupp.single (M.pointEquivPlace P) (1 : ℤ)) := by
      rw [map_nsmul, QuotientAddGroup.mk_nsmul]
      apply congrArg (n • ·)
      change (QuotientAddGroup.mk (Finsupp.mapDomain π.symm (Finsupp.single
        (π (M.pointEquivPlace P)) (1 : ℤ))) : Pic k F) = _
      rw [Finsupp.mapDomain_single, π.symm_apply_apply]
    have pos := kill plus
    have neg := kill minus
    rw [map_sub, coeff, sub_eq_zero] at pos
    rw [map_add, coeff] at neg
    exact ⟨(read _ i).trans pos, (read _ j).trans ((eq_neg_of_add_eq_zero_left neg).trans
      (map_neg (QuotientAddGroup.mk' Divisor.principal) _).symm)⟩
  · intro V L l A eq
    have dimensions (N : M.C.Modules) (h : Scheme.Modules.IsInvertible N) :=
      finrank_H0_H1_sectionsOf_of_range_eq_lSpaceOn V M.toBase N (D N h)
        (φ N h) (res N h) (scalar N h) (inj N h) (image N h)
    obtain ⟨a, b, rank, _, chi⟩ := dimensions L l
    obtain ⟨_, _, _, _, base⟩ := dimensions _ u
    have chosen := eq.trans (read L l)
    have zero : Divisor.degree (D _ u) = 0 := by
      erw [← degree, ← read, trivialClass, map_zero]
    have deg : Divisor.degree A = Divisor.degree (D L l) :=
      (congrArg (H1Gm.degree k F) chosen).trans (degree _)
    have dim : ell A = ell (D L l) :=
      (ell_of_class (B := Finsupp.mapDomain (PlaceTransportGlue.placeEquiv σ) (D L l))
        chosen).trans (PlaceTransportGlue.ell_mapDomain σ _)
    refine ⟨a, b, rank.trans dim.symm, ?_⟩
    erw [chi, base, zero, deg]
    abel

end AlgebraicCurve.CurveModel
