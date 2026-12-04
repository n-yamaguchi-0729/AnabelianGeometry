module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.JacobianVarieties.Kummer.PositiveGenusPointedFaithfulness
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianActionTransport
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImmersionSurjective
public import Nyll.SchemeTheory.LocalGeometry.SmoothStalks
public import Nyll.SchemeTheory.Morphisms.GeometricallyIntegralAlgClosed
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison
public import Nyll.AlgebraicCurves.Cohomology.FiniteH0H1StructureSheafAlgClosed
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusFFEqAlgEquiv
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeFunctionField
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProperCurves.GenusZeroFundamentalGroup
public import Nyll.AlgebraicCurves.Models.FunctionFields.CurveModelIsoAlgEquiv
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.FullAbelianBoundaryFixed
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.ThreeBoundaryPlaceRigidity

/-!
# Full abelian faithfulness in every genus, in characteristic zero

The completed boundary consumer extends the original open automorphism and
fixes the actual omitted closed points. In positive genus, the existing
point/closed-point equivalence supplies an actual fixed rational point.
Naturality descends the original full abelian action to the proper curve
and changes it to the canonical action at that same point. The pointed
Jacobian theorem then gives identity on the original proper curve.

In genus zero the existing rational-function-field classification transports
the completed three-point rigidity theorem to the given model. Thus the
final statement retains the original function field, open curve, geometric
point, fiber comparison, and full abelian action in both cases.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve SchemeTheory NeronModelInfra
open EtaleFundamentalGroups.Inertia ProCGroups ProCGroups.Abelian
open AnabelianGeometry.GeometricFundamentalGroup
open JacobianVarieties.Picard.Unpointed

namespace AnabelianGeometry.WeightFiltration

private theorem geometricGenus_curveModel_eq_genusFF
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) [GeometricallyIntegral M.toBase] :
    geometricGenus K M.toBase = genusFF K F := by
  let : Algebra K M.C.functionField := M.functionFieldAlgebra
  obtain ⟨𝒱⟩ := exists_twoAffineOpenCover_of_field K M.toBase
  calc
    geometricGenus K M.toBase = Module.finrank K (𝒱.structureSheafSections M.toBase).H1 :=
      (finrank_H1_eq_geometricGenus K M.toBase 𝒱).symm
    _ = genusFF K M.C.functionField :=
      (finite_H0_H1_structureSheaf_of_isAlgClosed 𝒱 M.toBase).2.2.2
    _ = genusFF K F := (genusFF_eq_of_algEquiv M.ffAlgEquiv).symm

private theorem modelIso_eq_refl_of_genus_zero_of_three_closedPoints
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F) (hg : genusFF K F = 0)
    (C : M.C ≅ M.C) (hC : C.hom ≫ M.toBase = M.toBase)
    (v w z : closedPoints M.C) (hvw : v ≠ w) (hzv : z ≠ v) (hzw : z ≠ w)
    (hv : C.hom v.val = v.val) (hw : C.hom w.val = w.val)
    (hz : C.hom z.val = z.val) : C = Iso.refl M.C := by
  have : Algebra.EssFiniteType K F := by
    let : Algebra K M.C.functionField := M.functionFieldAlgebra
    exact (Algebra.EssFiniteType.iff_of_algEquiv M.ffAlgEquiv).mpr
      (essFiniteType_functionField M.toBase)
  obtain ⟨φ⟩ := nonempty_ratFunc_algEquiv_of_genus_zero hg
  obtain ⟨N, e, he⟩ := CurveModel.exists_curveModel_iso_of_algEquiv φ.symm M
  let D : N.C ≅ N.C := e ≪≫ C ≪≫ e.symm
  have heinv : e.inv ≫ N.toBase = M.toBase := by
    rw [← he, e.inv_hom_id_assoc]
  have hD : D.hom ≫ N.toBase = N.toBase := by
    change (e.hom ≫ C.hom ≫ e.inv) ≫ N.toBase = N.toBase
    rw [Category.assoc, Category.assoc, heinv, hC, he]
  let q : closedPoints M.C ≃ closedPoints N.C := CurveModel.closedPointsEquivOfIso e
  have hfixed (p : closedPoints M.C) (hp : C.hom p.val = p.val) :
      D.hom (q p).val = (q p).val := by
    change e.inv (C.hom (e.hom (e.inv p.val))) = e.inv p.val
    have hepoint : e.hom (e.inv p.val) = p.val := by
      change (e.inv ≫ e.hom) p.val = p.val
      rw [e.inv_hom_id]
      rfl
    rw [hepoint, hp]
  have hDrefl : D = Iso.refl N.C := modelIso_eq_refl_of_three_closedPoints N D hD
    (q v) (q w) (q z) (q.injective.ne hvw) (q.injective.ne hzv)
    (q.injective.ne hzw) (hfixed v hv) (hfixed w hw) (hfixed z hz)
  apply Iso.ext
  calc
    C.hom = e.inv ≫ D.hom ≫ e.hom := by
      simp only [D, Iso.trans_hom, Iso.symm_hom, Category.assoc,
        e.inv_hom_id_assoc, e.inv_hom_id, Category.comp_id]
    _ = (Iso.refl M.C).hom := by
      simp only [hDrefl, Iso.refl_hom, Category.id_comp, e.inv_hom_id]

private theorem modelIso_eq_refl_of_genus_pos_of_openFullAbelianAction_eq_id
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F) [GeometricallyIntegral M.toBase]
    {U : Scheme} [Nonempty U] (j : U ⟶ M.C) [IsOpenImmersion j]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U)
    (I : U ≅ U) (C : M.C ≅ M.C)
    (hC : C.hom ≫ M.toBase = M.toBase) (hcomm : I.hom ≫ j = j ≫ C.hom)
    (t : fiber (x ≫ I.hom) ≅ fiber x)
    (hAb : TopologicalAbelianization.map
        ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
          (fundamentalGroupHom I.hom x)) =
      ContinuousMonoidHom.id (TopologicalAbelianization π₁ᵉᵗ(x)))
    (p : closedPoints M.C) (hp : C.hom p.val = p.val)
    (hg : 0 < geometricGenus K M.toBase) : C = Iso.refl M.C := by
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : IsIntegrallyClosed Γ(Spec (.of K), ⊤) := IsIntegrallyClosed.of_equiv
    (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  have : IsNormalIntegral M.C := IsNormalIntegral.of_stalks M.C
    (fun z => (Smooth.isDomain_and_isIntegrallyClosed_stalk M.toBase z).2)
  have : IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  let ε : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase :=
    (pointEquivClosedPoint M.toBase).symm p
  have hεpoint : ε.1 (IsLocalRing.closedPoint K) = p.val :=
    congrArg Subtype.val ((pointEquivClosedPoint M.toBase).apply_symm_apply p)
  have hε : ε.1 ≫ C.hom = ε.1 := by
    apply ext_of_apply_closedPoint_eq M.toBase
    · rw [Category.assoc, hC]
      exact ε.2
    · exact ε.2
    · change C.hom (ε.1 (IsLocalRing.closedPoint K)) = ε.1 (IsLocalRing.closedPoint K)
      rw [hεpoint, hp]
  obtain ⟨s, hs⟩ := exists_fullAbelianAction_eq_id_of_surjective_square
    I.hom j C.hom hcomm x (fundamentalGroupHom_surjective_of_isOpenImmersion j x) t hAb
  have hproper := pointed_fullAbelianAction_eq_id_of_fullAbelianAction_eq_id
    C.hom (x ≫ j) ε.1 hε s hs
  let σ : SchemeHomOver M.toBase M.toBase := ⟨C.hom, hC⟩
  have hσ : schemeHomOverComp ε σ = ε := Subtype.ext hε
  have hσid := endomorphism_eq_id_of_genus_pos_of_pointedFullAbelianAction_eq_id
    M ε hg σ hσ hproper
  apply Iso.ext
  exact congrArg Subtype.val hσid


/-- The unique geometric boundary point provides a fixed point for any
coefficient-linear automorphism of a once-punctured positive-genus curve.
Triviality on the full geometric abelianization forces the automorphism
to be the identity. -/
theorem openCurveIso_eq_refl_of_uniqueBoundary_of_fullAbelianAction_eq_id
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F) [GeometricallyIntegral M.toBase]
    {U : Scheme} (j : U ⟶ M.C) [IsOpenImmersion j]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U)
    (hg : 0 < geometricGenus K M.toBase)
    (hBoundary : Nat.card (M.openBoundaryPlaces j) = 1)
    (I : U ≅ U) (hI : I.hom ≫ j ≫ M.toBase = j ≫ M.toBase)
    (t : fiber (x ≫ I.hom) ≅ fiber x)
    (hAb : TopologicalAbelianization.map
        ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
          (fundamentalGroupHom I.hom x)) =
      ContinuousMonoidHom.id (TopologicalAbelianization π₁ᵉᵗ(x))) :
    I = Iso.refl U := by
  let : Nonempty U := ⟨x (IsLocalRing.closedPoint Ω)⟩
  let : IsIntegral M.C := M.isIntegral
  let : IsProper M.toBase := M.isProper
  let : SmoothOfRelativeDimension 1 M.toBase := M.smooth
  have hsem : I.hom ≫ (j ≫ M.toBase) ≫
      Spec.map (CommRingCat.ofHom (RingEquiv.refl K).toRingHom) = j ≫ M.toBase := by
    simpa only [RingEquiv.toRingHom_refl', CommRingCat.ofHom_id, Spec.map_id,
      Category.comp_id] using hI
  obtain ⟨C, hComm, hC⟩ :=
    Scheme.exists_semilinear_compactificationIso M.toBase M.toBase j j I (RingEquiv.refl K) hsem
  have hLinear : C.hom ≫ M.toBase = M.toBase := by
    simpa only [RingEquiv.toRingHom_refl', CommRingCat.ofHom_id, Spec.map_id,
      Category.comp_id] using hC
  obtain ⟨hSub, ⟨v⟩⟩ := Nat.card_eq_one_iff_unique.mp hBoundary
  let : Subsingleton (M.openBoundaryPlaces j) := hSub
  have hCenter := boundaryPlaceEquivOfModelIso_center M M j j C I hComm.symm v
  rw [Subsingleton.elim (boundaryPlaceEquivOfModelIso M M j j C I hComm.symm v) v] at hCenter
  have hId := modelIso_eq_refl_of_genus_pos_of_openFullAbelianAction_eq_id
    M j x I C hLinear hComm.symm t hAb (M.placeEquiv.symm v.val) hCenter.symm hg
  apply Iso.ext
  apply (cancel_mono j).mp
  change I.hom ≫ j = (𝟙 U) ≫ j
  rw [← hComm, hId, Iso.refl_hom, Category.comp_id, Category.id_comp]

variable
    {K F : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F)
    {U : Scheme} [IsIntegral U] [CompactSpace U]
    (j : U ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    [Algebra F U.functionField]
    (hfield : algebraMap F U.functionField =
      (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra U.functionField Ω] [Algebra F Ω]
    [IsScalarTower F U.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure U.functionField Ω] [IsSepClosure F Ω]
    [∀ p : M.openBoundaryPlaces j, Algebra p.val.toValuationSubring Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower p.val.toValuationSubring F Ω]
    [Algebra K Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower K p.val.toValuationSubring Ω]
    (Q : ∀ p : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω))
    [∀ p, (Q p).IsMaximal]

local notation "xi" => U.genericExtensionMorphism Ω
local notation "G" => Aut (fiber xi)

include hj hfield Q in
/-- In positive genus and characteristic zero, the actual full abelian
identity action determines the original open-curve automorphism. The
fixed rational basepoint is supplied by an actual omitted closed point. -/
theorem openCurveIso_eq_refl_of_genus_pos_of_fullAbelianAction_eq_id
    [GeometricallyIntegral M.toBase] (hg : 0 < geometricGenus K M.toBase)
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    (I : U ≅ U) (hI : I.hom ≫ j ≫ M.toBase = j ≫ M.toBase)
    (t₀ : fiber (xi ≫ I.hom) ≅ fiber xi)
    (hAb : TopologicalAbelianization.map
        ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t₀)).comp
          (fundamentalGroupHom I.hom xi)) =
      ContinuousMonoidHom.id (TopologicalAbelianization G)) :
    I = Iso.refl U := by
  obtain ⟨C, hC, hcomm, hfix⟩ :=
    exists_compactificationIso_fixing_boundary_of_fullAbelianAction_eq_id
      M j hj hfield Q hthree I hI t₀ hAb
  have hnonempty : Nonempty (M.openBoundaryPlaces j) :=
    (Nat.card_pos_iff.mp (show 0 < Nat.card (M.openBoundaryPlaces j) by omega)).1
  let v : M.openBoundaryPlaces j := Classical.choice hnonempty
  have hCrefl := modelIso_eq_refl_of_genus_pos_of_openFullAbelianAction_eq_id
    M j xi I C hC hcomm t₀ hAb (M.placeEquiv.symm v.val) (hfix v) hg
  apply Iso.ext
  apply (cancel_mono j).mp
  change I.hom ≫ j = (𝟙 U) ≫ j
  rw [hcomm, hCrefl, Iso.refl_hom, Category.comp_id, Category.id_comp]

include hj hfield Q in
/-- In positive genus and characteristic zero, the actual full abelian
identity action determines the original open-curve automorphism. The
fixed rational basepoint is supplied by an actual omitted closed point. -/
theorem openCurveIso_eq_refl_of_genus_pos_of_fullAbelianAction_eq_id_of_nonempty_boundary
    [GeometricallyIntegral M.toBase] [IsScalarTower K F Ω]
    [IsAlgClosure U.functionField Ω] (hg : 0 < geometricGenus K M.toBase)
    [Nonempty (M.openBoundaryPlaces j)]
    (I : U ≅ U) (hI : I.hom ≫ j ≫ M.toBase = j ≫ M.toBase)
    (t₀ : fiber (xi ≫ I.hom) ≅ fiber xi)
    (hAb : TopologicalAbelianization.map
        ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t₀)).comp
          (fundamentalGroupHom I.hom xi)) =
      ContinuousMonoidHom.id (TopologicalAbelianization G)) :
    I = Iso.refl U := by
  let : IsIntegral M.C := M.isIntegral
  let : IsProper M.toBase := M.isProper
  let : SmoothOfRelativeDimension 1 M.toBase := M.smooth
  have hsem : I.hom ≫ (j ≫ M.toBase) ≫
      Spec.map (CommRingCat.ofHom (RingEquiv.refl K).toRingHom) = j ≫ M.toBase := by
    simpa only [RingEquiv.toRingHom_refl', CommRingCat.ofHom_id, Spec.map_id,
      Category.comp_id] using hI
  obtain ⟨C, hComm, hC⟩ :=
    Scheme.exists_semilinear_compactificationIso M.toBase M.toBase j j I (RingEquiv.refl K) hsem
  have hLinear : C.hom ≫ M.toBase = M.toBase := by
    simpa only [RingEquiv.toRingHom_refl', CommRingCat.ofHom_id, Spec.map_id,
      Category.comp_id] using hC
  let v : M.openBoundaryPlaces j := Nonempty.some inferInstance
  have hv := boundaryPlaceEquiv_eq_self_of_fullAbelianAction_eq_id_of_linearParameters
    M j hj hfield Q I t₀ hAb C hLinear hComm.symm v
  have hCenter := boundaryPlaceEquivOfModelIso_center M M j j C I hComm.symm v
  rw [hv] at hCenter
  have hCrefl := modelIso_eq_refl_of_genus_pos_of_openFullAbelianAction_eq_id
    M j xi I C hLinear hComm.symm t₀ hAb (M.placeEquiv.symm v.val) hCenter.symm hg
  apply Iso.ext
  apply (cancel_mono j).mp
  change I.hom ≫ j = (𝟙 U) ≫ j
  rw [← hComm, hCrefl, Iso.refl_hom, Category.comp_id, Category.id_comp]

include hj hfield Q in
/-- For an actual open curve over an algebraically closed field of
characteristic zero with at least three omitted places, triviality of the
specified full geometric abelian action forces the original automorphism
to be the identity, without restricting its genus or function field. -/
theorem openCurveIso_eq_refl_of_fullAbelianAction_eq_id_all_genus
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    (I : U ≅ U) (hI : I.hom ≫ j ≫ M.toBase = j ≫ M.toBase)
    (t₀ : fiber (xi ≫ I.hom) ≅ fiber xi)
    (hAb : TopologicalAbelianization.map
        ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t₀)).comp
          (fundamentalGroupHom I.hom xi)) =
      ContinuousMonoidHom.id (TopologicalAbelianization G)) :
    I = Iso.refl U := by
  have : GeometricallyIntegral M.toBase := geometricallyIntegral_of_isAlgClosed M.toBase
  obtain ⟨C, hC, hcomm, hfix⟩ :=
    exists_compactificationIso_fixing_boundary_of_fullAbelianAction_eq_id
      M j hj hfield Q hthree I hI t₀ hAb
  let B := M.openBoundaryPlaces j
  let : Fintype B := (M.openBoundaryPlaces_finite j).fintype
  have hcard : 2 < Fintype.card B := by
    rw [← Nat.card_eq_fintype_card]
    exact hthree
  obtain ⟨v, w, z, hvw, hvz, hwz⟩ := Fintype.two_lt_card_iff.mp hcard
  let point : B → closedPoints M.C := fun s => M.placeEquiv.symm s.val
  have hpoint : Function.Injective point :=
    fun _ _ h => Subtype.ext (M.placeEquiv.symm.injective h)
  have hCrefl : C = Iso.refl M.C := by
    by_cases hg : geometricGenus K M.toBase = 0
    · have hfieldGenus : genusFF K F = 0 :=
        (geometricGenus_curveModel_eq_genusFF M).symm.trans hg
      exact modelIso_eq_refl_of_genus_zero_of_three_closedPoints M hfieldGenus C hC
        (point v) (point w) (point z) (hpoint.ne hvw) (hpoint.ne hvz.symm)
        (hpoint.ne hwz.symm) (hfix v) (hfix w) (hfix z)
    · exact modelIso_eq_refl_of_genus_pos_of_openFullAbelianAction_eq_id
        M j xi I C hC hcomm t₀ hAb (point v) (hfix v) (Nat.pos_of_ne_zero hg)
  apply Iso.ext
  apply (cancel_mono j).mp
  change I.hom ≫ j = (𝟙 U) ≫ j
  rw [hcomm, hCrefl, Iso.refl_hom, Category.comp_id, Category.id_comp]

end AnabelianGeometry.WeightFiltration
