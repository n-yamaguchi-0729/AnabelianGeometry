module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.GeometricPlaceRestriction
public import Nyll.AnabelianGeometry.FunctionField.CurveModelsFromMultiplicativeMap
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameCuspMarkingBasic
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ProductFormula
public import Nyll.AlgebraicCurves.Places.Orders.OrdEqFinset
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Restriction.OrderRigidity
public import Nyll.AnabelianGeometry.WeightFiltration.ModelIsoPlaceComparison
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AlgebraicCurves.Models.SemilinearFunctionFieldIso
public import Nyll.AlgebraicCurves.Models.Ramification.OpenBoundary
public import Nyll.AlgebraicCurves.Models.Ramification.OpenBoundaryNonempty
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.InteriorFrobeniusSeparation
public import Nyll.EtaleFundamentalGroups.Cohomology.ClosedPointConstantFilling
public import Nyll.GaloisCohomology.Topology.FiniteFieldGaloisCentralizer

/-! # Descent and uniqueness of open curve isomorphisms

The geometric field map gives an isomorphism of the original open curves.
Agreement on the interior closed points determines the descended isomorphism
and its extension to the compactifications.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u

section OriginalNativeCuspRayUnits

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension

open AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration

open AlgebraicCurve FunctionField.RayClass LocalClassFieldTheory

open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

open TopologicalSpace

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {C₁ X₁ C₂ X₂ : Scheme}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral X₁] [IsNormalIntegral X₁]
  [IsLocallyNoetherian X₁] [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [IsIntegral C₂] [IsNormalIntegral C₂] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsLocallyNoetherian X₂] [CompactSpace X₂] [QuasiSeparatedSpace X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  [GeometricallyIntegral c₁] [GeometricallyConnected c₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
  [GeometricallyIntegral c₂] [GeometricallyConnected c₂]
  (j₁ : X₁ ⟶ C₁) [IsOpenImmersion j₁] [GeometricallyConnected (j₁ ≫ c₁)]
  (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]

local notation "B₁" => GeometricBoundaryPoint k κ c₁ j₁

local notation "B₂" => GeometricBoundaryPoint k κ c₂ j₂

local notation "S₁" => OriginalGeometricBoundaryPlace k κ c₁ j₁

local notation "S₂" => OriginalGeometricBoundaryPlace k κ c₂ j₂

local notation "Y₁" => (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁) : Scheme)

local notation "Y₂" => (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂) : Scheme)

local notation "Ω₁" => SeparableClosure X₁.functionField

local notation "Ω₂" => SeparableClosure X₂.functionField

local notation "x₁" => X₁.genericExtensionMorphism Ω₁

local notation "x₂" => X₂.genericExtensionMorphism Ω₂

local notation "π₁" => tameArithmeticProjection k κ c₁ j₁ x₁

local notation "π₂" => tameArithmeticProjection k κ c₂ j₂ x₂

open scoped BigOperators

omit [IsAlgClosed κ] [IsLocallyNoetherian X₁] [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [IsLocallyNoetherian X₂] [CompactSpace X₂] [QuasiSeparatedSpace X₂] in
/-- A descended original geometric field map realizes the actual finite
constant cover as a semilinear open-curve isomorphism. The induced map of
all stage places commutes with the literal geometric restriction, so every
native rational-point formula remains attached to this same isomorphism. -/
theorem exists_constantCover_openSchemeIso_of_geometric_fieldEquiv
    (E : IntermediateField k κ) [FiniteDimensional k E]
    [IsAlgClosure E κ] [IsSepClosure E κ]
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    (ψ : (Y₁).functionField ≃+* (Y₂).functionField)
    (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
    (hcomap : ∀ W, (v W).toValuationSubring = W.toValuationSubring.comap ψ.symm.toRingHom)
    (hboundary : ∀ W,
      W ∈ (originalGeometricOpenPairModel k κ c₁ j₁).openBoundaryPlaces
        (coefficientModelMap (Spec.algebraMap k κ) c₁ j₁) ↔
      v W ∈ (originalGeometricOpenPairModel k κ c₂ j₂).openBoundaryPlaces
        (coefficientModelMap (Spec.algebraMap k κ) c₂ j₂)) :
    let WE₁ := CategoryTheory.Functor.obj (pullback (j₁ ≫ c₁))
      (originalConstantFieldCover k E)
    let WE₂ := CategoryTheory.Functor.obj (pullback (j₂ ≫ c₂))
      (originalConstantFieldCover k E)
    let cE₁ := constantBaseChangeCompactificationStructure k E c₁
    let cE₂ := constantBaseChangeCompactificationStructure k E c₂
    let jE₁ := constantBaseChangeOpen k E c₁ j₁
    let jE₂ := constantBaseChangeOpen k E c₂ j₂
    let _ : Algebra E WE₁.left.functionField := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E WE₂.left.functionField := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    let M₁ := literalOpenPairModel cE₁ jE₁
    let M₂ := literalOpenPairModel cE₂ jE₂
    ∀ (σE : E ≃+* E) (e : WE₁.left.functionField ≃+* WE₂.left.functionField),
      (∀ z, constantCoverGeometricFunctionFieldMap k κ E c₂ j₂ (e z) =
        ψ (constantCoverGeometricFunctionFieldMap k κ E c₁ j₁ z)) →
      (∀ a, e (algebraMap E WE₁.left.functionField a) =
        algebraMap E WE₂.left.functionField (σE a)) →
      ∃ vE : Place E WE₁.left.functionField ≃ Place E WE₂.left.functionField,
        (∀ P, (vE P).toValuationSubring = P.toValuationSubring.comap e.symm.toRingHom) ∧
        (∀ P z, (vE P).ord (e z) = P.ord z) ∧
        (∀ P, (vE P).deg = P.deg) ∧
        (∀ W, vE (constantCoverGeometricPlaceRestrict k κ E c₁ j₁ W) =
          constantCoverGeometricPlaceRestrict k κ E c₂ j₂ (v W)) ∧
        ∃ t : M₁.C ≅ M₂.C,
          (t.hom ≫ M₂.toBase ≫ Spec.map (CommRingCat.ofHom σE.toRingHom) = M₁.toBase) ∧
          (∀ (hdense : DenseRange t.hom) z,
            t.hom.denseFieldMap hdense (M₂.ffEquiv z) = M₁.ffEquiv (e.symm z)) ∧
          (∀ x : closedPoints M₁.C,
            t.hom x.val = (M₂.placeEquiv.symm (vE (M₁.placeOfPoint x))).val) ∧
          ∃ f : WE₁.left ≅ WE₂.left,
            f.hom ≫ jE₂ = jE₁ ≫ t.hom ∧
            f.hom ≫ (jE₂ ≫ cE₂) ≫ Spec.map (CommRingCat.ofHom σE.toRingHom) =
              jE₁ ≫ cE₁ := by
  intro WE₁ WE₂ cE₁ cE₂ jE₁ jE₂ coefficient₁ coefficient₂ M₁ M₂ σE e he hcoeffE
  have : Finite E := Module.finite_of_finite k
  obtain ⟨vE, hcomapE, hordE, hdegE⟩ :=
    Place.exists_equiv_comap_eq_and_ord_eq_and_deg_eq_of_ringEquiv σE e hcoeffE
  let β₁ := constantCoverGeometricFunctionFieldMap k κ E c₁ j₁
  let β₂ := constantCoverGeometricFunctionFieldMap k κ E c₂ j₂
  have hinverse (z : WE₂.left.functionField) :
      β₁ (e.symm z) = ψ.symm (β₂ z) := by
    apply ψ.injective
    rw [RingEquiv.apply_symm_apply, ← he, RingEquiv.apply_symm_apply]
  have hrestrict (W : Place κ (Y₁).functionField) :
      vE (constantCoverGeometricPlaceRestrict k κ E c₁ j₁ W) =
        constantCoverGeometricPlaceRestrict k κ E c₂ j₂ (v W) := by
    apply Place.ext
    rw [hcomapE, constantCoverGeometricPlaceRestrict_toValuationSubring,
      constantCoverGeometricPlaceRestrict_toValuationSubring, hcomap]
    ext z
    change β₁ (e.symm z) ∈ W.toValuationSubring ↔ ψ.symm (β₂ z) ∈ W.toValuationSubring
    rw [hinverse]
  have hstageBoundary (P : Place E WE₁.left.functionField) :
      P ∈ M₁.openBoundaryPlaces jE₁ ↔ vE P ∈ M₂.openBoundaryPlaces jE₂ := by
    obtain ⟨W, hW, _⟩ := constantCoverGeometricPlaceRestrict_fiber k κ E c₁ j₁ P
    rw [literalOpenPairModel_openBoundaryPlaces, literalOpenPairModel_openBoundaryPlaces]
    rw [← hW, hrestrict]
    rw [TameGenericMarking.constantCoverGeometricPlaceRestrict_boundary_iff
      k κ E c₁ j₁ (tameCuspMarking k κ c₁ j₁).toTameGenericMarking,
      TameGenericMarking.constantCoverGeometricPlaceRestrict_boundary_iff
        k κ E c₂ j₂ (tameCuspMarking k κ c₂ j₂).toTameGenericMarking]
    exact hboundary W
  obtain ⟨t, ht, hfield⟩ :=
    CurveModel.exists_semilinear_iso_functionFieldMap_eq σE e hcoeffE M₁ M₂
  have hpoint := CurveModel.iso_apply_closedPoint_of_functionFieldMap
    e vE hordE M₁ M₂ t hfield
  let hOpen₁ : IsOpenImmersion jE₁ :=
    inferInstanceAs (IsOpenImmersion (constantBaseChangeOpen k E c₁ j₁))
  let hOpen₂ : IsOpenImmersion jE₂ :=
    inferInstanceAs (IsOpenImmersion (constantBaseChangeOpen k E c₂ j₂))
  obtain ⟨f, hf⟩ := @AnabelianGeometry.FunctionField.exists_openIso_of_modelIso_place_map
    E E _ _ _ _ _ _ coefficient₁ coefficient₂ M₁ M₂ vE t hpoint _ _ _ _ jE₁ jE₂
    hOpen₁ hOpen₂ hstageBoundary
  refine ⟨vE, hcomapE, hordE, hdegE, hrestrict, t, ht, hfield, hpoint, f, hf, ?_⟩
  let σSpec : Spec (.of E) ⟶ Spec (.of E) := Spec.map (CommRingCat.ofHom σE.toRingHom)
  calc
    f.hom ≫ (jE₂ ≫ cE₂) ≫ σSpec =
        (f.hom ≫ jE₂) ≫ (cE₂ ≫ σSpec) := by simp only [Category.assoc]
    _ = (jE₁ ≫ t.hom) ≫ (cE₂ ≫ σSpec) :=
      congrArg (fun h : WE₁.left ⟶ M₂.C => h ≫ (cE₂ ≫ σSpec)) hf
    _ = jE₁ ≫ (t.hom ≫ cE₂ ≫ σSpec) := Category.assoc jE₁ t.hom (cE₂ ≫ σSpec)
    _ = jE₁ ≫ cE₁ := congrArg (fun h : M₁.C ⟶ Spec (.of E) => jE₁ ≫ h) ht

end OriginalNativeCuspRayUnits

section InteriorClosedCenters

open AlgebraicCurve FunctionField
open scoped Pointwise

/-- An automorphism preserving the boundary and every normalized interior
order is the identity. Functions vanishing at the boundary suffice: adding
one determines such a function up to a constant, and its boundary value
fixes the constant. Finite approximation then handles every function. -/
private theorem ringEquiv_eq_refl_of_fixed_interior_orders
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    [IsCurveOver k F] (S : Finset (Place k F)) (hS : S.Nonempty)
    (a : F ≃+* F)
    (hinterior : ∀ (v : Place k F), v ∉ S → ∀ x : F, v.ord (a x) = v.ord x)
    (hboundary : ∀ x : F, (∀ v ∈ S, 0 < v.ord x) → ∀ v ∈ S, 0 < v.ord (a x)) :
    a = RingEquiv.refl F := by
  classical
  obtain ⟨w, hw⟩ := hS
  let : HasPrincipalDivisors k F := IsCurveOver.toHasPrincipalDivisors
  let : Module.Finite k w.ResidueField := IsCurveOver.finiteResidue w
  have ord_add_one (f : F) (v : Place k F) (hp : 0 < v.ord f) : v.ord (f + 1) = 0 := by
    have hf : f ≠ 0 := by
      rintro rfl
      simp only [v.ord_zero, lt_self_iff_false] at hp
    rw [v.ord_add_eq_min_of_ne hf one_ne_zero (by rw [v.ord_one]; exact hp.ne'),
      v.ord_one, min_eq_right hp.le]
  have fixed (x : F) (hx : ∀ v ∈ S, 0 < v.ord x) : a x = x := by
    have hax := hboundary x hx
    have hn : x + 1 ≠ 0 := by
      intro he
      have hxneg : x = -1 := by
        simpa only [add_sub_cancel_right, zero_sub] using congrArg (fun y : F => y - 1) he
      have h := hx w hw
      rw [hxneg, w.ord_neg, w.ord_one] at h
      exact (lt_irrefl (0 : ℤ)) h
    have han : a (x + 1) ≠ 0 := (map_ne_zero a).mpr hn
    have hord (v : Place k F) : v.ord (a (x + 1)) = v.ord (x + 1) := by
      by_cases hv : v ∈ S
      · rw [map_add, map_one, ord_add_one _ _ (hax v hv), ord_add_one _ _ (hx v hv)]
      · exact hinterior v hv (x + 1)
    have hs (v : Place k F) : v.ord (a (x + 1) * (x + 1)⁻¹) = 0 := by
      rw [v.ord_mul han (inv_ne_zero hn), v.ord_inv, hord, add_neg_cancel]
    by_contra hne
    let q := a (x + 1) * (x + 1)⁻¹
    have hq : q ≠ 0 := mul_ne_zero han (inv_ne_zero hn)
    have hqsub : q - 1 = (a x - x) * (x + 1)⁻¹ := by
      calc
        q - 1 = (a (x + 1) - (x + 1)) * (x + 1)⁻¹ := by rw [sub_mul, mul_inv_cancel₀ hn]
        _ = _ := by rw [map_add, map_one, add_sub_add_right_eq_sub]
    have hdiff : a x - x ≠ 0 := sub_ne_zero.mpr hne
    have hqsub0 : q - 1 ≠ 0 := by rw [hqsub]; exact mul_ne_zero hdiff (inv_ne_zero hn)
    have hnonneg (v : Place k F) : 0 ≤ v.ord (q - 1) :=
      v.ord_nonneg_of_mem (v.toValuationSubring.sub_mem
        (v.mem_of_ord_nonneg hq (le_of_eq (hs v).symm)) v.toValuationSubring.one_mem)
    have hzero := ord_eq_zero_of_forall_ord_nonneg w hqsub0 hnonneg
    have hx0 : x ≠ 0 := by
      rintro rfl
      simpa only [w.ord_zero, lt_self_iff_false] using hx w hw
    have hpos : 0 < w.ord (a x - x) := by
      have hmin := w.min_ord_le_ord_add ((map_ne_zero a).mpr hx0) (neg_ne_zero.mpr hx0)
        (show a x + -x ≠ 0 by rw [← sub_eq_add_neg]; exact hdiff)
      rw [w.ord_neg, ← sub_eq_add_neg] at hmin
      exact (lt_min (hax w hw) (hx w hw)).trans_le hmin
    rw [hqsub, w.ord_mul hdiff (inv_ne_zero hn), w.ord_inv, ord_add_one _ _ (hx w hw),
      neg_zero, add_zero] at hzero
    exact (ne_of_gt hpos) hzero
  ext z
  change a z = z
  rcases eq_or_ne z 0 with rfl | hz
  · exact a.map_zero
  obtain ⟨t, ht, htord⟩ := Place.exists_forall_ord_eq_finset S
    (fun v => max 1 (1 - v.ord z))
  have htpos (v : Place k F) (hv : v ∈ S) : 0 < v.ord t := by
    rw [htord v hv]
    exact lt_of_lt_of_le Int.zero_lt_one (le_max_left _ _)
  have htzpos (v : Place k F) (hv : v ∈ S) : 0 < v.ord (t * z) := by
    rw [v.ord_mul ht hz, htord v hv]
    have h := le_max_right (1 : ℤ) (1 - v.ord z)
    omega
  have h := fixed (t * z) htzpos
  rw [map_mul, fixed t htpos] at h
  exact mul_left_cancel₀ ht h

/-- Closed centers in the original open suffice to determine a semilinear
compactification automorphism preserving that open. -/
private theorem modelIso_eq_refl_of_fixed_interior_centers
    {k F : Type} [Field k] [Finite k] [Field F] [Algebra k F]
    [IsCurveOver k F] (M : CurveModel k F)
    {U : Scheme} [Nonempty U] (j : U ⟶ M.C) [IsOpenImmersion j]
    (hm : (M.openBoundaryPlaces j).Nonempty) (e : M.C ≅ M.C)
    (hboundary : ∀ x : M.C, e.hom x ∈ Set.range j ↔ x ∈ Set.range j)
    (hpoint : ∀ x : closedPoints M.C, x.val ∈ Set.range j → e.hom x.val = x.val) :
    e = Iso.refl M.C := by
  classical
  let a := M.ffEquiv.trans (e.hom.functionFieldRingEquivOfIsOpenImmersion.trans M.ffEquiv.symm)
  have hd : DenseRange e.hom := e.hom.homeomorph.surjective.denseRange
  have hfield (x : F) : e.hom.denseFieldMap hd (M.ffEquiv x) = M.ffEquiv (a x) :=
    (M.ffEquiv.apply_symm_apply _).symm
  obtain ⟨τ, ha⟩ := GaloisCohomology.exists_finiteBaseAutomorphism_of_ringEquiv k a
  let S := (M.openBoundaryPlaces_finite j).toFinset
  have hS : ∀ v : Place k F, v ∈ S ↔ (M.placeEquiv.symm v).val ∉ Set.range j :=
    fun v => (M.openBoundaryPlaces_finite j).mem_toFinset
  have hSne : S.Nonempty := by
    obtain ⟨v, hv⟩ := hm
    exact ⟨v, (M.openBoundaryPlaces_finite j).mem_toFinset.mpr hv⟩
  let g : SemilinearAut k F := ⟨(a, τ), ha⟩
  let C := CurveModel.closedPointsEquivOfIso e
  have hp (x : closedPoints M.C) : g • M.placeOfPoint (C.symm x) = M.placeOfPoint x := by
    apply Place.ext
    apply SetLike.ext
    intro z
    obtain ⟨w, rfl⟩ := a.surjective z
    rw [SemilinearAut.smul_toValuationSubring]
    change g • w ∈ g • (M.placeOfPoint (C.symm x)).toValuationSubring ↔
      a w ∈ (M.placeOfPoint x).toValuationSubring
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul,
      ← CurveModel.ffEquiv_mem_stalk_range_iff M (C.symm x) w,
      ← CurveModel.ffEquiv_mem_stalk_range_iff M x (a w), ← hfield w]
    exact (e.hom.functionFieldMap_mem_stalk_range_iff_of_isOpenImmersion
      hd x.val (M.ffEquiv w)).symm
  have hindex (x : closedPoints M.C) : M.placeEquiv.symm (M.placeOfPoint x) = x :=
    M.placeEquiv.symm_apply_apply x
  have hOrd (x : closedPoints M.C) (z : F) :
      (M.placeOfPoint x).ord (a z) = (M.placeOfPoint (C.symm x)).ord z := by
    rw [← hp x]
    exact SemilinearAut.ord_smul g _ z
  have hStable (z : F) (hz : ∀ v ∈ S, 0 < v.ord z) (v : Place k F) (hv : v ∈ S) :
      0 < v.ord (a z) := by
    obtain ⟨x, rfl⟩ := M.placeEquiv.surjective v
    rw [M.placeEquiv_apply, hOrd]
    apply hz
    apply (hS _).mpr
    rw [hindex]
    have hnot : x.val ∉ Set.range j := by
      simpa only [Equiv.symm_apply_apply] using (hS _).mp hv
    exact fun h => hnot ((hboundary x.val).mp h)
  have hInterior (v : Place k F) (hv : v ∉ S) (z : F) : v.ord (a z) = v.ord z := by
    obtain ⟨x, rfl⟩ := M.placeEquiv.surjective v
    have hx : x.val ∈ Set.range j := by
      apply not_not.mp
      intro hnot
      apply hv
      apply (hS _).mpr
      rw [M.placeEquiv.symm_apply_apply x]
      exact hnot
    have hcx : C.symm x = x := Subtype.ext (hpoint x hx)
    rw [M.placeEquiv_apply, hOrd, hcx]
  have hid := ringEquiv_eq_refl_of_fixed_interior_orders S hSne a hInterior hStable
  have hmap : e.hom.denseFieldMap hd = RingHom.id M.C.functionField := by
    apply RingHom.ext
    intro z
    obtain ⟨w, rfl⟩ := M.ffEquiv.surjective z
    rw [hfield w, hid]
    rfl
  let p := M.C.fromSpecStalk (genericPoint M.C)
  have : IsDominant p := AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint M.C
  have : M.C.IsSeparated := ⟨by
    rw [← Limits.terminal.comp_from M.toBase]
    infer_instance⟩
  have hgeneric : p ≫ e.hom = p := by
    have h := EtaleFundamentalGroups.Spec_functionFieldMap_fromSpecStalk e.hom hd
    rw [hmap] at h
    change Spec.map (𝟙 M.C.functionField) ≫ p = p ≫ e.hom at h
    rw [Spec.map_id, Category.id_comp] at h
    exact h.symm
  apply Iso.ext
  exact ext_of_isDominant p (hgeneric.trans (Category.comp_id p).symm)

/-- Agreement on the original interior closed points determines both the
compactification and the actual open-curve isomorphism. -/
theorem compactificationIso_eq_of_interior_centers
    {k F : Type} [Field k] [Finite k] [Field F] [Algebra k F] [IsCurveOver k F]
    (M : CurveModel k F) {U V D : Scheme} [Nonempty U]
    (j : U ⟶ M.C) [IsOpenImmersion j] (i : V ⟶ D) [IsOpenImmersion i]
    (hm : (M.openBoundaryPlaces j).Nonempty)
    (f g : U ≅ V) (F₁ F₂ : M.C ≅ D)
    (hf : j ≫ F₁.hom = f.hom ≫ i) (hg : j ≫ F₂.hom = g.hom ≫ i)
    (hcenter : ∀ p : U, IsClosed ({p} : Set U) → f.hom p = g.hom p) :
    f = g ∧ F₁ = F₂ := by
  let e := F₁ ≪≫ F₂.symm
  let u := f ≪≫ g.symm
  have hleft : j ≫ e.hom ≫ F₂.hom = f.hom ≫ i := by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, F₂.inv_hom_id, Category.comp_id, hf]
  have hright : (u.hom ≫ j) ≫ F₂.hom = f.hom ≫ i := by
    rw [Category.assoc, hg, Iso.trans_hom, Iso.symm_hom,
      Category.assoc, g.inv_hom_id_assoc]
  have hcommute : j ≫ e.hom = u.hom ≫ j :=
    (cancel_mono F₂.hom).mp ((Category.assoc _ _ _).trans (hleft.trans hright.symm))
  have hmap (p : U) : e.hom (j p) = j (u.hom p) :=
    congrArg (fun v : U ⟶ M.C => v p) hcommute
  have hpreserve (p : M.C) : e.hom p ∈ Set.range j ↔ p ∈ Set.range j := by
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨w, rfl⟩ := u.hom.homeomorph.surjective z
      exact ⟨w, e.hom.homeomorph.injective ((hmap w).trans hz)⟩
    · rintro ⟨z, rfl⟩
      exact ⟨u.hom z, (hmap z).symm⟩
  have hfix (p : closedPoints M.C) (hp : p.val ∈ Set.range j) : e.hom p.val = p.val := by
    obtain ⟨z, hz⟩ := hp
    have hset : j ⁻¹' ({p.val} : Set M.C) = ({z} : Set U) := by
      ext q
      simp only [Set.mem_preimage, Set.mem_singleton_iff, ← hz, j.isOpenEmbedding.injective.eq_iff]
    have hclosed : IsClosed ({z} : Set U) := hset ▸ p.property.preimage j.continuous
    apply F₂.hom.homeomorph.injective
    have h₁ := congrArg (fun v : U ⟶ D => v z) hleft
    have h₂ := congrArg (fun v : U ⟶ D => v z) hg
    change F₂.hom (e.hom (j z)) = i (f.hom z) at h₁
    change F₂.hom (j z) = i (g.hom z) at h₂
    rw [← hz]
    exact h₁.trans ((congrArg i (hcenter z hclosed)).trans h₂.symm)
  have hid := modelIso_eq_refl_of_fixed_interior_centers M j hm e hpreserve hfix
  have hF : F₁ = F₂ := by
    apply Iso.ext
    have hh := congrArg (fun e' : M.C ≅ M.C => e'.hom ≫ F₂.hom) hid
    simpa only [e, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      Category.assoc, F₂.inv_hom_id, Category.comp_id, Category.id_comp] using hh
  refine ⟨?_, hF⟩
  apply Iso.ext
  apply (cancel_mono i).mp
  rw [← hf, ← hg, hF]

end InteriorClosedCenters

end EtaleFundamentalGroups.Tame

/-! ## Rigidity from the arithmetic first quotient -/

open ProCGroups.Abelian AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

attribute [local instance] arithmeticPreimage_compactSpace

/-- The first quotient computes conjugation on the abelianization of each
normal constant preimage, including the effect of the arithmetic deck element. -/
private theorem abelianPreimage_eq_of_first_inner
    {P Γ : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [T2Space P] [CompactSpace P] [Group Γ] [TopologicalSpace Γ]
    (π : P →ₜ* Γ) [CompactSpace (π).toMonoidHom.ker] (G : OpenSubgroup Γ)
    [(arithmeticPreimage π G).toSubgroup.Normal]
    (x y : arithmeticPreimage π G) (d : P)
    (h : arithmeticFirstMk (π).toMonoidHom.ker y.val =
      arithmeticFirstMk (π).toMonoidHom.ker d * arithmeticFirstMk (π).toMonoidHom.ker x.val *
        (arithmeticFirstMk (π).toMonoidHom.ker d)⁻¹) :
    TopologicalAbelianization.mk (arithmeticPreimage π G) y =
      TopologicalAbelianization.congr
        (ProCGroups.Subgroup.conjNormalContinuousMulEquiv (arithmeticPreimage π G).toSubgroup d)
        (TopologicalAbelianization.mk (arithmeticPreimage π G) x) := by
  let H := arithmeticPreimage π G
  let e := ProCGroups.Subgroup.conjNormalContinuousMulEquiv H.toSubgroup d
  have hfirst : arithmeticPreimageFirstMap π G y = arithmeticPreimageFirstMap π G (e x) := by
    apply Subtype.ext
    change arithmeticFirstMk (π).toMonoidHom.ker y.val =
      arithmeticFirstMk (π).toMonoidHom.ker (d * x.val * d⁻¹)
    rw [map_mul, map_mul, map_inv]
    exact h
  have hab : TopologicalAbelianization.mk H y = TopologicalAbelianization.mk H (e x) := by
    apply (arithmeticPreimageFirstAbelianizationEquiv π G).injective
    rw [arithmeticPreimageFirstAbelianizationEquiv_apply_mk,
      arithmeticPreimageFirstAbelianizationEquiv_apply_mk, hfirst]
  exact hab.trans (TopologicalAbelianization.congr_apply_mk e x).symm

end EtaleFundamentalGroups.Tame

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry

namespace AlgebraicGeometry.FiniteEtale

/-- Push a point section through the actual semilinear curve map without
changing its Galois labels. The fiber isomorphism uses the given generic
fiber comparison of the curve map. -/
private theorem repointedFieldPointGaloisHom_of_semilinear_curve_map
    (E κ Ω₁ Ω₂ : Type) [Field E] [Field κ] [Field Ω₁] [Field Ω₂]
    [Algebra E κ] [IsSepClosure E κ] [IsSepClosed κ] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    {X₁ X₂ : Scheme} [IsIntegral X₁] [IsIntegral X₂]
    (f : X₁ ⟶ X₂) (P : Spec (.of E) ⟶ X₁) (Q : Spec (.of E) ⟶ X₂)
    (z₁ : Spec (.of Ω₁) ⟶ X₁) (z₂ : Spec (.of Ω₂) ⟶ X₂)
    (a : κ ≃+* κ)
    (ha : ∀ (σ : Gal(κ/E)) x, a (σ x) = σ (a x))
    (hpoint : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ (ξ E κ ≫ Q) =
      (ξ E κ ≫ P) ≫ f)
    (sP : fiber (ξ E κ ≫ P) ≅ fiber z₁) (t : fiber (z₁ ≫ f) ≅ fiber z₂) :
    ∃ sQ : fiber (ξ E κ ≫ Q) ≅ fiber z₂,
      ∀ σ : Gal(κ/E), repointedFieldPointGaloisHom E κ Q z₂ sQ σ =
        continuousConjAut t (fundamentalGroupHom f z₁
          (repointedFieldPointGaloisHom E κ P z₁ sP σ)) := by
  let x := ξ E κ ≫ P
  let y := ξ E κ ≫ Q
  let e := Scheme.Spec.mapIso a.toCommRingCatIso.op
  let u := eqToIso (congrArg fiber hpoint.symm) ≪≫ (fiberSourceIso y e).symm
  let v : fiber (x ≫ f) ≅ fiber (z₁ ≫ f) :=
    (pullbackFiberIso f x).symm ≪≫
      Functor.isoWhiskerLeft (pullback f) sP ≪≫ pullbackFiberIso f z₁
  let sQ := u.symm ≪≫ v ≪≫ t
  refine ⟨sQ, ?_⟩
  intro σ
  have hu : u.conjAut (fundamentalGroupHom f x
      (fieldSourceAbsoluteGaloisHom E κ P σ)) = fieldSourceAbsoluteGaloisHom E κ Q σ :=
    fieldSourceAbsoluteGaloisHom_semilinear_naturality E E κ κ f P Q a hpoint σ σ (ha σ)
  have hinv : u.symm.conjAut (fieldSourceAbsoluteGaloisHom E κ Q σ) =
      fundamentalGroupHom f x (fieldSourceAbsoluteGaloisHom E κ P σ) :=
    (congrArg u.symm.conjAut hu).symm.trans (u.conjAut.symm_apply_apply _)
  change (u.symm ≪≫ v ≪≫ t).conjAut (fieldSourceAbsoluteGaloisHom E κ Q σ) =
    t.conjAut (fundamentalGroupHom f z₁ (sP.conjAut (fieldSourceAbsoluteGaloisHom E κ P σ)))
  rw [Iso.trans_conjAut, Iso.trans_conjAut, hinv]
  exact congrArg t.conjAut
    (fundamentalGroupHom_conjAut f x z₁ sP (fieldSourceAbsoluteGaloisHom E κ P σ))

end AlgebraicGeometry.FiniteEtale

namespace EtaleFundamentalGroups.Tame

/-- The original open-curve map determines its scalar automorphism. -/
private theorem scalar_eq_of_original_curve_iso
    {k : Type} [Field k] {X Y : Scheme} [Nonempty X]
    (c : X ⟶ Spec (.of k)) (d : Y ⟶ Spec (.of k))
    (f : X ≅ Y) (a b : k ≃+* k)
    (ha : f.hom ≫ d ≫ Spec.map (CommRingCat.ofHom a.toRingHom) = c)
    (hb : f.hom ≫ d ≫ Spec.map (CommRingCat.ofHom b.toRingHom) = c) :
    a = b := by
  let v := f.hom ≫ d
  have hsurj : Function.Surjective v := fun x =>
    ⟨Classical.choice (inferInstance : Nonempty X), Subsingleton.elim _ x⟩
  let : IsDominant v := ⟨hsurj.denseRange⟩
  have hspec : Spec.map (CommRingCat.ofHom a.toRingHom) =
      Spec.map (CommRingCat.ofHom b.toRingHom) :=
    ext_of_isDominant v (by
      change (f.hom ≫ d) ≫ Spec.map (CommRingCat.ofHom a.toRingHom) =
        (f.hom ≫ d) ≫ Spec.map (CommRingCat.ofHom b.toRingHom)
      rw [Category.assoc, Category.assoc, ha, hb])
  exact RingEquiv.ext fun x =>
    congrArg (fun g : CommRingCat.of k ⟶ CommRingCat.of k => g.hom x)
      (Spec.map_injective hspec)

end EtaleFundamentalGroups.Tame

namespace EtaleFundamentalGroups.Tame

open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.FiniteField
open AlgebraicGeometry.FiniteEtale AlgebraicCurve FunctionField.RayClass
open scoped BigOperators

section NativeConstantPointSeparation

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ) [FiniteDimensional k E]
  [IsAlgClosure E κ] [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {C X : Scheme} [IsIntegral C] [IsNormalIntegral C] [IsIntegral X]
  [IsNormalIntegral X] [IsLocallyNoetherian X]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyConnected c]
  (j : X ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  (Ω : Type) [Field Ω] [Algebra X.functionField Ω] [IsSepClosure X.functionField Ω]
  [IsSepClosed Ω]

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension
  Inertia.smoothOpenCurve constantCoverTameGeometricKernel_compactSpace

local notation "W" => CategoryTheory.Functor.obj
  (C := FiniteEtale (Spec (CommRingCat.of k))) (D := FiniteEtale X) (pullback (j ≫ c))
  (originalConstantFieldCover k E)
local notation "F" => AlgebraicGeometry.Scheme.functionField
  (CategoryTheory.Comma.left (CategoryTheory.MorphismProperty.Comma.toComma W))
local notation "cE" => constantBaseChangeCompactificationStructure k E c
local notation "jE" => constantBaseChangeOpen k E c j
local notation "xC" => Scheme.genericExtensionMorphism X Ω
local notation "xE" => arithmeticConstantFieldLift k E κ (j ≫ c) xC
local notation "π" => tameArithmeticProjection k κ c j xC
local notation "H" => nativeConstantCoverFixingGroup k κ E
local notation "m" => Inertia.openSourceBoundaryModulus cE jE
local notation "R" => {P : Spec (CommRingCat.of E) ⟶
  CategoryTheory.Comma.left (CategoryTheory.MorphismProperty.Comma.toComma W) //
    P ≫ (jE ≫ cE) = 𝟙 _}

/-- The literal equality of pointings gives the same map in the cast and
fiber-transport definitions of the pointed group homomorphism. -/
private theorem pointedGroupHom_eq_transport
    {Y Z : Scheme} {L : Type} [Field L] [IsSepClosed L]
    (q : Y ⟶ Z) (y : Spec (.of L) ⟶ Y) (x : Spec (.of L) ⟶ Z)
    (h : y ≫ q = x) (g : π₁ᵉᵗ(y)) :
    continuousConjAut (eqToIso (congrArg fiber h)) (fundamentalGroupHom q y g) =
      pointedFundamentalGroupHom q y x h g := by
  subst x
  rfl

omit [IsAlgClosure E κ] in
/-- Push a finite-stage rational point section along the original covering.
The same fiber comparison accounts for every Galois label. -/
private theorem exists_originalPointSection_of_constantStage
    (P : R) (p : Spec (.of E) ⟶ X) (hp : P.val ≫ (W).hom = p)
    (sP : fiber (ξ E κ ≫ P.val) ≅ fiber xE) :
    ∃ t : fiber (ξ E κ ≫ p) ≅ fiber xC,
      ∀ γ : Gal(κ/E),
        tameProjection c j xC
          (repointedFieldPointGaloisHom E κ p xC t γ) =
        (constantCoverTameEquivArithmeticPreimage k κ E c j Ω
          (tameProjection cE jE xE (repointedFieldPointGaloisHom E κ P.val xE sP γ))).val := by
  let : IsIntegral (W).left := isIntegral_left_of_isConnected_finiteEtale (W)
  let h := arithmeticConstantFieldLift_comp k E κ (j ≫ c) xC
  obtain ⟨t, ht⟩ := exists_repointedFieldPointGaloisHom_pushforward E κ Ω
    (S := (W).left) (X := X) (W).hom P.val p hp xE xC h sP
  refine ⟨t, ?_⟩
  intro γ
  rw [constantCoverTameEquivArithmeticPreimage_coe]
  apply congrArg (tameProjection c j xC)
  refine (ht γ).trans ?_
  let g := repointedFieldPointGaloisHom E κ P.val xE sP γ
  change continuousConjAut (eqToIso (congrArg fiber h))
      (fundamentalGroupHom (W).hom xE g) = pointedFundamentalGroupHom (W).hom xE xC h g
  exact pointedGroupHom_eq_transport (W).hom xE xC h g

omit [IsAlgClosure E κ] in
/-- Inner agreement in the first quotient makes two rational point sections
agree up to the literal coefficient action at the finite stage. -/
private theorem constantStage_rationalPoint_eq_of_first_inner
    (hr : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c j)) :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E F := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ [Algebra (RatFunc E) F] [IsScalarTower E (RatFunc E) F]
      [FunctionField E F] [HasPrincipalDivisors E F],
      let _ : Fintype E := Fintype.ofFinite E
      ∀ (P Q : R) (sP : fiber (ξ E κ ≫ P.val) ≅ fiber xE)
        (sQ : fiber (ξ E κ ≫ Q.val) ≅ fiber xE) (g : π₁ᵉᵗ(xC)),
      let label := FiniteField.frobeniusAlgEquivOfAlgebraic E κ
      let a := constantCoverTameEquivArithmeticPreimage k κ E c j Ω
        (tameProjection cE jE xE (repointedFieldPointGaloisHom E κ P.val xE sP label))
      let z := constantCoverTameEquivArithmeticPreimage k κ E c j Ω
        (tameProjection cE jE xE (repointedFieldPointGaloisHom E κ Q.val xE sQ label))
      let b := arithmeticFirstMk (π).toMonoidHom.ker (tameProjection c j xC g)
      arithmeticFirstMk (π).toMonoidHom.ker z.val =
        b⁻¹ * arithmeticFirstMk (π).toMonoidHom.ker a.val * b →
      Q = constantCoverCoefficientRationalPoint k κ E c j
        ((arithmeticFundamentalGroupHom k κ (j ≫ c) xC g).restrictNormal E) P := by
  intro finiteE coefficient rational tower functionField principal fintypeE
    P Q sP sQ g label a z b h
  let B := arithmeticPreimage π H
  let : _root_.IsGalois k E := inferInstance
  let : B.toSubgroup.Normal := (inferInstance : E.fixingSubgroup.Normal).comap (π).toMonoidHom
  let A := constantCoverRayTameAbelianEquiv k κ E c j Ω
  let T := TopologicalAbelianization.congr (constantCoverTameEquivArithmeticPreimage k κ E c j Ω)
  let d := (tameProjection c j xC g)⁻¹
  have hfirst : arithmeticFirstMk (π).toMonoidHom.ker z.val =
      arithmeticFirstMk (π).toMonoidHom.ker d * arithmeticFirstMk (π).toMonoidHom.ker a.val *
        (arithmeticFirstMk (π).toMonoidHom.ker d)⁻¹ := by
    rw [show d = (tameProjection c j xC g)⁻¹ from rfl, map_inv, inv_inv]
    exact h
  have hab := abelianPreimage_eq_of_first_inner π H a z d hfirst
  have hP : T (A (rationalPointRayFrobenius cE jE P)) = TopologicalAbelianization.mk B a :=
    (congrArg T (constantCoverRayTameAbelianEquiv_rationalPoint k κ E c j Ω P sP)).trans
      (TopologicalAbelianization.congr_apply_mk _ _)
  have hQ : T (A (rationalPointRayFrobenius cE jE Q)) = TopologicalAbelianization.mk B z :=
    (congrArg T (constantCoverRayTameAbelianEquiv_rationalPoint k κ E c j Ω Q sQ)).trans
      (TopologicalAbelianization.congr_apply_mk _ _)
  let P' := constantCoverCoefficientRationalPoint k κ E c j
    ((arithmeticFundamentalGroupHom k κ (j ≫ c) xC g).restrictNormal E) P
  have hP' : T (A (rationalPointRayFrobenius cE jE P')) =
      TopologicalAbelianization.congr
        (ProCGroups.Subgroup.conjNormalContinuousMulEquiv B.toSubgroup d)
        (TopologicalAbelianization.mk B a) :=
    (constantCoverRayRationalPointFrobenius_conjugation k κ E c j Ω g P).trans
      (congrArg (TopologicalAbelianization.congr
        (ProCGroups.Subgroup.conjNormalContinuousMulEquiv B.toSubgroup d)) hP)
  have hfrob := A.injective (T.injective ((hQ.trans hab).trans hP'.symm))
  let points := Inertia.rationalPointEquivDegreeOneInteriorPlace cE jE
  let p := points P'
  let q := points Q
  have hdegree : (p.val.deg : ℤ) < ∑ v ∈ (m).support, (v.deg : ℤ) := by
    rw [p.property.2]
    exact constantCoverSource_boundaryDegree_gt_one k κ E c j hr
  have heq := eq_of_arithmeticRayFrobenius_eq_of_support_degree
    m q.val p.val q.property.1 p.property.1 hdegree hfrob
  exact points.injective (Subtype.ext heq)

omit [Finite k] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  [FiniteDimensional k E] [IsAlgClosure E κ] [IsSepClosure E κ]
  [IsIntegral C] [IsNormalIntegral C] [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyConnected c] [IsOpenImmersion j]
  [GeometricallyConnected (j ≫ c)] in
/-- Coefficient conjugation changes the lift at the finite stage and preserves
its closed center on the original open curve. -/
private theorem constantCoverCoefficientRationalPoint_center
    (τ : Gal(E/k)) (P : R) :
    (W).hom ((constantCoverCoefficientRationalPoint k κ E c j τ P).val
      (IsLocalRing.closedPoint E)) = (W).hom (P.val (IsLocalRing.closedPoint E)) := by
  let b := Spec.algebraMap k E
  let f := j ≫ c
  have hP : P.val ≫ Limits.pullback.fst b f = 𝟙 _ := by
    change P.val ≫ Limits.pullback.fst (originalConstantFieldCover k E).hom f = _
    rw [← constantBaseChangeOpen_structure k E c j]
    exact P.property
  have h := coefficientBaseChangeRationalPoint_projection k E f τ ⟨P.val, hP⟩
  have hat := congrArg (fun p : Spec (.of E) ⟶ X => p (IsLocalRing.closedPoint E)) h
  change (W).hom ((constantCoverCoefficientRationalPoint k κ E c j τ P).val
      (IsLocalRing.closedPoint E)) = (W).hom (P.val
        (Spec.map (CommRingCat.ofHom τ.symm.toRingHom) (IsLocalRing.closedPoint E))) at hat
  rw [show Spec.map (CommRingCat.ofHom τ.symm.toRingHom) (IsLocalRing.closedPoint E) =
    IsLocalRing.closedPoint E from Subsingleton.elim _ _] at hat
  exact hat

end NativeConstantPointSeparation
end EtaleFundamentalGroups.Tame

namespace AlgebraicGeometry

/-- Extend the original semilinear curve map to a rational point of a
finite constant stage, with the corresponding literal geometric point. -/
private theorem exists_rationalPoint_image_of_semilinear_curve_map
    {k E κ : Type} [Field k] [Field E] [Field κ] [Algebra k E] [Algebra E κ]
    {X Y : Scheme} (c : X ⟶ Spec (.of k)) (d : Y ⟶ Spec (.of k)) (f : X ⟶ Y)
    (a : k ≃+* k) (b : E ≃+* E) (B : κ ≃+* κ)
    (hf : f ≫ d ≫ Spec.map (CommRingCat.ofHom a.toRingHom) = c)
    (hb : ∀ x : k, b (algebraMap k E x) = algebraMap k E (a x))
    (hB : ∀ x : E, B (algebraMap E κ x) = algebraMap E κ (b x))
    (P : Spec (.of E) ⟶ X) (hP : P ≫ c = Spec.algebraMap k E) :
    ∃ Q : Spec (.of E) ⟶ Y, Q ≫ d = Spec.algebraMap k E ∧
      Spec.map (CommRingCat.ofHom B.symm.toRingHom) ≫ (Spec.algebraMap E κ ≫ Q) =
        (Spec.algebraMap E κ ≫ P) ≫ f ∧
      Q (IsLocalRing.closedPoint E) = f (P (IsLocalRing.closedPoint E)) := by
  let aSpec := Scheme.Spec.mapIso a.toCommRingCatIso.op
  let bSpec := Scheme.Spec.mapIso b.toCommRingCatIso.op
  let BSpec := Scheme.Spec.mapIso B.toCommRingCatIso.op
  let u := Spec.algebraMap k E
  let v := Spec.algebraMap E κ
  have hbSpec : bSpec.hom ≫ u = u ≫ aSpec.hom := by
    change Spec.map (CommRingCat.ofHom b.toRingHom) ≫ Spec.algebraMap k E =
      Spec.algebraMap k E ≫ Spec.map (CommRingCat.ofHom a.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun r : k →+* E => Spec.map (CommRingCat.ofHom r)) (RingHom.ext hb)
  have hBSpec : BSpec.hom ≫ v = v ≫ bSpec.hom := by
    change Spec.map (CommRingCat.ofHom B.toRingHom) ≫ Spec.algebraMap E κ =
      Spec.algebraMap E κ ≫ Spec.map (CommRingCat.ofHom b.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun r : E →+* κ => Spec.map (CommRingCat.ofHom r)) (RingHom.ext hB)
  let Q := bSpec.hom ≫ P ≫ f
  refine ⟨Q, ?_, ?_, ?_⟩
  · apply (cancel_mono aSpec.hom).mp
    calc
      (Q ≫ d) ≫ aSpec.hom = bSpec.hom ≫ P ≫ (f ≫ d ≫ aSpec.hom) := by
        simp only [Q, Category.assoc]
      _ = bSpec.hom ≫ (P ≫ c) := congrArg (fun w => bSpec.hom ≫ P ≫ w) hf
      _ = bSpec.hom ≫ u := congrArg (bSpec.hom ≫ ·) hP
      _ = u ≫ aSpec.hom := hbSpec
  · change BSpec.inv ≫ v ≫ bSpec.hom ≫ P ≫ f = (v ≫ P) ≫ f
    have hcoeff : BSpec.inv ≫ (v ≫ bSpec.hom) = v := by
      rw [← hBSpec, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    calc
      _ = (BSpec.inv ≫ (v ≫ bSpec.hom)) ≫ P ≫ f := by simp only [Category.assoc]
      _ = (v ≫ P) ≫ f := by rw [hcoeff, Category.assoc]
  · change f (P (bSpec.hom (IsLocalRing.closedPoint E))) = f (P (IsLocalRing.closedPoint E))
    exact congrArg (fun z => f (P z)) (Subsingleton.elim _ _)

end AlgebraicGeometry

namespace GaloisCohomology

/-- Lift a scalar automorphism to the algebraic closure and restrict the
same lift to the specified finite constant stage. -/
private theorem exists_compatible_finite_scalar_lifts
    (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ] [IsAlgClosure k κ]
    (E : IntermediateField k κ) [FiniteDimensional k E] (a : k ≃+* k) :
    ∃ (b : E ≃+* E) (B : κ ≃+* κ),
      (∀ x : k, b (algebraMap k E x) = algebraMap k E (a x)) ∧
      ∀ x : E, B (algebraMap E κ x) = algebraMap E κ (b x) := by
  let p := ringChar k
  let : Fact p.Prime := ⟨CharP.prime_ringChar k⟩
  let : Finite E := Module.finite_of_finite k
  let : Algebra (ZMod p) k := ZMod.algebra k p
  let : Algebra (ZMod p) E :=
    ((algebraMap k E).comp (algebraMap (ZMod p) k)).toAlgebra
  let : Algebra (ZMod p) κ :=
    ((algebraMap k κ).comp (algebraMap (ZMod p) k)).toAlgebra
  let : IsScalarTower (ZMod p) k E := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower (ZMod p) k κ := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower (ZMod p) E κ := IsScalarTower.of_algebraMap_eq fun x =>
    IsScalarTower.algebraMap_apply k E κ (algebraMap (ZMod p) k x)
  have : IsAlgClosure (ZMod p) κ :=
    ⟨(inferInstance : IsAlgClosure k κ).isAlgClosed, Algebra.IsAlgebraic.trans (ZMod p) k κ⟩
  have : IsGalois (ZMod p) κ := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  let a₀ : k ≃ₐ[ZMod p] k :=
    AlgEquiv.ofCommutes a (fun z => RingHom.congr_fun
        (Subsingleton.elim (a.toRingHom.comp (algebraMap (ZMod p) k))
          (algebraMap (ZMod p) k)) z)
  obtain ⟨B, hB⟩ := AlgEquiv.restrictNormalHom_surjective κ (F := ZMod p) (K₁ := k) a₀
  let b := B.restrictNormal E
  refine ⟨b.toRingEquiv, B.toRingEquiv, ?_, fun x => (AlgEquiv.restrictNormal_commutes B E x).symm⟩
  intro x
  apply (algebraMap E κ).injective
  change algebraMap E κ (b (algebraMap k E x)) =
    algebraMap E κ (algebraMap k E (a x))
  have h₁ := AlgEquiv.restrictNormal_commutes B E (algebraMap k E x)
  have h₂ := AlgEquiv.restrictNormal_commutes B k x
  have h₃ := congrArg (fun e : k ≃ₐ[ZMod p] k => algebraMap k κ (e x)) hB
  calc
    _ = B (algebraMap E κ (algebraMap k E x)) := h₁
    _ = B (algebraMap k κ x) := congrArg B (IsScalarTower.algebraMap_apply k E κ x).symm
    _ = algebraMap k κ (B.restrictNormal k x) := h₂.symm
    _ = algebraMap k κ (a x) := h₃
    _ = _ := IsScalarTower.algebraMap_apply k E κ (a x)

end GaloisCohomology

namespace EtaleFundamentalGroups.Tame

open AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups.Cohomology
open AnabelianGeometry.FiniteField AlgebraicCurve

private theorem conjugate_after_repointing {G H : Type*} [Group G] [Group H]
    (q : G →* H) (r₁ r₂ g₁ g₂ g : G) (d : H)
    (hr : q r₂ = d⁻¹ * q r₁ * d) (hg : q g = q g₁ * d * (q g₂)⁻¹) :
    q (g₂ * r₂ * g₂⁻¹) = (q g)⁻¹ * q (g₁ * r₁ * g₁⁻¹) * q g := by
  simp only [map_mul, map_inv, hr, hg]
  group

section ClosedCenterComparison

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {C₁ C₂ X₁ X₂ : Scheme} [IsIntegral C₂] [IsNormalIntegral C₂]
  [IsIntegral X₁] [IsIntegral X₂] [IsNormalIntegral X₂] [IsLocallyNoetherian X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c₁] [SmoothOfRelativeDimension 1 c₂]
  [IsProper c₂] [GeometricallyConnected c₂]
  (j₁ : X₁ ⟶ C₁) (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  [GeometricallyConnected (j₂ ≫ c₂)]

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension
  Inertia.smoothOpenCurve

local notation "Ω₁" => SeparableClosure X₁.functionField
local notation "Ω₂" => SeparableClosure X₂.functionField
local notation "x₁" => Scheme.genericExtensionMorphism X₁ Ω₁
local notation "x₂" => Scheme.genericExtensionMorphism X₂ Ω₂
local notation "π" => tameArithmeticProjection k κ c₂ j₂ x₂
local notation "first" => ContinuousMonoidHom.comp
  (arithmeticFirstMk (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π)))
  (tameProjection c₂ j₂ x₂)

/-- Two semilinear morphisms with inner-related first maps have the same
image at each closed point of the original open curve. -/
private theorem closedCenter_eq_of_tameFirst_inner
    (hr : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c₂ j₂))
    (u v : X₁ ≅ X₂) (a b : k ≃+* k)
    (hu : u.hom ≫ (j₂ ≫ c₂) ≫ Spec.map (CommRingCat.ofHom a.toRingHom) = j₁ ≫ c₁)
    (hv : v.hom ≫ (j₂ ≫ c₂) ≫ Spec.map (CommRingCat.ofHom b.toRingHom) = j₁ ≫ c₁)
    (tu : fiber (x₁ ≫ u.hom) ≅ fiber x₂) (tv : fiber (x₁ ≫ v.hom) ≅ fiber x₂)
    (d : ArithmeticFirstQuotient (π).toMonoidHom.ker)
    (hinner : ∀ z : π₁ᵉᵗ(x₁),
      first (continuousConjAut tv (fundamentalGroupHom v.hom x₁ z)) =
        d⁻¹ * first (continuousConjAut tu (fundamentalGroupHom u.hom x₁ z)) * d)
    (x : X₁) (hx : IsClosed ({x} : Set X₁)) : u.hom x = v.hom x := by
  obtain ⟨E, finE, P, hP, hxP⟩ := exists_closedPoint_finiteConstant_morphism k κ (j₁ ≫ c₁) x hx
  let : FiniteDimensional k E := finE
  let : Finite E := Module.finite_of_finite k
  let : Fintype E := Fintype.ofFinite E
  let : IsAlgClosure E κ := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) E⟩
  let : IsSepClosure E κ := ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  let : IsFiniteEtale (Spec.algebraMap k E) := constantField_specMap_isFiniteEtale k E
  obtain ⟨aE, aκ, hka, hEa⟩ := GaloisCohomology.exists_compatible_finite_scalar_lifts k κ E a
  obtain ⟨bE, bκ, hkb, hEb⟩ := GaloisCohomology.exists_compatible_finite_scalar_lifts k κ E b
  obtain ⟨P₁, hP₁, hPu, hPuCenter⟩ := exists_rationalPoint_image_of_semilinear_curve_map
    (j₁ ≫ c₁) (j₂ ≫ c₂) u.hom a aE aκ hu hka hEa P hP
  obtain ⟨P₂, hP₂, hPv, hPvCenter⟩ := exists_rationalPoint_image_of_semilinear_curve_map
    (j₁ ≫ c₁) (j₂ ≫ c₂) v.hom b bE bκ hv hkb hEb P hP
  let W := (pullback (j₂ ≫ c₂)).obj (originalConstantFieldCover k E)
  let c := constantBaseChangeCompactificationStructure k E c₂
  let j := constantBaseChangeOpen k E c₂ j₂
  let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  let xE := arithmeticConstantFieldLift k E κ (j₂ ≫ c₂) x₂
  let R := {P : Spec (.of E) ⟶ W.left // P ≫ (j ≫ c) = 𝟙 _}
  let Q₁ : R := ⟨constantPointLift k E (j₂ ≫ c₂) P₁ hP₁, by
    rw [constantBaseChangeOpen_structure]
    exact constantPointLift_structure k E (j₂ ≫ c₂) P₁ hP₁⟩
  let Q₂ : R := ⟨constantPointLift k E (j₂ ≫ c₂) P₂ hP₂, by
    rw [constantBaseChangeOpen_structure]
    exact constantPointLift_structure k E (j₂ ≫ c₂) P₂ hP₂⟩
  have hQ₁ : Q₁.val ≫ W.hom = P₁ := constantPointLift_original k E (j₂ ≫ c₂) P₁ hP₁
  have hQ₂ : Q₂.val ≫ W.hom = P₂ := constantPointLift_original k E (j₂ ≫ c₂) P₂ hP₂
  obtain ⟨t⟩ := nonempty_fiber_iso (ξ E κ ≫ P) x₁
  obtain ⟨t₁⟩ := nonempty_fiber_iso (ξ E κ ≫ Q₁.val) xE
  obtain ⟨t₂⟩ := nonempty_fiber_iso (ξ E κ ≫ Q₂.val) xE
  obtain ⟨s₁, hs₁⟩ := exists_originalPointSection_of_constantStage k κ E c₂ j₂ Ω₂ Q₁ P₁ hQ₁ t₁
  obtain ⟨s₂, hs₂⟩ := exists_originalPointSection_of_constantStage k κ E c₂ j₂ Ω₂ Q₂ P₂ hQ₂ t₂
  obtain ⟨ru, hru⟩ := repointedFieldPointGaloisHom_of_semilinear_curve_map E κ Ω₁ Ω₂
    u.hom P P₁ x₁ x₂ aκ.symm
    (GaloisCohomology.ringEquiv_commutes_galois_of_finite_base E κ aκ.symm) hPu t tu
  obtain ⟨rv, hrv⟩ := repointedFieldPointGaloisHom_of_semilinear_curve_map E κ Ω₁ Ω₂
    v.hom P P₂ x₁ x₂ bκ.symm
    (GaloisCohomology.ringEquiv_commutes_galois_of_finite_base E κ bκ.symm) hPv t tv
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic E κ
  let g₁ : π₁ᵉᵗ(x₂) := Aut.of (ru.symm ≪≫ s₁)
  let g₂ : π₁ᵉᵗ(x₂) := Aut.of (rv.symm ≪≫ s₂)
  let r₁ := continuousConjAut tu (fundamentalGroupHom u.hom x₁
    (repointedFieldPointGaloisHom E κ P x₁ t σ))
  let r₂ := continuousConjAut tv (fundamentalGroupHom v.hom x₁
    (repointedFieldPointGaloisHom E κ P x₁ t σ))
  have hrepoint₁ : repointedFieldPointGaloisHom E κ P₁ x₂ s₁ σ = g₁ * r₁ * g₁⁻¹ := by
    exact (continuousConjAut_eq_conj ru s₁ (fieldSourceAbsoluteGaloisHom E κ P₁ σ)).trans
      (congrArg (MulAut.conj g₁) (hru σ))
  have hrepoint₂ : repointedFieldPointGaloisHom E κ P₂ x₂ s₂ σ = g₂ * r₂ * g₂⁻¹ := by
    exact (continuousConjAut_eq_conj rv s₂ (fieldSourceAbsoluteGaloisHom E κ P₂ σ)).trans
      (congrArg (MulAut.conj g₂) (hrv σ))
  have hmk : Function.Surjective (arithmeticFirstMk (π).toMonoidHom.ker) :=
    QuotientGroup.mk'_surjective (arithmeticFirstKernel (π).toMonoidHom.ker)
  have hq : Function.Surjective first := hmk.comp (tameProjection_surjective c₂ j₂ x₂)
  obtain ⟨g, hg⟩ := hq (first g₁ * d * (first g₂)⁻¹)
  have hfirst₁ := congrArg (arithmeticFirstMk (π).toMonoidHom.ker) (hs₁ σ)
  have hfirst₂ := congrArg (arithmeticFirstMk (π).toMonoidHom.ker) (hs₂ σ)
  let a₁ := constantCoverTameEquivArithmeticPreimage k κ E c₂ j₂ Ω₂
    (tameProjection c j xE (repointedFieldPointGaloisHom E κ Q₁.val xE t₁ σ))
  let a₂ := constantCoverTameEquivArithmeticPreimage k κ E c₂ j₂ Ω₂
    (tameProjection c j xE (repointedFieldPointGaloisHom E κ Q₂.val xE t₂ σ))
  have hcompare : arithmeticFirstMk (π).toMonoidHom.ker a₂.val =
      (first g)⁻¹ * arithmeticFirstMk (π).toMonoidHom.ker a₁.val * first g := by
    rw [← hfirst₁, ← hfirst₂, hrepoint₁, hrepoint₂]
    exact conjugate_after_repointing (first).toMonoidHom r₁ r₂ g₁ g₂ g d (hinner _) hg
  let K := W.left.functionField
  let : Algebra E K := (baseToFunctionField (j ≫ c)).toAlgebra
  let p := W.left.fromSpecStalk (genericPoint W.left)
  let : IsDominant p := AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint W.left
  have hp : p ≫ (j ≫ c) = Spec.map (CommRingCat.ofHom (algebraMap E K)) :=
    fromSpecStalk_genericPoint_comp_base (j ≫ c)
  let presentation := CurveModel.genericFieldSourceRatFuncAlgebra (j ≫ c) p hp
  let : Algebra (RatFunc E) K := presentation.val
  let : IsScalarTower E (RatFunc E) K := presentation.property.1
  let : FunctionField E K := presentation.property.2.1
  let : HasPrincipalDivisors E K := CurveModel.genericFieldSource_hasPrincipalDivisors (j ≫ c) p hp
  have hrel := constantStage_rationalPoint_eq_of_first_inner
    k κ E c₂ j₂ Ω₂ hr Q₁ Q₂ t₁ t₂ g hcompare
  let τ := (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) x₂ g).restrictNormal E
  have hcenter := congrArg (fun Q : R => W.hom (Q.val (IsLocalRing.closedPoint E))) hrel
  have hcenters := hcenter.trans (constantCoverCoefficientRationalPoint_center k κ E c₂ j₂ τ Q₁)
  have hq₁ := congrArg (fun p : Spec (.of E) ⟶ X₂ => p (IsLocalRing.closedPoint E)) hQ₁
  have hq₂ := congrArg (fun p : Spec (.of E) ⟶ X₂ => p (IsLocalRing.closedPoint E)) hQ₂
  rw [hPuCenter, hxP] at hq₁
  rw [hPvCenter, hxP] at hq₂
  exact hq₁.symm.trans (hcenters.symm.trans hq₂)

/-- The actual open and proper models, together with their scalar automorphism,
are uniquely determined by the first-quotient action up to inner conjugation. -/
theorem nativeTameFirstIsos_eq_of_inner
    [IsIntegral C₁] [IsProper c₁]
    (hr₁ : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c₁ j₁))
    (hr₂ : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c₂ j₂))
    (u v : X₁ ≅ X₂) (a b : k ≃+* k) (f g : C₁ ≅ C₂)
    (hfu : j₁ ≫ f.hom = u.hom ≫ j₂) (hgv : j₁ ≫ g.hom = v.hom ≫ j₂)
    (hu : u.hom ≫ (j₂ ≫ c₂) ≫ Spec.map (CommRingCat.ofHom a.toRingHom) = j₁ ≫ c₁)
    (hv : v.hom ≫ (j₂ ≫ c₂) ≫ Spec.map (CommRingCat.ofHom b.toRingHom) = j₁ ≫ c₁)
    (tu : fiber (x₁ ≫ u.hom) ≅ fiber x₂) (tv : fiber (x₁ ≫ v.hom) ≅ fiber x₂)
    (d : ArithmeticFirstQuotient (π).toMonoidHom.ker)
    (hinner : ∀ z : π₁ᵉᵗ(x₁),
      first (continuousConjAut tv (fundamentalGroupHom v.hom x₁ z)) =
        d⁻¹ * first (continuousConjAut tu (fundamentalGroupHom u.hom x₁ z)) * d) :
    u = v ∧ f = g ∧ a = b := by
  let K := C₁.functionField
  let : Algebra k K := (baseToFunctionField c₁).toAlgebra
  let p := C₁.fromSpecStalk (genericPoint C₁)
  let : IsDominant p := AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint C₁
  have hp : p ≫ c₁ = Spec.map (CommRingCat.ofHom (algebraMap k K)) :=
    fromSpecStalk_genericPoint_comp_base c₁
  let M := CurveModel.ofGenericFieldSource c₁ p hp
  let : IsCurveOver k K := CurveModel.genericFieldSource_isCurveOver c₁ p hp
  let j : X₁ ⟶ M.C := j₁
  let : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion j₁)
  have hpos : 0 < Nat.card (GeometricBoundaryPoint k κ c₁ j₁) :=
    lt_of_lt_of_le (by decide : 0 < 3) hr₁
  let cusp := Classical.choice ((Nat.card_pos_iff.mp hpos).1)
  have hboundary : (M.openBoundaryPlaces j).Nonempty :=
    (M.openBoundaryPlaces_nonempty_iff_complement_nonempty j).mpr
      ⟨cusp.val.val (IsLocalRing.closedPoint κ), cusp.property⟩
  obtain ⟨hopen, hproper⟩ := compactificationIso_eq_of_interior_centers M j j₂ hboundary
    u v f g hfu hgv
    (closedCenter_eq_of_tameFirst_inner k κ c₁ c₂ j₁ j₂ hr₂ u v a b hu hv tu tv d hinner)
  have hv' : u.hom ≫ (j₂ ≫ c₂) ≫ Spec.map (CommRingCat.ofHom b.toRingHom) = j₁ ≫ c₁ := by
    rw [hopen]
    exact hv
  exact ⟨hopen, hproper, scalar_eq_of_original_curve_iso (j₁ ≫ c₁) (j₂ ≫ c₂) u a b hu hv'⟩

end ClosedCenterComparison

end EtaleFundamentalGroups.Tame
