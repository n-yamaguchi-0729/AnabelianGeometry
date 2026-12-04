/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Rational.RatFuncAlgebraMapOrdEqZero
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncAlgEquivCongrRingEquivPlaceInftyEqPlaceOfPointZeroEq
public import Nyll.AnabelianGeometry.WeightFiltration.ModelIsoPlaceComparison

/-!
# Three fixed boundary places determine the original compactification

A change of coordinates sends two of the fixed places to zero and infinity.
Preserving the divisor of the coordinate then forces a constant scaling.
The third fixed place forces that scaling to be the identity. This applies to
arbitrary automorphisms of the actual genus-zero model over the closed field.
-/

public section

noncomputable section

open AlgebraicCurve AlgebraicCurve.RationalFunctionField

namespace AnabelianGeometry.ProjectiveLine

variable {K : Type} [Field K]

private theorem place_smul_eq_congr (s : RatFunc K ≃ₐ[K] RatFunc K) (v : Place K (RatFunc K)) :
    s • v = Place.congrRingEquiv s.toRingEquiv s.commutes v := by
  apply Place.ext
  apply SetLike.ext
  intro z
  simp only [Place.smul_toValuationSubring, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    Place.congrRingEquiv_toValuationSubring, ValuationSubring.mem_comap]
  rfl

open Classical in
private theorem ord_linear (a : K) (v : Place K (RatFunc K)) :
    v.ord ((RatFunc.X : RatFunc K) - RatFunc.C a) =
      (Finsupp.single (placeOfPoint K a) (1 : ℤ) + Finsupp.single (placeInfty K) (-1 : ℤ)) v := by
  have h := ord_X_sub_C K a v
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C] at h
  exact h

private theorem linear_ne_zero (a : K) :
    ((RatFunc.X : RatFunc K) - RatFunc.C a) ≠ 0 := by
  intro h
  apply Polynomial.X_sub_C_ne_zero a
  apply (RatFunc.algebraMap_injective K)
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_zero, h]

open Classical in
private theorem fixed_place_orders_of_linear
    (s : RatFunc K ≃ₐ[K] RatFunc K) (a : K)
    (hinf : s • placeInfty K = placeInfty K) (ha : s • placeOfPoint K a = placeOfPoint K a)
    (v : Place K (RatFunc K)) :
    v.ord (s (RatFunc.X - RatFunc.C a)) = v.ord (RatFunc.X - RatFunc.C a) := by
  obtain ⟨w, rfl⟩ := MulAction.surjective s v
  rw [Place.ord_smul]
  have hfinite : placeOfPoint K a = s • w ↔ placeOfPoint K a = w := by
    constructor
    · intro h
      exact (MulAction.injective s) (ha.trans h)
    · rintro rfl
      exact ha.symm
  have hInfinity : placeInfty K = s • w ↔ placeInfty K = w := by
    constructor
    · intro h
      exact (MulAction.injective s) (hinf.trans h)
    · rintro rfl
      exact hinf.symm
  simp only [ord_linear, Finsupp.add_apply, Finsupp.single_apply, hfinite, hInfinity]

open Classical in
private theorem ratFunc_eq_one_of_fixed_zero_infty_and
    (s : RatFunc K ≃ₐ[K] RatFunc K) (a : K) (ha : a ≠ 0)
    (hinf : s • placeInfty K = placeInfty K)
    (hzero : s • placeOfPoint K 0 = placeOfPoint K 0)
    (hthird : s • placeOfPoint K a = placeOfPoint K a) : s = 1 := by
  have hX (v : Place K (RatFunc K)) :
      v.ord (s RatFunc.X) = v.ord RatFunc.X := by
    simpa only [map_zero, sub_zero] using fixed_place_orders_of_linear s 0 hinf hzero v
  have hσX : s RatFunc.X ≠ 0 := (map_ne_zero s).mpr RatFunc.X_ne_zero
  obtain ⟨c, hc, hratio⟩ := exists_algebraMap_of_forall_ord_eq_zero
    (mul_ne_zero hσX (inv_ne_zero RatFunc.X_ne_zero)) (fun v => by
      rw [v.ord_mul hσX (inv_ne_zero RatFunc.X_ne_zero), Place.ord_inv, hX, add_neg_cancel])
  have hcX : s RatFunc.X = RatFunc.C c * RatFunc.X := by
    have h := congrArg (fun z : RatFunc K => z * RatFunc.X) hratio
    rwa [mul_assoc, inv_mul_cancel₀ RatFunc.X_ne_zero, mul_one, RatFunc.algebraMap_eq_C] at h
  have hca : c * (a / c) = a := by
    rw [mul_comm, div_mul_cancel₀ _ hc]
  have hlin : s (RatFunc.X - RatFunc.C a) = RatFunc.C c * (RatFunc.X - RatFunc.C (a / c)) := by
    have hC : s (RatFunc.C a) = RatFunc.C a := s.commutes a
    rw [map_sub, hC, hcX, mul_sub, ← map_mul, hca]
  have hval : (placeOfPoint K a).ord (RatFunc.X - RatFunc.C (a / c)) = 1 := by
    have hord := fixed_place_orders_of_linear s a hinf hthird (placeOfPoint K a)
    have hconst : (placeOfPoint K a).ord (RatFunc.C c) = 0 :=
      (placeOfPoint K a).ord_algebraMap c
    rw [hlin, (placeOfPoint K a).ord_mul ((map_ne_zero RatFunc.C).mpr hc)
      (linear_ne_zero (a / c)), hconst, zero_add,
      ord_linear a, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (placeOfPoint_ne_placeInfty K a), add_zero] at hord
    exact hord
  have hac : a / c = a := by
    by_contra hne
    have hp : placeOfPoint K a ≠ placeOfPoint K (a / c) :=
      fun h => hne ((placeOfPoint_injective K h).symm)
    rw [ord_linear, Finsupp.add_apply, Finsupp.single_eq_of_ne hp,
      Finsupp.single_eq_of_ne (placeOfPoint_ne_placeInfty K a), add_zero] at hval
    exact zero_ne_one hval
  have hc1 : c = 1 := by
    apply mul_left_cancel₀ ha
    rw [mul_one]
    exact ((div_eq_iff hc).mp hac).symm
  rw [hc1, map_one, one_mul] at hcX
  have hpoly : s.toRingHom.comp (algebraMap (Polynomial K) (RatFunc K)) =
      algebraMap (Polynomial K) (RatFunc K) := by
    apply Polynomial.ringHom_ext
    · intro b
      rw [RingHom.comp_apply, RatFunc.algebraMap_C]
      exact s.commutes b
    · rw [RingHom.comp_apply, RatFunc.algebraMap_X]
      exact hcX
  have hs : s.toRingHom = RingHom.id (RatFunc K) :=
    IsFractionRing.ringHom_ext (A := Polynomial K) (fun b => DFunLike.congr_fun hpoly b)
  apply AlgEquiv.ext
  intro b
  exact DFunLike.congr_fun hs b

/-- An automorphism of the rational function field over an algebraically
closed field fixing three distinct places is the identity. -/
theorem ratFunc_algEquiv_eq_one_of_three_fixed_places [IsAlgClosed K]
    (s : RatFunc K ≃ₐ[K] RatFunc K) (v w z : Place K (RatFunc K))
    (hvw : v ≠ w) (hzv : z ≠ v) (hzw : z ≠ w)
    (hv : s • v = v) (hw : s • w = w) (hz : s • z = z) : s = 1 := by
  classical
  obtain ⟨t, htV, htW⟩ := exists_algEquiv_congrRingEquiv_placeInfty_eq_placeOfPoint_zero_eq
    K v w hvw (eq_placeOfPoint_or_eq_placeInfty K v).symm
    (eq_placeOfPoint_or_eq_placeInfty K w).symm
  have htv : t • placeInfty K = v := (place_smul_eq_congr t _).trans htV
  have htw : t • placeOfPoint K 0 = w := (place_smul_eq_congr t _).trans htW
  let r := t⁻¹ * s * t
  have hinf : r • placeInfty K = placeInfty K := by
    change (t⁻¹ * s * t) • placeInfty K = placeInfty K
    rw [mul_smul, mul_smul, htv, hv, ← htv, inv_smul_smul]
  have hzero : r • placeOfPoint K 0 = placeOfPoint K 0 := by
    change (t⁻¹ * s * t) • placeOfPoint K 0 = placeOfPoint K 0
    rw [mul_smul, mul_smul, htw, hw, ← htw, inv_smul_smul]
  have hthird : r • (t⁻¹ • z) = t⁻¹ • z := by
    change (t⁻¹ * s * t) • (t⁻¹ • z) = t⁻¹ • z
    rw [mul_smul, mul_smul, smul_inv_smul, hz]
  have hzinfty : t⁻¹ • z ≠ placeInfty K := fun h =>
    hzv ((smul_inv_smul t z).symm.trans ((congrArg (fun b => t • b) h).trans htv))
  obtain ⟨a, ha⟩ := (eq_placeOfPoint_or_eq_placeInfty K (t⁻¹ • z)).resolve_right hzinfty
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hzw ((smul_inv_smul t z).symm.trans ((congrArg (fun b => t • b) ha).trans htw))
  rw [ha] at hthird
  have hr : r = 1 := ratFunc_eq_one_of_fixed_zero_infty_and r a ha0 hinf hzero hthird
  calc
    s = t * r * t⁻¹ := by
      change s = t * (t⁻¹ * s * t) * t⁻¹
      group
    _ = 1 := by rw [hr, mul_one, mul_inv_cancel]

end AnabelianGeometry.ProjectiveLine

open CategoryTheory AlgebraicGeometry
open AnabelianGeometry.ProjectiveLine

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral

private theorem modelIsoFieldEquiv_smul_fixed_point
    {K : Type} [Field K] (M : CurveModel K (RatFunc K))
    (e : M.C ≅ M.C) (he : e.hom ≫ M.toBase = M.toBase)
    (x : closedPoints M.C) (hx : e.hom x.val = x.val) :
    modelIsoFieldEquiv M M e he • M.placeOfPoint x = M.placeOfPoint x := by
  have hpt : (CurveModel.closedPointsEquivOfIso e).symm x = x := Subtype.ext hx
  have hp := modelIsoFieldEquiv_placeOfPoint M M e he x
  rw [hpt] at hp
  exact (place_smul_eq_congr (modelIsoFieldEquiv M M e he) (M.placeOfPoint x)).trans hp

private theorem modelIso_genericMap_eq_id
    {K F : Type} [Field K] [Field F] [Algebra K F] (M : CurveModel K F)
    (e : M.C ≅ M.C) (he : e.hom ≫ M.toBase = M.toBase)
    (h : modelIsoFieldEquiv M M e he = 1) (hd : DenseRange e.hom) :
    e.hom.functionFieldMap hd = RingHom.id M.C.functionField := by
  have hσ : (modelIsoFieldEquiv M M e he).toRingHom = RingHom.id F :=
    congrArg (fun u : F ≃ₐ[K] F => u.toRingHom) h
  apply RingHom.ext
  intro z
  apply M.ffEquiv.symm.injective
  have hz := DFunLike.congr_fun hσ (M.ffEquiv.symm z)
  change M.ffEquiv.symm (e.hom.functionFieldMap hd (M.ffEquiv (M.ffEquiv.symm z))) =
    M.ffEquiv.symm z at hz
  rw [M.ffEquiv.apply_symm_apply] at hz
  exact hz

private theorem modelIso_eq_refl_of_fieldEquiv_eq_one
    {K F : Type} [Field K] [Field F] [Algebra K F] (M : CurveModel K F)
    (e : M.C ≅ M.C) (he : e.hom ≫ M.toBase = M.toBase)
    (h : modelIsoFieldEquiv M M e he = 1) : e = Iso.refl M.C := by
  have hd : DenseRange e.hom := e.hom.homeomorph.surjective.denseRange
  have hfield := modelIso_genericMap_eq_id M e he h hd
  let t := M.C.fromSpecStalk (genericPoint M.C)
  have : IsDominant t := AlgebraicGeometry.FiniteEtale.genericPoint_isDominant M.C
  have : M.C.IsSeparated := ⟨by
    rw [← CategoryTheory.Limits.terminal.comp_from M.toBase]
    infer_instance⟩
  have hgeneric : t ≫ e.hom = t := by
    have hx := EtaleFundamentalGroups.Spec_functionFieldMap_fromSpecStalk e.hom hd
    rw [hfield] at hx
    change Spec.map (𝟙 M.C.functionField) ≫ t = t ≫ e.hom at hx
    rw [Spec.map_id, Category.id_comp] at hx
    exact hx.symm
  apply Iso.ext
  exact ext_of_isDominant t (hgeneric.trans (Category.comp_id t).symm)

/-- A linear automorphism of the original smooth proper rational model that
fixes three distinct closed points is the identity as a scheme morphism. -/
theorem modelIso_eq_refl_of_three_closedPoints
    {K : Type} [Field K] [IsAlgClosed K] (M : CurveModel K (RatFunc K))
    (e : M.C ≅ M.C) (he : e.hom ≫ M.toBase = M.toBase)
    (v w z : closedPoints M.C) (hvw : v ≠ w) (hzv : z ≠ v) (hzw : z ≠ w)
    (hv : e.hom v.val = v.val) (hw : e.hom w.val = w.val) (hz : e.hom z.val = z.val) :
    e = Iso.refl M.C := by
  have hf (x : closedPoints M.C) (hx : e.hom x.val = x.val) :
      modelIsoFieldEquiv M M e he • M.placeOfPoint x = M.placeOfPoint x :=
    modelIsoFieldEquiv_smul_fixed_point M e he x hx
  have h := ratFunc_algEquiv_eq_one_of_three_fixed_places (modelIsoFieldEquiv M M e he)
    (M.placeOfPoint v) (M.placeOfPoint w) (M.placeOfPoint z)
    (M.placeOfPoint_bijective.1.ne hvw) (M.placeOfPoint_bijective.1.ne hzv)
    (M.placeOfPoint_bijective.1.ne hzw) (hf v hv) (hf w hw) (hf z hz)
  exact modelIso_eq_refl_of_fieldEquiv_eq_one M e he h

end AnabelianGeometry.WeightFiltration
