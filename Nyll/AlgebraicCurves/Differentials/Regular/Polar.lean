/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Regular.Regular
public import Nyll.AlgebraicCurves.Differentials.Local.Uniformizer
public import Nyll.AlgebraicCurves.Places.Evaluation.Value

/-! # Polar differentials and gluing of branches

Allowing one pole pulls the regular lattice back under multiplication
by a uniformizer. Its coordinate in the frame dt/t belongs to the
valuation ring. Reducing this coordinate gives the actual residue,
including at nonrational places.
-/

@[expose] public section

noncomputable section

open KaehlerDifferential

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace Place

variable (v : Place K F)

/-- Regularity at the given place. -/
def IsRegularAt (ω : Ω[F⁄K]) : Prop :=
  Exists fun f : F => f ∈ v.toValuationSubring ∧ ω = f • v.dCoord

/-- Pole order at most one at the given place. -/
def HasSimplePoleAt (ω : Ω[F⁄K]) : Prop :=
  Exists fun f : F => v.uniformizer * f ∈ v.toValuationSubring ∧ ω = f • v.dCoord

/-- Prescribed residue of a form with at most a simple pole. -/
def HasSimpleResidue (ω : Ω[F⁄K]) (a : K) : Prop :=
  Exists fun f : F => ω = f • v.dCoord ∧ v.HasValue (v.uniformizer * f) a

theorem uniformizer_mem_toValuationSubring : v.uniformizer ∈ v.toValuationSubring :=
  v.integral_iff_order.mpr (by rw [v.ord_uniformizer]; exact zero_le_one)

theorem irreducible_mk_uniformizer :
    Irreducible (⟨v.uniformizer, v.uniformizer_mem_toValuationSubring⟩ : v.toValuationSubring) :=
  (IsDiscreteValuationRing.exists_irreducible v.toValuationSubring).choose_spec

theorem simple_iff {ω : Ω[F⁄K]} :
    v.HasSimplePoleAt ω ↔ v.uniformizer • ω ∈ v.regularFormImage := by
  rw [v.mem_regularFormImage]
  constructor
  · rintro ⟨f, integral, rfl⟩
    exact ⟨_, integral, (mul_smul v.uniformizer f _).symm⟩
  · rintro ⟨f, integral, eq⟩
    refine ⟨v.uniformizer⁻¹ * f, ?_, ?_⟩
    · rw [mul_inv_cancel_left₀ v.uniformizer_ne_zero]
      exact integral
    · rw [mul_smul, ← eq, inv_smul_smul₀ v.uniformizer_ne_zero]

/-- Differentials with at most a simple pole at this place. -/
def simplePoleDifferentials (v : Place K F) : Submodule K Ω[F⁄K] :=
  let scale := (v.uniformizer • (LinearMap.id : Ω[F⁄K] →ₗ[F] Ω[F⁄K])).restrictScalars K
  (v.regularFormImage.comap scale).copy {ω | v.HasSimplePoleAt ω}
    (Set.ext fun _ => v.simple_iff)

variable {v}

theorem IsRegularAt.hasSimplePoleAt {ω : Ω[F⁄K]} (h : v.IsRegularAt ω) : v.HasSimplePoleAt ω := by
  obtain ⟨f, integral, eq⟩ := h
  exact ⟨f, mul_mem v.uniformizer_mem_toValuationSubring integral, eq⟩

theorem HasSimpleResidue.hasSimplePoleAt {ω : Ω[F⁄K]} {a : K} (h : v.HasSimpleResidue ω a) :
    v.HasSimplePoleAt ω :=
  h.elim fun f hf => ⟨f, hf.2.mem, hf.1⟩

variable (v) in
theorem isRegularAt_zero : v.IsRegularAt (0 : Ω[F⁄K]) :=
  (v.mem_regularFormImage _).mp (zero_mem _)

theorem IsRegularAt.add {ω η : Ω[F⁄K]} (hω : v.IsRegularAt ω) (hη : v.IsRegularAt η) :
    v.IsRegularAt (ω + η) :=
  (v.mem_regularFormImage _).mp (v.regularFormImage.add_mem
    ((v.mem_regularFormImage _).mpr hω) ((v.mem_regularFormImage _).mpr hη))

theorem IsRegularAt.smul (c : K) {ω : Ω[F⁄K]} (hω : v.IsRegularAt ω) : v.IsRegularAt (c • ω) :=
  (v.mem_regularFormImage _).mp (v.regularFormImage.smul_mem c ((v.mem_regularFormImage _).mpr hω))

variable (v) in
theorem hasSimplePoleAt_zero : v.HasSimplePoleAt (0 : Ω[F⁄K]) := v.simplePoleDifferentials.zero_mem

theorem HasSimplePoleAt.add {ω η : Ω[F⁄K]} (hω : v.HasSimplePoleAt ω) (hη : v.HasSimplePoleAt η) :
    v.HasSimplePoleAt (ω + η) :=
  v.simplePoleDifferentials.add_mem hω hη

theorem HasSimplePoleAt.smul (c : K) {ω : Ω[F⁄K]} (hω : v.HasSimplePoleAt ω) :
    v.HasSimplePoleAt (c • ω) :=
  v.simplePoleDifferentials.smul_mem c hω

theorem hasSimpleResidue_zero_of_mem {f : F} (hf : f ∈ v.toValuationSubring) :
    v.HasSimpleResidue (f • v.dCoord) 0 := by
  refine ⟨f, rfl, (v.hasValue_iff_vanishesAt_sub _ 0).mpr ?_⟩
  rw [map_zero, sub_zero, v.vanishesAt_iff]
  rcases eq_or_ne f 0 with rfl | ne
  · exact .inl (mul_zero _)
  · exact .inr (by
      rw [v.ord_mul v.uniformizer_ne_zero ne, v.ord_uniformizer]
      exact add_pos_of_pos_of_nonneg zero_lt_one (v.ord_nonneg_of_mem hf))

/-- The local module allowing a single pole is a free copy of the
valuation ring, provided the coordinate differential does not vanish. -/
def simplePoleFrame (v : Place K F) (hcoord : v.dCoord ≠ 0) :
    v.toValuationSubring ≃ₗ[K] v.simplePoleDifferentials := by
  let c := (LinearMap.mulLeft K v.uniformizer⁻¹).comp
    (IsScalarTower.toAlgHom K v.toValuationSubring F).toLinearMap
  let j := ((LinearMap.id : F →ₗ[F] F).smulRight v.dCoord).restrictScalars K
  let m := (j.comp c).codRestrict v.simplePoleDifferentials (fun a =>
    ⟨v.uniformizer⁻¹ * (a : F), by
      rw [mul_inv_cancel_left₀ v.uniformizer_ne_zero]
      exact a.property, rfl⟩)
  apply LinearEquiv.ofBijective m
  constructor
  · intro a b eq
    have h : (v.uniformizer⁻¹ * (a : F)) • v.dCoord =
        (v.uniformizer⁻¹ * (b : F)) • v.dCoord := congrArg Subtype.val eq
    exact Subtype.ext (mul_left_cancel₀ (inv_ne_zero v.uniformizer_ne_zero)
      (smul_left_injective F hcoord h))
  · intro ω
    obtain ⟨f, hf, eq⟩ := ω.property
    refine ⟨⟨v.uniformizer * f, hf⟩, Subtype.ext ?_⟩
    change (v.uniformizer⁻¹ * (v.uniformizer * f)) • v.dCoord = _
    rw [inv_mul_cancel_left₀ v.uniformizer_ne_zero, ← eq]

/-- Integral coefficient after clearing a possible simple pole. -/
def simplePoleIntegralCoefficient (v : Place K F) (hcoord : v.dCoord ≠ 0) :
    simplePoleDifferentials v →ₗ[K] v.toValuationSubring :=
  (v.simplePoleFrame hcoord).symm.toLinearMap

/-- Residue of a form with at most a simple pole. -/
def simplePoleResidue (v : Place K F) (hcoord : v.dCoord ≠ 0) :
    simplePoleDifferentials v →ₗ[K] v.ResidueField :=
  (IsScalarTower.toAlgHom K v.toValuationSubring v.ResidueField).toLinearMap ∘ₗ
    v.simplePoleIntegralCoefficient hcoord

theorem simplePoleResidue_eq (v : Place K F) (hcoord : v.dCoord ≠ 0)
    (ω : simplePoleDifferentials v) {f : F}
    (hω : (ω : Ω[F⁄K]) = f • v.dCoord) (hf : v.uniformizer * f ∈ v.toValuationSubring) :
    simplePoleResidue v hcoord ω =
      IsLocalRing.residue v.toValuationSubring ⟨v.uniformizer * f, hf⟩ := by
  change algebraMap v.toValuationSubring (IsLocalRing.ResidueField v.toValuationSubring)
    ((v.simplePoleFrame hcoord).symm ω) = _
  rw [IsLocalRing.ResidueField.algebraMap_eq]
  apply congrArg (IsLocalRing.residue v.toValuationSubring)
  apply (v.simplePoleFrame hcoord).symm_apply_eq.mpr
  apply Subtype.ext
  change (ω : Ω[F⁄K]) = (v.uniformizer⁻¹ * (v.uniformizer * f)) • v.dCoord
  rw [inv_mul_cancel_left₀ v.uniformizer_ne_zero, hω]

theorem simplePoleResidue_eq_algebraMap_iff (v : Place K F) (hcoord : v.dCoord ≠ 0)
    (ω : simplePoleDifferentials v) (a : K) :
    simplePoleResidue v hcoord ω = algebraMap K v.ResidueField a ↔
      v.HasSimpleResidue ω a := by
  obtain ⟨f, hf, eq⟩ := ω.property
  rw [v.simplePoleResidue_eq hcoord ω eq hf]
  refine ⟨fun h => ⟨f, eq, hf, h⟩, ?_⟩
  rintro ⟨g, eg, _, residue⟩
  have e : g = f := smul_left_injective F hcoord (eg.symm.trans eq)
  subst g
  exact residue

end Place

variable (K F)

open scoped Classical in
/-- Differentials with simple poles allowed along the specified set. -/
def polarDifferentials (S : Set (Place K F)) : Submodule K Ω[F⁄K] :=
  (⨅ v : Place K F, if v ∈ S then v.simplePoleDifferentials else v.regularFormImage).copy
    {ω | ∀ v : Place K F, (v ∉ S → v.IsRegularAt ω) ∧ (v ∈ S → v.HasSimplePoleAt ω)}
    (by
      ext ω
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_iInf]
      apply forall_congr'
      intro v
      by_cases hv : v ∈ S
      · simp only [hv, ite_true, not_true_eq_false, false_implies, true_implies, true_and] ;
          exact Iff.rfl
      · simp only [hv, ite_false, not_false_eq_true, false_implies, true_implies, and_true]
        exact (v.mem_regularFormImage ω).symm)

variable {K F}

theorem mem_polarDifferentials_iff {S : Set (Place K F)} {ω : Ω[F⁄K]} :
    ω ∈ polarDifferentials K F S ↔
      ∀ v : Place K F, (v ∉ S → v.IsRegularAt ω) ∧ (v ∈ S → v.HasSimplePoleAt ω) := Iff.rfl

theorem hasSimplePoleAt_of_mem_polarDifferentials {S : Set (Place K F)} {ω : Ω[F⁄K]}
    (h : ω ∈ polarDifferentials K F S) (v : Place K F) : v.HasSimplePoleAt ω :=
  (Classical.em (v ∈ S)).elim (h v).2 (fun outside => ((h v).1 outside).hasSimplePoleAt)

theorem polarDifferentials_mono {S T : Set (Place K F)} (h : S ⊆ T) :
    polarDifferentials K F S ≤ polarDifferentials K F T := by
  intro ω hw v
  exact ⟨fun outside => (hw v).1 (fun hv => outside (h hv)),
    fun _ => hasSimplePoleAt_of_mem_polarDifferentials hw v⟩

theorem polarDifferentials_empty : polarDifferentials K F ∅ = regularDifferentials K F := by
  ext ω
  simp only [mem_polarDifferentials_iff, Set.notMem_empty, not_false_eq_true,
    true_implies, false_implies, and_true, mem_regularDifferentials_iff] ; exact Iff.rfl

theorem regularDifferentials_le_polarDifferentials (S : Set (Place K F)) :
    regularDifferentials K F ≤ polarDifferentials K F S := by
  rw [← polarDifferentials_empty]
  exact polarDifferentials_mono (Set.empty_subset S)

section Glued

variable (K F)

/-- Residue map on polar differentials. -/
def polarSimpleResidue (S : Set (Place K F)) (v : Place K F) (hcoord : v.dCoord ≠ 0) :
    polarDifferentials K F S →ₗ[K] v.ResidueField :=
  (v.simplePoleResidue hcoord).comp
    (Submodule.inclusion (fun _ h => hasSimplePoleAt_of_mem_polarDifferentials h v))

/-- Residue identifications and local parameters for matched places. -/
structure PolarGluingData (S : Set (Place K F × Place K F)) where
  /-- Identification of residue fields in each pair. -/
  residueEquiv (s : S) : s.val.1.ResidueField ≃ₐ[K] s.val.2.ResidueField
  /-- Nonvanishing coordinate differential on the first branch. -/
  fst_dCoord_ne_zero (s : S) : s.val.1.dCoord ≠ 0
  /-- Nonvanishing coordinate differential on the second branch. -/
  snd_dCoord_ne_zero (s : S) : s.val.2.dCoord ≠ 0

/-- Gluing data for no matched pairs. -/
def PolarGluingData.empty : PolarGluingData K F ∅ :=
  ⟨fun s => False.elim s.property, fun s => False.elim s.property, fun s => False.elim s.property⟩

/-- Sum of residues in the second residue field of each pair. -/
def polarPairResidueSum (S : Set (Place K F × Place K F)) (glue : PolarGluingData K F S) :
    (polarDifferentials K F (Prod.fst '' S) × polarDifferentials K F (Prod.snd '' S)) →ₗ[K]
      (∀ s : S, s.val.2.ResidueField) :=
  LinearMap.pi fun s =>
    ((glue.residueEquiv s).toLinearMap.comp
      (polarSimpleResidue K F (Prod.fst '' S) s.val.1 (glue.fst_dCoord_ne_zero s))).coprod
      (polarSimpleResidue K F (Prod.snd '' S) s.val.2 (glue.snd_dCoord_ne_zero s))

/-- Residues cancel at every matched pair. -/
def IsGluedPolarPair (S : Set (Place K F × Place K F)) (glue : PolarGluingData K F S)
    (ω : Ω[F⁄K] × Ω[F⁄K]) : Prop :=
  ∃ (x : ω.1 ∈ polarDifferentials K F (Prod.fst '' S))
    (y : ω.2 ∈ polarDifferentials K F (Prod.snd '' S)),
    (⟨ω.1, x⟩, ⟨ω.2, y⟩) ∈ LinearMap.ker (polarPairResidueSum K F S glue)

/-- Space of pairs satisfying the residue gluing condition. -/
def gluedPolarDifferentials (S : Set (Place K F × Place K F))
    (glue : PolarGluingData K F S) : Submodule K (Ω[F⁄K] × Ω[F⁄K]) :=
  let left := polarDifferentials K F (Prod.fst '' S)
  let right := polarDifferentials K F (Prod.snd '' S)
  LinearMap.range ((left.subtype.prodMap right.subtype).domRestrict
    (LinearMap.ker (polarPairResidueSum K F S glue)))

variable {K F}

theorem mem_gluedPolarDifferentials_iff {S : Set (Place K F × Place K F)}
    (glue : PolarGluingData K F S) {ω : Ω[F⁄K] × Ω[F⁄K]} :
    ω ∈ gluedPolarDifferentials K F S glue ↔ IsGluedPolarPair K F S glue ω := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.val.1.property, p.val.2.property, p.property⟩
  · rintro ⟨hx, hy, kernel⟩
    exact ⟨⟨(⟨_, hx⟩, ⟨_, hy⟩), kernel⟩, rfl⟩

theorem mem_gluedPolarDifferentials_of_isGluedPolarPair {S : Set (Place K F × Place K F)}
    {glue : PolarGluingData K F S} {ω : Ω[F⁄K] × Ω[F⁄K]}
    (h : IsGluedPolarPair K F S glue ω) : ω ∈ gluedPolarDifferentials K F S glue :=
  (mem_gluedPolarDifferentials_iff glue).mpr h

theorem gluedPolarDifferentials_eq_span (S : Set (Place K F × Place K F))
    (glue : PolarGluingData K F S) :
    gluedPolarDifferentials K F S glue =
      Submodule.span K {ω | IsGluedPolarPair K F S glue ω} := by
  have carrier : {ω | IsGluedPolarPair K F S glue ω} =
      (gluedPolarDifferentials K F S glue : Set (Ω[F⁄K] × Ω[F⁄K])) :=
    Set.ext fun _ => (mem_gluedPolarDifferentials_iff glue).symm
  rw [carrier, Submodule.span_eq]

theorem gluedPolarDifferentials_le_prod (S : Set (Place K F × Place K F))
    (glue : PolarGluingData K F S) :
    gluedPolarDifferentials K F S glue ≤
      (polarDifferentials K F (Prod.fst '' S)).prod (polarDifferentials K F (Prod.snd '' S)) := by
  rintro _ ⟨p, rfl⟩
  exact ⟨p.val.1.property, p.val.2.property⟩

theorem polarSimpleResidue_constant {T : Set (Place K F)} {v : Place K F}
    (nz : v.dCoord ≠ 0) {ω : Ω[F⁄K]} (mem : ω ∈ polarDifferentials K F T)
    {a : K} (val : v.HasSimpleResidue ω a) :
    polarSimpleResidue K F T v nz ⟨ω, mem⟩ = algebraMap K v.ResidueField a :=
  (v.simplePoleResidue_eq_algebraMap_iff nz
    ⟨ω, hasSimplePoleAt_of_mem_polarDifferentials mem v⟩ a).mpr val

theorem IsGluedPolarPair.base_residue_add_eq_zero
    {S : Set (Place K F × Place K F)} {glue : PolarGluingData K F S}
    {ω : Ω[F⁄K] × Ω[F⁄K]} (h : IsGluedPolarPair K F S glue ω) (s : S)
    (a b : K) (ha : s.val.1.HasSimpleResidue ω.1 a)
    (hb : s.val.2.HasSimpleResidue ω.2 b) : a + b = 0 := by
  obtain ⟨hx, hy, ker⟩ := h
  have eq := congrFun (LinearMap.mem_ker.mp ker) s
  change glue.residueEquiv s
      (polarSimpleResidue K F (Prod.fst '' S) s.val.1 (glue.fst_dCoord_ne_zero s) ⟨ω.1, hx⟩) +
    polarSimpleResidue K F (Prod.snd '' S) s.val.2 (glue.snd_dCoord_ne_zero s) ⟨ω.2, hy⟩ = 0 at eq
  rw [polarSimpleResidue_constant _ hx ha, polarSimpleResidue_constant _ hy hb,
    AlgEquiv.commutes, ← map_add] at eq
  exact (algebraMap K s.val.2.ResidueField).injective (eq.trans (map_zero _).symm)

variable (K F) in
/-- Projection onto the first polar differential. -/
def gluedPolarDifferentials.fst (S : Set (Place K F × Place K F))
    (glue : PolarGluingData K F S) :
    gluedPolarDifferentials K F S glue →ₗ[K] polarDifferentials K F (Prod.fst '' S) :=
  ((LinearMap.fst K _ _).comp (gluedPolarDifferentials K F S glue).subtype).codRestrict _
    fun p => (gluedPolarDifferentials_le_prod S glue p.property).1

variable (K F) in
/-- Projection onto the second polar differential. -/
def gluedPolarDifferentials.snd (S : Set (Place K F × Place K F))
    (glue : PolarGluingData K F S) :
    gluedPolarDifferentials K F S glue →ₗ[K] polarDifferentials K F (Prod.snd '' S) :=
  ((LinearMap.snd K _ _).comp (gluedPolarDifferentials K F S glue).subtype).codRestrict _
    fun p => (gluedPolarDifferentials_le_prod S glue p.property).2

@[simp]
theorem gluedPolarDifferentials.coe_fst_apply (S : Set (Place K F × Place K F))
    (glue : PolarGluingData K F S) (ω : gluedPolarDifferentials K F S glue) :
    (gluedPolarDifferentials.fst K F S glue ω : Ω[F⁄K]) = (ω : Ω[F⁄K] × Ω[F⁄K]).1 := rfl

@[simp]
theorem gluedPolarDifferentials.coe_snd_apply (S : Set (Place K F × Place K F))
    (glue : PolarGluingData K F S) (ω : gluedPolarDifferentials K F S glue) :
    (gluedPolarDifferentials.snd K F S glue ω : Ω[F⁄K]) = (ω : Ω[F⁄K] × Ω[F⁄K]).2 := rfl

theorem prod_regularDifferentials_le_gluedPolarDifferentials_empty :
    (regularDifferentials K F).prod (regularDifferentials K F) ≤
      gluedPolarDifferentials K F ∅ (PolarGluingData.empty K F) := by
  rintro ω ⟨x, y⟩
  refine mem_gluedPolarDifferentials_of_isGluedPolarPair
    ⟨regularDifferentials_le_polarDifferentials _ x,
      regularDifferentials_le_polarDifferentials _ y, LinearMap.mem_ker.mpr ?_⟩
  exact funext fun s => False.elim s.property

end Glued

end AlgebraicCurve

end
