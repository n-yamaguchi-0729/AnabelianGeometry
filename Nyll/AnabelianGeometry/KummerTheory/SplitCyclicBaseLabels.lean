module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.CyclicCoverProjectiveLabels
public import Nyll.AnabelianGeometry.KummerTheory.NamedCyclicCoverFiniteLabels
public import Nyll.JacobianVarieties.Kummer.NormalizedCyclicKummerUnit
public import Nyll.AnabelianGeometry.KummerTheory.RationalCyclicRamification
public import Nyll.AnabelianGeometry.ProjectiveLine.ActualSquareRootValueRatio
public import Nyll.AlgebraicCurves.Models.Rational.PuncturedProjectiveLineFunctionFields
public import Nyll.AlgebraicCurves.Models.Rational.RationalConfigurationChosenPlaceLiteral

/-! # The actual finite and infinite places of the normalized split base -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ProjSpace
open AlgebraicCurve
open AlgebraicCurve.RationalFunctionField AnabelianGeometry.ProjectiveLine
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

attribute [local instance] Classical.propDecidable Classical.decEq
  MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra

/-- The normalized affine label is the actual geometric evaluation place. -/
theorem rationalConfiguration_boundaryPlace_of_affineLabel
    (k κ : Type) [Field k] [Field κ] [Algebra k κ]
    (s : Finset (Projectivization k (k × k))) (a : s) (r : k)
    (ha : a.val = affinePoint r) :
    (rationalConfigurationBoundaryPlace k κ s a).val = placeOfPoint κ (algebraMap k κ r) := by
  obtain ⟨h₂, hr⟩ := cyclicLabel_rep_of_affinePoint a.val r ha
  let v := extendedPunctureCoordinates k κ a.val
  have hv := extendedPunctureCoordinates_ne_zero k κ a.val
  have hv₂ : v.2 ≠ 0 := (map_ne_zero (algebraMap k κ)).mpr h₂
  change literalRationalPuncturePlace κ v hv = _
  rw [literalRationalPuncturePlace_eq_placeOfPoint κ v hv hv₂]
  change placeOfPoint κ (algebraMap k κ a.val.rep.1 / algebraMap k κ a.val.rep.2) = _
  rw [← map_div₀, hr]

/-- The normalized infinite label gives the original geometric infinite place. -/
theorem rationalConfiguration_boundaryPlace_of_infinityLabel
    (k κ : Type) [Field k] [Field κ] [Algebra k κ]
    (s : Finset (Projectivization k (k × k))) (a : s) (ha : a.val = infinityPoint) :
    (rationalConfigurationBoundaryPlace k κ s a).val = placeInfty κ := by
  let v := extendedPunctureCoordinates k κ a.val
  have hv := extendedPunctureCoordinates_ne_zero k κ a.val
  have h₂ := cyclicLabel_rep_of_infinityPoint a.val ha
  change literalRationalPuncturePlace κ v hv = _
  apply literalRationalPuncturePlace_eq_placeInfty κ v hv
  change algebraMap k κ a.val.rep.2 = 0
  rw [h₂, map_zero]

/-- The native function-field reparametrization sends the literal affine
point to the place used by the marked geometric comparison. -/
theorem rationalConfiguration_reparametrizedBoundaryPlace_of_affineLabel
    (k L κ : Type) [Field k] [Field L] [Field κ] [Algebra k L] [Algebra L κ]
    [Algebra k κ] [IsScalarTower k L κ] [IsAlgClosed κ]
    (s : Finset (Projectivization k (k × k))) (a : s) (r : k)
    (ha : a.val = affinePoint r) :
    let M := projectiveLineRatFuncModel κ
    let j := rationalConfigurationBaseChangeChart k κ s
    let c := rationalConfigurationGeometricFieldAlgEquiv k κ s
    (M.reparametrizeFieldBoundaryEquiv c j (rationalConfigurationBoundaryPlace k κ s a)).val =
      Place.congrEquiv c.toRingEquiv c.commutes
        (placeOfPoint κ (algebraMap L κ (algebraMap k L r))) := by
  intro M j c
  change Place.congrEquiv c.toRingEquiv c.commutes
    (rationalConfigurationBoundaryPlace k κ s a).val = _
  rw [rationalConfiguration_boundaryPlace_of_affineLabel k κ s a r ha,
    ← IsScalarTower.algebraMap_apply k L κ]

/-- The actual arithmetic open has exactly its original named projective labels. -/
theorem rationalConfiguration_label_mem_iff
    {k : Type} [Field k] (s : Finset (Projectivization k (k × k)))
    (a : Projectivization k (k × k)) :
    a ∈ s ↔ projectiveRationalPoint a ∉ Set.range (rationalConfigurationOpen s).ι := by
  constructor
  · rintro ha ⟨x, hx⟩
    exact (mem_rationalConfigurationOpen_iff s x.val).mp x.property a ha hx
  · intro ha
    by_contra ha'
    let x := projectiveRationalPoint a
    have hx : x ∈ rationalConfigurationOpen s := (mem_rationalConfigurationOpen_iff s x).mpr
      (fun b hb h => ha' (projectiveRationalPoint_injective h ▸ hb))
    exact ha ⟨⟨x, hx⟩, rfl⟩

/-- With the literal three normalized labels, each remaining projective
point has its original cross ratio as its affine coordinate. -/
theorem rationalConfiguration_normalizedLabel_eq_affinePoint_crossRatio
    {k : Type} [Field k] (s : Finset (Projectivization k (k × k))) (a b c : s)
    (ha : a.val = affinePoint 0) (hb : b.val = infinityPoint) (hc : c.val = affinePoint 1)
    (d : s) (hd : d ≠ b) :
    d.val = affinePoint (crossRatio a.val b.val c.val d.val) := by
  rcases eq_infinityPoint_or_exists_affinePoint d.val with hInf | ⟨r, hFin⟩
  · exact (hd (Subtype.ext (hInf.trans hb.symm))).elim
  · have h : crossRatio a.val b.val c.val d.val = r := by
      rw [ha, hb, hc, hFin, crossRatio_standard_root_coordinate, div_one]
    exact hFin.trans (congrArg affinePoint h.symm)

/-- The normalized arithmetic labels present the finite evaluations and
the single infinite pole of the literal power coordinate. -/
theorem rationalConfiguration_arithmeticCyclicBaseLabels
    {k : Type} [Field k] (s : Finset (Projectivization k (k × k))) (b : s)
    (r : {a : s // a ≠ b} → k)
    (hb : b.val = infinityPoint) (hr : ∀ i, i.val.val = affinePoint (r i)) :
    let j := (rationalConfigurationOpen s).ι
    let S := (projectiveLineRatFuncModel k).openBoundaryPlaces j
    placeInfty k ∈ S ∧
      (∀ x : k, placeOfPoint k x ∈ S ↔ ∃ i, x = r i) ∧
      ∀ V : S, V.val.ord (RatFunc.X : RatFunc k) < 0 ∨
        ∃ i, V.val.HasValue (RatFunc.X : RatFunc k) (r i) := by
  intro j S
  have hInf : placeInfty k ∈ S := (namedOpenInfinityProjectiveLabel_mem_iff j s
    (rationalConfiguration_label_mem_iff s)).mp (hb ▸ b.property)
  have hFin (x : k) : placeOfPoint k x ∈ S ↔ ∃ i, x = r i := by
    rw [← namedOpenAffineProjectiveLabel_mem_iff j s (rationalConfiguration_label_mem_iff s)]
    constructor
    · intro hx
      let a : s := ⟨affinePoint x, hx⟩
      have hab : a ≠ b := fun h => affinePoint_ne_infinityPoint x
        ((congrArg Subtype.val h).trans hb)
      exact ⟨⟨a, hab⟩, affinePoint_injective (hr ⟨a, hab⟩)⟩
    · rintro ⟨i, rfl⟩
      exact hr i ▸ i.val.property
  refine ⟨hInf, hFin, ?_⟩
  intro V
  let M := projectiveLineRatFuncModel k
  let x := M.placeEquiv.symm V.val
  have hx : x.val ∉ rationalConfigurationOpen s := fun hx => V.property ⟨⟨x.val, hx⟩, rfl⟩
  obtain ⟨a, ha, he⟩ : ∃ a ∈ s, x.val = projectiveRationalPoint a := by
    by_contra! h
    exact hx ((mem_rationalConfigurationOpen_iff s x.val).mpr h)
  have hPlace : V.val =
      if a.rep.2 = 0 then placeInfty k else placeOfPoint k (a.rep.1 / a.rep.2) := by
    have hx' : x = ⟨projectiveRationalPoint a,
        isClosed_singleton_rationalPuncturePoint a.rep a.rep_ne_zero⟩ := Subtype.ext he
    calc
      V.val = M.placeEquiv x := (M.placeEquiv.apply_symm_apply V.val).symm
      _ = _ := by
        rw [hx', M.placeEquiv_apply]
        exact projectiveLineRatFuncModel_placeOfPoint_projectiveRationalPoint k a
  obtain h | ⟨a', h⟩ := eq_infinityPoint_or_exists_affinePoint a
  · left
    have h₂ := cyclicLabel_rep_of_infinityPoint a h
    simp only [hPlace, h₂, ↓reduceIte, ord_placeInfty_X]
    norm_num
  · right
    obtain ⟨h₂, hcoord⟩ := cyclicLabel_rep_of_affinePoint a a' h
    have hV : V.val = placeOfPoint k a' := by
      simp only [hPlace, h₂, ↓reduceIte, hcoord]
    have ha' : placeOfPoint k a' ∈ S := hV ▸ V.property
    obtain ⟨i, hi⟩ := (hFin a').mp ha'
    exact ⟨i, by rw [hV, ← hi]; exact ratFunc_placeOfPoint_hasValue_X a'⟩

/-- The infinite point of the original cover is above the actual infinite base cusp. -/
theorem namedCyclicCover_infinity_mem
    {k : Type} [Field k] {U : Scheme} (j : U ⟶ (projectiveLineRatFuncModel k).C)
    [IsOpenImmersion j] (p : (projectiveLineRatFuncModel k).C ⟶ (projectiveLineRatFuncModel k).C)
    (n : ℕ+) (t : Finset (Projectivization k (k × k)))
    (ht : ∀ x, x ∈ t ↔ projectiveRationalPoint x ∉ Set.range (pullback.fst p j))
    (hplaces : ∀ y : closedPoints (projectiveLineRatFuncModel k).C,
      ∃ hy : p.base y.val ∈ closedPoints (projectiveLineRatFuncModel k).C,
        (projectiveLineRatFuncModel k).placeOfPoint ⟨p.base y.val, hy⟩ =
          ((projectiveLineRatFuncModel k).placeOfPoint y).restrictAlong
            (ratFuncPowerHom k n n.pos) (ratFuncPowerHom_isIntegral k n n.pos))
    (hInf : placeInfty k ∈ (projectiveLineRatFuncModel k).openBoundaryPlaces j) :
    (infinityPoint : Projectivization k (k × k)) ∈ t := by
  rw [namedOpenInfinityProjectiveLabel_mem_iff (pullback.fst p j) t ht,
    CurveModel.openBoundaryPlaces_pullback_iff_restrictAlong
      (projectiveLineRatFuncModel k) (projectiveLineRatFuncModel k) p
      (ratFuncPowerHom k n n.pos) (ratFuncPowerHom_isIntegral k n n.pos) hplaces j,
    ratFuncPower_restrict_placeInfty]
  exact hInf

/-- The actual normalized arithmetic base supplies the literal Kummer unit
with zero and pole at the two specified original labels. -/
theorem exists_rationalConfiguration_normalizedCyclicUnit
    {k : Type} [Field k] (s : Finset (Projectivization k (k × k))) (a b : s)
    (ha : a.val = affinePoint 0) (hb : b.val = infinityPoint) (n : ℕ+) :
    ∃ w : Pic0.openKummerUnits k (RatFunc k)
      ((projectiveLineRatFuncModel k).openBoundaryPlaces (rationalConfigurationOpen s).ι) n,
        (w.val : RatFunc k) = RatFunc.X := by
  let j := (rationalConfigurationOpen s).ι
  let S := (projectiveLineRatFuncModel k).openBoundaryPlaces j
  have h₀ : placeOfPoint k 0 ∈ S := (namedOpenAffineProjectiveLabel_mem_iff j s
    (rationalConfiguration_label_mem_iff s) 0).mp (ha ▸ a.property)
  have hInf : placeInfty k ∈ S := (namedOpenInfinityProjectiveLabel_mem_iff j s
    (rationalConfiguration_label_mem_iff s)).mp (hb ▸ b.property)
  exact ⟨normalizedCyclicKummerUnit n S h₀ hInf, rfl⟩

end AnabelianGeometry.KummerTheory
