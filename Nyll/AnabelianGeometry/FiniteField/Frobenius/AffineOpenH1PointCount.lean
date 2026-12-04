/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Inertia.OpenBoundaryTracePresentation
public import Nyll.AnabelianGeometry.FiniteField.Frobenius.OpenH1PointCount
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Nyll.EtaleCohomology.Frobenius.ScalarPowerQuotient

/-!
# Original affine rational-point counts from equivariant open H¹

The same open-H¹ equivalence preserves the proper scalar-power core and its
quotient operator. The first boundary trace therefore preserves the number
of original rational omitted points, including when other omitted points
are nonrational. Subtraction from the proper count gives the rational-point
count of the original affine open itself.
-/

@[expose] public section

universe uGeom uField₁ uField₂

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EtaleCohomology.Classical NeronModelInfra

namespace AnabelianGeometry.FiniteField

private def rationalOpenPointEquiv
    {k : Type uGeom} [Field k] {U C : Scheme.{uGeom}}
    (fU : U ⟶ Spec (.of k)) (c : C ⟶ Spec (.of k))
    (i : U ⟶ C) [IsOpenImmersion i] (hi : i ≫ c = fU) :
    SchemeHomOver (𝟙 (Spec (.of k))) fU ≃
      {y : SchemeHomOver (𝟙 (Spec (.of k))) c //
        y.val (IsLocalRing.closedPoint k) ∈ Set.range i} where
  toFun x := ⟨⟨x.val ≫ i, by rw [Category.assoc, hi, x.property]⟩,
    ⟨x.val (IsLocalRing.closedPoint k), rfl⟩⟩
  invFun y := by
    have hr : Set.range y.val.val ⊆ Set.range i := by
      rintro _ ⟨z, rfl⟩
      have hz : z = IsLocalRing.closedPoint k := Subsingleton.elim _ _
      rw [hz]
      exact y.property
    let l := IsOpenImmersion.lift i y.val.val hr
    refine ⟨l, ?_⟩
    rw [← hi, ← Category.assoc, IsOpenImmersion.lift_fac, y.val.property]
  left_inv x := by
    apply Subtype.ext
    apply (cancel_mono i).1
    exact IsOpenImmersion.lift_fac i (x.val ≫ i) _
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    exact IsOpenImmersion.lift_fac i y.val.val _

/-- The original rational points partition into points of the original open
and rational omitted points. -/
theorem rationalPointCount_open_add_boundary
    {k : Type uGeom} [Field k] {U C : Scheme.{uGeom}}
    (fU : U ⟶ Spec (.of k)) (c : C ⟶ Spec (.of k))
    (i : U ⟶ C) [IsOpenImmersion i] (hi : i ≫ c = fU)
    [Finite (SchemeHomOver (𝟙 (Spec (.of k))) c)] :
    Nat.card (SchemeHomOver (𝟙 (Spec (.of k))) fU) +
        Nat.card {y : SchemeHomOver (𝟙 (Spec (.of k))) c //
          y.val (IsLocalRing.closedPoint k) ∉ Set.range i} =
      Nat.card (SchemeHomOver (𝟙 (Spec (.of k))) c) := by
  classical
  let E := rationalOpenPointEquiv fU c i hi
  have h := Nat.card_congr (Equiv.sumCompl
    (fun y : SchemeHomOver (𝟙 (Spec (.of k))) c =>
      y.val (IsLocalRing.closedPoint k) ∈ Set.range i))
  rw [Nat.card_sum, ← Nat.card_congr E] at h
  exact h

variable (k L : Type uGeom) [Field k] [Fintype k] [Field L] [IsAlgClosed L]
  [Algebra k L] [Algebra.IsAlgebraic k L]
  {UX UY CX CY : Scheme.{uGeom}} [IsAffine UX] [IsAffine UY]
  [UX.Over (Spec (.of k))] [UY.Over (Spec (.of k))]
  [CX.Over (Spec (.of k))] [CY.Over (Spec (.of k))]
  [IsProper (CX ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (CX ↘ Spec (.of k))]
  [GeometricallyIntegral (CX ↘ Spec (.of k))]
  [IsProper (CY ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (CY ↘ Spec (.of k))]
  [GeometricallyIntegral (CY ↘ Spec (.of k))]
  [ConnectedSpace ↑(pullback (Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (UX ↘ Spec (.of k)))]
  [ConnectedSpace ↑(pullback (Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (UY ↘ Spec (.of k)))]

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k L))
local notation "fX" => (UX ↘ Spec (CommRingCat.of k))
local notation "fY" => (UY ↘ Spec (CommRingCat.of k))
local notation "cX" => (CX ↘ Spec (CommRingCat.of k))
local notation "cY" => (CY ↘ Spec (CommRingCat.of k))

/-- The original affine-open rational-point counts are preserved by an
equivariant equivalence of the actual open H¹ spaces. All boundary and proper
comparisons are derived from this same equivalence. -/
theorem affineOpen_rationalPointCount_eq_of_equivariant
    (iX : UX ⟶ CX) (iY : UY ⟶ CY) [IsOpenImmersion iX] [IsOpenImmersion iY]
    (hiX : iX ≫ cX = fX) (hiY : iY ≫ cY = fY)
    (p : ℕ+) [Fact (p : ℕ).Prime] (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)
    (E : rationalEllAdicCohomology (p : ℕ) (pullback fY b) 1 ≃ₗ[ℚ_[p]]
      rationalEllAdicCohomology (p : ℕ) (pullback fX b) 1)
    (hE : ∀ a, E (rationalEllAdicFrobenius (p : ℕ) k L UY 1 a) =
      rationalEllAdicFrobenius (p : ℕ) k L UX 1 (E a)) :
    Nat.card (SchemeHomOver (𝟙 (Spec (.of k))) fX) =
      Nat.card (SchemeHomOver (𝟙 (Spec (.of k))) fY) := by
  have hpk : IsUnit ((p : ℕ) : k) :=
    isUnit_iff_ne_zero.mpr (CharP.cast_ne_zero_of_ne_of_prime k (Fact.out : (p : ℕ).Prime)
      hpq.symm)
  have hpL : IsUnit ((p : ℕ) : L) := by
    simpa only [map_natCast] using hpk.map (algebraMap k L)
  have : IsAffine (pullback b fX) := isAffine_of_isAffineHom (pullback.snd b fX)
  have : IsAffine (pullback b fY) := isAffine_of_isAffineHom (pullback.snd b fY)
  have hproper := rationalPointCount_eq_of_openH1_equivariant k L
    iX iY hiX hiY p q hpq E hE
  have hboundary := LinearMap.trace_scalarPowerQuotient_eq_of_equivariant
    (rationalEllAdicFrobenius (p : ℕ) k L UY 1)
    (rationalEllAdicFrobenius (p : ℕ) k L UX 1) E hE (Fintype.card k : ℚ_[p])
  rw [affineOpen_boundaryScalarPowerTrace k L iY hiY p hpL,
    affineOpen_boundaryScalarPowerTrace k L iX hiX p hpL] at hboundary
  have hq : (Fintype.card k : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcancel := mul_left_cancel₀ hq hboundary
  have hcast := congrArg (fun t : ℚ_[p] => t + 1) hcancel
  simp only [sub_add_cancel] at hcast
  have hboundaryCard :
      Nat.card {y : SchemeHomOver (𝟙 (Spec (.of k))) cY //
        y.val (IsLocalRing.closedPoint k) ∉ Set.range iY} =
      Nat.card {y : SchemeHomOver (𝟙 (Spec (.of k))) cX //
        y.val (IsLocalRing.closedPoint k) ∉ Set.range iX} :=
    Nat.cast_injective (R := ℚ_[p]) hcast
  have : CompactSpace CX := QuasiCompact.compactSpace_of_compactSpace cX
  have : CompactSpace CY := QuasiCompact.compactSpace_of_compactSpace cY
  have : Finite (SchemeHomOver (𝟙 (Spec (.of k))) cX) := finite_rationalPoints k CX cX
  have : Finite (SchemeHomOver (𝟙 (Spec (.of k))) cY) := finite_rationalPoints k CY cY
  have hpartX := rationalPointCount_open_add_boundary fX cX iX hiX
  have hpartY := rationalPointCount_open_add_boundary fY cY iY hiY
  rw [hboundaryCard] at hpartY
  exact Nat.add_right_cancel (hpartX.trans (hproper.trans hpartY.symm))

/-- Actual affine-open rational-point existence is preserved by the same
equivariant open-H¹ comparison, with finiteness supplied by the geometry. -/
theorem affineOpen_nonempty_rationalPoints_iff_of_equivariant
    (iX : UX ⟶ CX) (iY : UY ⟶ CY) [IsOpenImmersion iX] [IsOpenImmersion iY]
    (hiX : iX ≫ cX = fX) (hiY : iY ≫ cY = fY)
    (p : ℕ+) [Fact (p : ℕ).Prime] (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)
    (E : rationalEllAdicCohomology (p : ℕ) (pullback fY b) 1 ≃ₗ[ℚ_[p]]
      rationalEllAdicCohomology (p : ℕ) (pullback fX b) 1)
    (hE : ∀ a, E (rationalEllAdicFrobenius (p : ℕ) k L UY 1 a) =
      rationalEllAdicFrobenius (p : ℕ) k L UX 1 (E a)) :
    Nonempty (SchemeHomOver (𝟙 (Spec (.of k))) fX) ↔
      Nonempty (SchemeHomOver (𝟙 (Spec (.of k))) fY) := by
  have hcard := affineOpen_rationalPointCount_eq_of_equivariant k L
    iX iY hiX hiY p q hpq E hE
  have : LocallyOfFiniteType fX := by rw [← hiX]; infer_instance
  have : LocallyOfFiniteType fY := by rw [← hiY]; infer_instance
  have : Finite (SchemeHomOver (𝟙 (Spec (.of k))) fX) := finite_rationalPoints k UX fX
  have : Finite (SchemeHomOver (𝟙 (Spec (.of k))) fY) := finite_rationalPoints k UY fY
  have hX : Nonempty (SchemeHomOver (𝟙 (Spec (.of k))) fX) ↔
      0 < Nat.card (SchemeHomOver (𝟙 (Spec (.of k))) fX) :=
    ⟨fun h => Nat.card_pos_iff.mpr ⟨h, inferInstance⟩, fun h => (Nat.card_pos_iff.mp h).1⟩
  have hY : Nonempty (SchemeHomOver (𝟙 (Spec (.of k))) fY) ↔
      0 < Nat.card (SchemeHomOver (𝟙 (Spec (.of k))) fY) :=
    ⟨fun h => Nat.card_pos_iff.mpr ⟨h, inferInstance⟩, fun h => (Nat.card_pos_iff.mp h).1⟩
  rw [hX, hY, hcard]

end AnabelianGeometry.FiniteField
