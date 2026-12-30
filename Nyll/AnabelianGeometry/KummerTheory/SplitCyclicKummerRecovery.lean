module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.CyclicKummerProjectiveRecovery
public import Nyll.AnabelianGeometry.KummerTheory.CyclotomicCorrectedKummerComparison
public import Nyll.AnabelianGeometry.WeightFiltration.SharedKummerArithmeticLabel
public import Nyll.AnabelianGeometry.WeightFiltration.SplitAffineComplementKummerComparison

/-! # Recovery from the actual marked first quotient of the split cyclic cover -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace AlgebraicCurve
open AnabelianGeometry.ProjectiveLine AnabelianGeometry.WeightFiltration
open EtaleFundamentalGroups.Inertia ProCGroups ProCGroups.ProC
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

attribute [local instance] Classical.propDecidable MvPolynomial.gradedAlgebra Polynomial.algebra
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

private theorem geomConjugator_of_cuspProjection
    {P Q G : Type*} [Group P] [Group Q] [Group G]
    (β : P →* Q) (q : Q →* G) (D : Subgroup P) (E : Subgroup Q)
    (hE : Function.Surjective (fun g : E => q g.val))
    (c : Q) (hc : D.map β = E.map (MulAut.conj c).toMonoidHom) :
    ∃ d : Q, q d = 1 ∧ D.map β = E.map (MulAut.conj d).toMonoidHom := by
  obtain ⟨x, hx⟩ := hE (q c)⁻¹
  change q x.val = (q c)⁻¹ at hx
  refine ⟨c * x.val, by rw [map_mul, hx, mul_inv_cancel], ?_⟩
  have hfix : E.map (MulAut.conj x.val).toMonoidHom = E :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (E.le_normalizer x.property)
  have hcomp : (MulAut.conj (c * x.val)).toMonoidHom =
      (MulAut.conj c).toMonoidHom.comp (MulAut.conj x.val).toMonoidHom := by
    ext y
    change (c * x.val) * y * (c * x.val)⁻¹ = c * (x.val * y * x.val⁻¹) * c⁻¹
    simp only [mul_inv_rev, mul_assoc]
  rw [hcomp, ← Subgroup.map_map, hfix]
  exact hc

/-- The original chart cusp comparison consists of one primary multiplier and
the matching decomposition conjugacies for the same marked first quotient. -/
def CyclicFirstBoundaryMarking
    (L κ : Type) [Field L] [CharZero L] [Field.FG L] [Field κ] [CharZero κ]
    [IsAlgClosed κ] [Algebra L κ] [IsAlgClosure L κ]
    (S T : Finset (Projectivization L (L × L))) (τY : S ≃ T)
    (τB : (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart L κ S) ≃
      (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart L κ T))
    (Ω₁ Ω₂ : Type) [Field Ω₁] [IsAlgClosed Ω₁] [Field Ω₂] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme L κ S).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme L κ T).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme L κ S).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme L κ T).functionField Ω₂]
    (p : ℕ) [Fact p.Prime]
    (β : rationalConfigurationArithmeticProPAbelianGroup L κ S Ω₁ p ≃ₜ*
      rationalConfigurationArithmeticProPAbelianGroup L κ T Ω₂ p)
    (hβ : ∀ g, rationalConfigurationArithmeticProPAbelianProjection L κ T Ω₂ p (β g) =
      rationalConfigurationArithmeticProPAbelianProjection L κ S Ω₁ p g)
    (e : Multiplicative ℤ_[p] ≃ₜ*
      ((primeToRootsSystem κ κ).inverseLimit ⧸
        proCResidualCore (FiniteGroupClass.pGroup p) (primeToRootsSystem κ κ).inverseLimit))
    (u : ℤ_[p]) : Prop :=
  SplitPrimaryBoundaryMultiplier L κ S T Ω₁ Ω₂ p β hβ τB e u ∧
  ∀ v : S, ∃ c : rationalConfigurationArithmeticProPAbelianGroup L κ T Ω₂ p,
    (rationalConfigurationProPAbelianDecomposition L κ S Ω₁ p v).map β.toMonoidHom =
      (rationalConfigurationProPAbelianDecomposition L κ T Ω₂ p (τY v)).map
        (MulAut.conj c).toMonoidHom

/-- Once the cyclic cover provides its actual marked first quotient, boundary
matching and deck labels, the original finite root fibers supply every
Kummer equality in projective recovery. Both cover charts use one closure
of their common rational coordinate field. A single scaling of the target
coordinate retains every complement value. -/
theorem rationalConfiguration_schemeIso_of_marked_cyclicKummer
    (k L κ : Type) [Field k] [Infinite k] [Field L] [CharZero L] [Algebra k L]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra L κ] [IsAlgClosure L κ]
    (s t : Finset (Projectivization k (k × k))) (τ : s ≃ t)
    (a b c₀ : s) (hab : a ≠ b) (h₀a : c₀ ≠ a) (h₀b : c₀ ≠ b)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (hm : 2 < p ^ n)
    (hfg : Field.FG L) [HasEnoughRootsOfUnity L (p ^ n)]
    (E : Finset L) (hE : ∀ z : L, z ^ (p ^ n) = 1 → z ∈ E)
    (h : E ↪ L) (u : ℤ_[p]ˣ)
    (hroot : ∀ z : E, z.val ^ (p ^ n) = 1 →
      h z = z.val ^ (PadicInt.toZModPow n (u : ℤ_[p])).val)
    (hcover : ∀ c : s, c ≠ b → ∃ x : E,
      x.val ^ (p ^ n) = algebraMap k L (crossRatio a.val b.val c₀.val c.val) ∧
      h x ^ (p ^ n) = algebraMap k L
        (crossRatio (τ a).val (τ b).val (τ c₀).val (τ c).val))
    (S T : Finset (Projectivization L (L × L))) (τY : S ≃ T)
    (o i : S)
    (ho : o.val.rep.2 ≠ 0) (ho₀ : o.val.rep.1 / o.val.rep.2 = 0)
    (hi : i.val.rep.2 = 0)
    (hot : (τY o).val.rep.2 ≠ 0) (hot₀ : (τY o).val.rep.1 / (τY o).val.rep.2 = 0)
    (hit : (τY i).val.rep.2 = 0)
    (label : E → S)
    (hfin₁ : ∀ x, (label x).val.rep.2 ≠ 0)
    (hcoord₁ : ∀ x, (label x).val.rep.1 / (label x).val.rep.2 = x.val)
    (hfin₂ : ∀ x, (τY (label x)).val.rep.2 ≠ 0)
    (targetScale : Lˣ)
    (hcoord₂ : ∀ x,
      (τY (label x)).val.rep.1 / (τY (label x)).val.rep.2 = (targetScale : L) * h x)
    (Ω : Type) [Field Ω] [Algebra (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ) Ω]
    (e : Multiplicative ℤ_[p] ≃ₜ*
      ((primeToRootsSystem κ κ).inverseLimit ⧸
        proCResidualCore (FiniteGroupClass.pGroup p) (primeToRootsSystem κ κ).inverseLimit)) :
    let : Field.FG L := hfg
    let : Algebra (originalFieldGeometricScheme L κ S).functionField Ω :=
      rationalConfigurationSharedAmbientAlgebra L κ S Ω
    let : Algebra (originalFieldGeometricScheme L κ T).functionField Ω :=
      rationalConfigurationSharedAmbientAlgebra L κ T Ω
    let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc κ)
    let : IsAlgClosure (originalFieldGeometricScheme L κ S).functionField Ω :=
      rationalConfigurationSharedAmbient_isAlgClosure L κ S Ω
    let : IsAlgClosure (originalFieldGeometricScheme L κ T).functionField Ω :=
      rationalConfigurationSharedAmbient_isAlgClosure L κ T Ω
    ∀ (β : rationalConfigurationArithmeticProPAbelianGroup L κ S Ω p ≃ₜ*
          rationalConfigurationArithmeticProPAbelianGroup L κ T Ω p)
      (hβ : ∀ g, rationalConfigurationArithmeticProPAbelianProjection L κ T Ω p (β g) =
        rationalConfigurationArithmeticProPAbelianProjection L κ S Ω p g)
      (τB : (projectiveLineRatFuncModel κ).openBoundaryPlaces
          (rationalConfigurationBaseChangeChart L κ S) ≃
        (projectiveLineRatFuncModel κ).openBoundaryPlaces
          (rationalConfigurationBaseChangeChart L κ T)),
      (∀ v : S, τB (rationalConfigurationBoundaryPlace L κ S v) =
        rationalConfigurationBoundaryPlace L κ T (τY v)) →
      CyclicFirstBoundaryMarking L κ S T τY τB Ω Ω p β hβ e (u : ℤ_[p]) →
      let f := matchTriplesLinearEquiv a.val b.val c₀.val (τ a).val (τ b).val (τ c₀).val
        (Subtype.val_injective.ne hab) (Subtype.val_injective.ne h₀b)
        (Subtype.val_injective.ne h₀a) (Subtype.val_injective.ne (τ.injective.ne hab))
        (Subtype.val_injective.ne (τ.injective.ne h₀b))
        (Subtype.val_injective.ne (τ.injective.ne h₀a))
      u = 1 ∧ (∀ c : s, projectiveLinearEquiv f c.val = (τ c).val) ∧
        ∃ I : (rationalConfigurationOpen s : Scheme) ≅ (rationalConfigurationOpen t : Scheme),
          I.hom ≫ (rationalConfigurationOpen t).ι =
            (rationalConfigurationOpen s).ι ≫ (pairLinearCoordinateIso f).hom ∧
          I.hom ≫ ((rationalConfigurationOpen t).ι ≫ π k 1) =
            (rationalConfigurationOpen s).ι ≫ π k 1 := by
  intro fgL ambientS ambientT closedΩ closureS closureT β hβ τB hτB marking f
  unfold CyclicFirstBoundaryMarking at marking
  obtain ⟨hu, hD⟩ := marking
  obtain ⟨α, hαS, hαT⟩ := exists_rationalConfigurationKummerLabel_of_sharedAmbient L κ S T Ω
  obtain ⟨c₀', hc₀'⟩ := hD o
  refine rationalConfiguration_schemeIso_of_cyclicKummer k L s t τ a b c₀
    hab h₀a h₀b p n hm hfg E hE h u hroot ?_ hcover
  intro x z _hz hxz hz0 hhz0 hhxz r
  let bz : Lˣ := Units.mk0 z.val hz0
  let bz' : Lˣ := targetScale * Units.mk0 (h z) hhz0
  have hj₁ : (label x).val.rep.1 / (label x).val.rep.2 ≠ (bz : L) := by
    rw [hcoord₁]
    exact hxz
  have hj₂ : (τY (label x)).val.rep.1 / (τY (label x)).val.rep.2 ≠ (bz' : L) := by
    rw [hcoord₂]
    exact fun hxy => hhxz (mul_left_cancel₀ targetScale.ne_zero hxy)
  let A := RationalAffineComplementCuspData.ofCoordinates (label z) i o (label x) bz
    (hfin₁ z) (hcoord₁ z) hi ho ho₀ (hfin₁ x) hj₁
  let B := RationalAffineComplementCuspData.ofCoordinates (τY (label z)) (τY i) (τY o)
    (τY (label x)) bz' (hfin₂ z) (hcoord₂ z) hit hot hot₀ (hfin₂ x) hj₂
  have hA : A.value = affineComplementUnit x.val z.val hz0 hxz := by
    apply Units.ext
    exact congrArg (fun d : L => 1 - d / z.val) (hcoord₁ x)
  have hB : B.value = affineComplementUnit (h x) (h z) hhz0 hhxz := by
    apply Units.ext
    change 1 - (τY (label x)).val.rep.1 / (τY (label x)).val.rep.2 /
      ((targetScale : L) * h z) = 1 - h x / h z
    rw [hcoord₂, mul_div_mul_left _ _ targetScale.ne_zero]
  let q := rationalConfigurationArithmeticProPAbelianProjection L κ T Ω p
  let D := rationalConfigurationProPAbelianDecomposition L κ S Ω p (label x)
  let D' := rationalConfigurationProPAbelianDecomposition L κ T Ω p (τY (label x))
  obtain ⟨c, hc⟩ := hD (label x)
  obtain ⟨d, hqd, hd⟩ := geomConjugator_of_cuspProjection β.toMonoidHom q.toMonoidHom D D'
    (rationalConfigurationProPAbelianDecomposition_surjective L κ T Ω p (τY (label x))) c hc
  have H := split_affineComplement_finitePowerClass_eq L κ S T A B Ω Ω p β hβ τB
    (hτB (label z)) (hτB i) e (u : ℤ_[p]) hu α α hαS hαT c₀' d hqd hc₀' hd r
  dsimp only at H
  rw [mul_inv_cancel, show (1 : Gal(κ/L)).toRingEquiv = 1 from rfl, map_one, Units.val_one] at H
  have H' := H.trans (finitePowerClass_pow_padic_reduction_mul A.value r 1 (u : ℤ_[p]))
  rw [one_mul, hA, hB] at H'
  simpa only [zpow_natCast] using H'

end AnabelianGeometry.KummerTheory
