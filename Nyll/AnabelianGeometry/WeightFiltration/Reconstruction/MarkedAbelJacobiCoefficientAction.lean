/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.GeometricCoefficientFiberPath
public import Nyll.AnabelianGeometry.WeightFiltration.GeometricPrimaryFunctoriality
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.AlignedConstantCoverKummerLabel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.MarkedTateArithmeticConjugacy

/-! # The literal coefficient action on marked Tate coordinates -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open AnabelianGeometry.ArithmeticIsomorphisms GoodReductionJacobian ProCGroups ProCGroups.Abelian
open GoodReductionJacobian.RelativeGroupLaw

namespace AlgebraicGeometry.FiniteEtale

universe u

private theorem fieldFiberExtensionIso_self
    (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosed K] :
    fieldFiberExtensionIso F K K = Iso.refl (fib F K) := by
  apply Iso.ext
  apply NatTrans.ext
  funext W
  apply FintypeCat.hom_ext
  intro x
  apply (fiberObjEquivHom (ξ F K) W).injective
  apply Over.OverMorphism.ext
  rw [fieldFiberExtensionIso_point]
  have h : ξ K K = 𝟙 (Spec (.of K)) := by
    rw [show algebraMap K K = RingHom.id K from Algebra.algebraMap_self]
    exact Spec.map_id _
  rw [h, Category.id_comp]
  rfl

/-- At a rational mark the projection from the actual field embedding gives
the original coefficient automorphism. -/
theorem coefficientProjection_rationalMark
    (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K] [IsSepClosed K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of F)) (x : Spec (.of F) ⟶ X)
    (hx : x ≫ f = 𝟙 _) (h : (ξ F K ≫ x) ≫ f = ξ F K) (σ : Gal(K/F)) :
    coefficientProjection F K K f (ξ F K ≫ x) h
      (fieldSourceAbsoluteGaloisHom F K x σ) = σ := by
  have H := rationalMark_fieldProjection f x hx σ
  change _ = suppliedGaloisEquivFundamentalGroup F K σ at H
  let e := suppliedGaloisEquivFundamentalGroup F K
  change e.symm ((coefficientFiberComparison F K K f (ξ F K ≫ x) h).conjAut
      (fundamentalGroupHom f (ξ F K ≫ x) (fieldSourceAbsoluteGaloisHom F K x σ))) = σ
  unfold coefficientFiberComparison
  rw [fieldFiberExtensionIso_self, Iso.refl_symm, Iso.trans_refl, H, e.symm_apply_apply]

end AlgebraicGeometry.FiniteEtale

namespace GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication


attribute [local instance] finiteEtaleOverCategory finiteEtaleHasPullbacksAlong
  finiteEtaleIsStableUnderBaseChangeAlong

variable {F K Ω : Type} [Field F] [CharZero F] [Field K] [CharZero K]
  [Algebra F K] [IsSepClosure F K] [IsSepClosed K]
  [Field Ω] [IsSepClosed Ω] [Algebra F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {J : Scheme} {f : J ⟶ Spec (.of F)} [IsProper f] [Smooth f] [GeometricallyConnected f]
  (G : RelativeGroupLaw F f) (hc : G.IsCommutative) (p : ℕ) [Fact p.Prime]

local notation "uF" => Subtype.val (G.one (𝟙 (Spec (CommRingCat.of F))))
local notation "uK" => Subtype.val (RelativeGroupLaw.one
  (RelativeGroupLaw.baseChange (Spec.algebraMap F K) G) (𝟙 (Spec (CommRingCat.of K))))
local notation "b" => Spec.algebraMap F K
local notation "Z" => Limits.pullback b f
local notation "r" => Limits.pullback.snd b f
local notation "symmJ" => pullbackSymmetry f b
local notation "uZ" => uK ≫ Iso.hom symmJ

/-- The geometric Jacobian based at an arbitrary point has the actual
coefficient action on Tate coordinates after comparison with the unit. -/
theorem originalPrimePowerTateHom_coeff_of_conjugate
    (x : Spec (.of Ω) ⟶ Z) (hx : x ≫ Limits.pullback.fst b f = ξ K Ω)
    (hxb : (x ≫ r) ≫ f = ξ F Ω) (t : fiber x ≅ fiber uZ)
    (c : π₁ᵉᵗ(x ≫ r)) (a a' : π₁ᵉᵗ(x)) (σ : Gal(K/F))
    (hlabel : coefficientProjection F K Ω f (x ≫ r) hxb c = σ)
    (hconj : fundamentalGroupHom r x a' =
      c * fundamentalGroupHom r x a * c⁻¹)
    (w w' : π₁ᵉᵗ(uK))
    (hw : fundamentalGroupHom (symmJ).hom uK w = t.conjAut a)
    (hw' : fundamentalGroupHom (symmJ).hom uK w' = t.conjAut a') :
    (originalPrimePowerTateHom G hc p w').toAdd =
      TateModule.map p (AlgPoints.map σ.toAlgHom) (originalPrimePowerTateHom G hc p w).toAdd := by
  have hu : uZ ≫ pullback.fst b f = ξ K K := by
    have hK : ξ K K = 𝟙 (Spec (.of K)) := by
      rw [show algebraMap K K = RingHom.id K from Algebra.algebraMap_self]
      exact Spec.map_id _
    rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact ((G.baseChange b).one (𝟙 (Spec (CommRingCat.of K)))).2.trans hK.symm
  have hP : uK ≫ pullback.fst f b = b ≫ uF :=
    (baseChange_unit_point_fst G b (𝟙 _)).trans
      (congrArg (· ≫ uF) (Category.id_comp b))
  have ht : uZ ≫ r = b ≫ uF :=
    (Category.assoc _ _ _).trans ((congrArg (uK ≫ ·) (pullbackSymmetry_hom_comp_snd f b)).trans hP)
  have hU : (uZ ≫ r) ≫ f = ξ F K := by
    rw [ht, Category.assoc, (G.one (𝟙 _)).2, Category.comp_id]
  have hBase : (b ≫ uF) ≫ f = ξ F K := by
    rw [Category.assoc, (G.one (𝟙 _)).2, Category.comp_id]
  let B := fiberIsoPushAlong r x uZ t
  let T := B ≪≫ eqToIso (congrArg fiber ht)
  let C := continuousConjAut T c
  have hL₁ := coefficientProjection_fiberIsoPushAlong f x uZ t hx hu hxb hU c
  have hL₂ : coefficientProjection F K K f (b ≫ uF) hBase C = σ := by
    have H (z : Spec (.of K) ⟶ J) (h : uZ ≫ r = z) (hz : z ≫ f = ξ F K) :
        coefficientProjection F K K f z hz
            (continuousConjAut (B ≪≫ eqToIso (congrArg fiber h)) c) =
          coefficientProjection F K K f (uZ ≫ r) hU (continuousConjAut B c) := by
      subst z
      simp only [eqToIso_refl, Iso.trans_refl]
    exact (H _ ht hBase).trans (hL₁.trans hlabel)
  have hL : arithmeticFundamentalGroupHom F K f (b ≫ uF) C =
      arithmeticFundamentalGroupHom F K f (b ≫ uF) (fieldSourceAbsoluteGaloisHom F K uF σ) := by
    rw [arithmeticFundamentalGroupHom_eq_conjugate_coefficientProjection F K K f _ hBase,
      arithmeticFundamentalGroupHom_eq_conjugate_coefficientProjection F K K f _ hBase
        (fieldSourceAbsoluteGaloisHom F K uF σ), hL₂,
      coefficientProjection_rationalMark F K f uF (G.one (𝟙 _)).2 hBase]
  have hpush (d : π₁ᵉᵗ(x)) (v : π₁ᵉᵗ(uK))
      (hv : fundamentalGroupHom (symmJ).hom uK v = t.conjAut d) :
      continuousConjAut T (fundamentalGroupHom r x d) = unitGeomToBase G v := by
    have hnat := fundamentalGroupHom_conjAut r x uZ t d
    change B.conjAut (fundamentalGroupHom r x d) =
      fundamentalGroupHom r uZ (t.conjAut d) at hnat
    change (B ≪≫ eqToIso (congrArg fiber ht)).conjAut (fundamentalGroupHom r x d) = _
    rw [Iso.trans_conjAut, hnat, ← hv]
    have hpoint (z₀ : Spec (.of K) ⟶ J) (h : uZ ≫ r = z₀) (a₀ : π₁ᵉᵗ(uZ)) :
        (eqToIso (congrArg fiber h)).conjAut (fundamentalGroupHom r uZ a₀) =
          pointedFundamentalGroupHom r uZ z₀ h a₀ := by
      subst z₀
      rfl
    rw [hpoint]
    change (pointedFundamentalGroupHom r uZ (b ≫ uF) ht).comp
      (pointedFundamentalGroupHom (symmJ).hom uK uZ rfl) v = _
    have hcomp := pointedFundamentalGroupHom_comp (symmJ).hom r uK uZ (b ≫ uF) rfl ht
    have hh : (symmJ).hom ≫ r = pullback.fst f b := pullbackSymmetry_hom_comp_snd f b
    rw [hcomp]
    have EQ (m : pullback f b ⟶ J) (h : m = pullback.fst f b) (hm : uK ≫ m = b ≫ uF) :
        pointedFundamentalGroupHom m uK (b ≫ uF) hm = unitGeomToBase G := by
      subst m
      rfl
    rw [EQ _ hh]
  apply originalPrimePowerTateHom_conjugate_of_same_arithmetic_label G hc p σ C w w' hL
  rw [← hpush _ _ hw, ← hpush _ _ hw', hconj, map_mul, map_mul, map_inv]

section CurveMap

open AnabelianGeometry.WeightFiltration

variable {X : Scheme} [CompactSpace X] [QuasiSeparatedSpace X]
  (aj : X ⟶ J)
  [ConnectedSpace (Limits.pullback (Spec.algebraMap F K) (aj ≫ f) : Scheme)]
  (y : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap F K) (aj ≫ f))

local notation "rU" => Limits.pullback.snd b (aj ≫ f)
local notation "aK" => coefficientModelMap (Spec.algebraMap F K) f aj
local notation "jpoint" => y ≫ aK
local notation "z" => y ≫ rU

/-- The original arithmetic projection and the actual coefficient embedding
differ by conjugation. The same correction transports the Tate action. -/
theorem originalPrimePowerTateHom_geometric_rep_conjugateLabel
    (hcoef : y ≫ Limits.pullback.fst b (aj ≫ f) = ξ K Ω)
    (hbase : z ≫ (aj ≫ f) = ξ F Ω)
    (t : fiber jpoint ≅ fiber uZ)
    (σ : Gal(K/F)) (d : π₁ᵉᵗ(y)) :
    let back := pointedFundamentalGroupHom (symmJ).inv uZ uK
      ((Category.assoc _ _ _).trans
        ((congrArg (uK ≫ ·) (symmJ).hom_inv_id).trans (Category.comp_id uK)))
    let toUnit := fun v : π₁ᵉᵗ(y) => back (t.conjAut (fundamentalGroupHom aK y v))
    let δ := coefficientProjectionConjugator F K Ω (aj ≫ f) z hbase
    ∃ d' : π₁ᵉᵗ(y),
      geometricPrimaryGaloisAut F K (aj ≫ f) y p (δ * σ * δ⁻¹)
          (AbelianProPQuotient.mk p (π₁ᵉᵗ(y)) d) =
        AbelianProPQuotient.mk p (π₁ᵉᵗ(y)) d' ∧
      (originalPrimePowerTateHom G hc p (toUnit d')).toAdd =
        TateModule.map p (AlgPoints.map σ.toAlgHom)
          (originalPrimePowerTateHom G hc p (toUnit d)).toAdd := by
  intro back toUnit δ
  let ar := arithmeticFundamentalGroupHom F K (aj ≫ f) z
  obtain ⟨c, hcσ⟩ := (arithmetic_exactSequence_of_isSepClosure F K X (aj ≫ f) y).2.1 (δ * σ * δ⁻¹)
  let I := geometricFundamentalGroupKernelEquiv F K X (aj ≫ f) y
  let d' := I.symm (Subgroup.conjNormalContinuousMulEquiv ar.toMonoidHom.ker c (I d))
  have hconj : fundamentalGroupHom rU y d' =
      c * fundamentalGroupHom rU y d * c⁻¹ :=
    congrArg Subtype.val (I.apply_symm_apply _)
  refine ⟨d', ?_, ?_⟩
  · have H := geometricPrimaryGaloisAut_mk_of_conjugate F K (aj ≫ f) y p c d d' hconj
    rw [hcσ] at H
    exact H
  let rJ := Limits.pullback.snd b f
  have hsq : aK ≫ rJ = rU ≫ aj := Limits.pullback.lift_snd _ _ _
  have hp : z ≫ aj = jpoint ≫ rJ :=
    (Category.assoc _ _ _).trans
      ((congrArg (y ≫ ·) hsq.symm).trans (Category.assoc _ _ _).symm)
  let onAr := pointedFundamentalGroupHom aj z (jpoint ≫ rJ) hp
  have hn (v : π₁ᵉᵗ(y)) :
      fundamentalGroupHom rJ jpoint (fundamentalGroupHom aK y v) =
        onAr (fundamentalGroupHom rU y v) := by
    change (pointedFundamentalGroupHom rJ jpoint (jpoint ≫ rJ) rfl).comp
        (pointedFundamentalGroupHom aK y jpoint rfl) v =
      (pointedFundamentalGroupHom aj z (jpoint ≫ rJ) hp).comp
        (pointedFundamentalGroupHom rU y z rfl) v
    rw [pointedFundamentalGroupHom_comp, pointedFundamentalGroupHom_comp]
    simp only [hsq]
  have hjcoef : jpoint ≫ Limits.pullback.fst b f = ξ K Ω := by
    rw [Category.assoc, show aK ≫ Limits.pullback.fst b f =
      Limits.pullback.fst b (aj ≫ f) from Limits.pullback.lift_fst _ _ _]
    exact hcoef
  have hjbase : (jpoint ≫ rJ) ≫ f = ξ F Ω := by
    rw [← hp, Category.assoc]
    exact hbase
  have hF : ξ F F = 𝟙 (Spec (.of F)) := by
    rw [show algebraMap F F = RingHom.id F from Algebra.algebraMap_self]
    exact Spec.map_id _
  have hbaseJ : aj ≫ f = (aj ≫ f) ≫ ξ F F := by rw [hF, Category.comp_id]
  have hcCoef : coefficientProjection F K Ω (aj ≫ f) z hbase c = σ := by
    have h := arithmeticFundamentalGroupHom_eq_conjugate_coefficientProjection F K Ω
      (aj ≫ f) z hbase c
    change ar c = δ * coefficientProjection F K Ω (aj ≫ f) z hbase c * δ⁻¹ at h
    rw [hcσ] at h
    calc
      _ = δ⁻¹ * (δ * coefficientProjection F K Ω (aj ≫ f) z hbase c * δ⁻¹) * δ := by group
      _ = δ⁻¹ * (δ * σ * δ⁻¹) * δ := by rw [← h]
      _ = σ := by group
  have hlabel : coefficientProjection F K Ω f (jpoint ≫ rJ) hjbase (onAr c) = σ := by
    have h := coefficientProjection_tower F F K Ω f (aj ≫ f) aj hbaseJ z
      (jpoint ≫ rJ) hp hbase hjbase c
    rw [hcCoef] at h
    exact h.trans (AlgEquiv.ext fun _ => rfl)
  let : ConnectedSpace (Z : Scheme) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (Limits.pullback.fst b f)
  have hback (v : π₁ᵉᵗ(uZ)) :
      fundamentalGroupHom (symmJ).hom uK (back v) = v := by
    have hPoint : uZ ≫ (symmJ).inv = uK := by
      rw [Category.assoc, (symmJ).hom_inv_id, Category.comp_id]
    change ((pointedFundamentalGroupHom (symmJ).hom uK uZ rfl).comp
      (pointedFundamentalGroupHom (symmJ).inv uZ uK hPoint)) v = _
    rw [pointedFundamentalGroupHom_comp]
    have H (m : Z ⟶ Z) (hm : m = 𝟙 Z) (hv : uZ ≫ m = uZ) :
        pointedFundamentalGroupHom m uZ uZ hv = ContinuousMonoidHom.id π₁ᵉᵗ(uZ) := by
      subst m
      exact pointedFundamentalGroupHom_id uZ
    rw [H _ (symmJ).inv_hom_id]
    rfl
  refine originalPrimePowerTateHom_coeff_of_conjugate G hc p
    jpoint hjcoef hjbase t (onAr c) (fundamentalGroupHom aK y d)
    (fundamentalGroupHom aK y d') σ hlabel ?_ (toUnit d) (toUnit d') ?_ ?_
  · rw [hn, hn, hconj, map_mul, map_mul, map_inv]
  · exact hback _
  · exact hback _

/-- The Abel–Jacobi map over the original coefficient field is equivariant
on geometric representatives after taking its literal Tate coordinates. -/
theorem originalPrimePowerTateHom_geometric_rep_of_aligned
    (hcoef : y ≫ Limits.pullback.fst b (aj ≫ f) = ξ K Ω)
    (hbase : z ≫ (aj ≫ f) = ξ F Ω)
    (halign : fieldFiberExtensionIso F K Ω ≪≫ (eqToIso (congrArg fiber hbase)).symm =
      ((nonempty_fiber_iso (z ≫ (aj ≫ f)) (ξ F K)).some).symm)
    (t : fiber jpoint ≅ fiber uZ)
    (σ : Gal(K/F)) (d : π₁ᵉᵗ(y)) :
    let back := pointedFundamentalGroupHom (symmJ).inv uZ uK
      ((Category.assoc _ _ _).trans
        ((congrArg (uK ≫ ·) (symmJ).hom_inv_id).trans (Category.comp_id uK)))
    let toUnit := fun v : π₁ᵉᵗ(y) => back (t.conjAut (fundamentalGroupHom aK y v))
    ∃ d' : π₁ᵉᵗ(y),
      geometricPrimaryGaloisAut F K (aj ≫ f) y p σ
          (AbelianProPQuotient.mk p (π₁ᵉᵗ(y)) d) =
        AbelianProPQuotient.mk p (π₁ᵉᵗ(y)) d' ∧
      (originalPrimePowerTateHom G hc p (toUnit d')).toAdd =
        TateModule.map p (AlgPoints.map σ.toAlgHom)
          (originalPrimePowerTateHom G hc p (toUnit d)).toAdd := by
  have hδ := coefficientProjectionConjugator_eq_one_of_aligned F K Ω
    (aj ≫ f) z hbase halign
  have H := originalPrimePowerTateHom_geometric_rep_conjugateLabel
      G hc p aj y hcoef hbase t σ d
  dsimp only at H
  simpa only [hδ, _root_.one_mul, inv_one, _root_.mul_one] using H

end CurveMap

end GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
