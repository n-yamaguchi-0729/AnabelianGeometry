/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceBasePointComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.HenselianSpecializationConjugacy
public import Nyll.EtaleFundamentalGroups.GeometricFiber.LangFirstQuotient
public import Nyll.EtaleFundamentalGroups.GeometricFiber.MarkedPrimePowerTateGalois

/-! # Arithmetic conjugation on the marked Tate module -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.FiniteEtale

attribute [local instance] finiteEtaleOverCategory finiteEtaleHasPullbacksAlong
  finiteEtaleIsStableUnderBaseChangeAlong

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  [IsSepClosure F K] [IsSepClosed K]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of F)) (mark : Spec (.of F) ⟶ X)
  (hm : mark ≫ f = 𝟙 _)

/-- The unchosen coefficient comparison sends the rational-mark lift to its
original field automorphism. -/
theorem rationalMark_fieldProjection
    (σ : Gal(K/F)) :
    let x := Spec.algebraMap F K ≫ mark
    let h : x ≫ f = Spec.algebraMap F K :=
      (Category.assoc _ _ _).trans ((congrArg (Spec.algebraMap F K ≫ ·) hm).trans
        (Category.comp_id _))
    (eqToIso (congrArg fiber h)).conjAut
      (fundamentalGroupHom f x (fieldSourceAbsoluteGaloisHom F K mark σ)) =
      suppliedGaloisEquivFundamentalGroup F K σ := by
  intro x h
  let ε := suppliedGaloisEquivFundamentalGroup F K
  let g := fieldSourceAbsoluteGaloisHom F K mark σ
  have hx := fundamentalGroupHom_point_of_point_action mark (Spec.algebraMap F K)
    (ε σ) σ.toRingHom (suppliedGaloisEquivFundamentalGroup_point F K σ)
  have hf := fundamentalGroupHom_point_of_point_action f x g σ.toRingHom hx
  apply Aut.ext
  apply Iso.ext
  ext W w
  apply (fiberObjEquivHom (Spec.algebraMap F K) W).injective
  apply Over.OverMorphism.ext
  exact (point_action_of_eqToIso h (fundamentalGroupHom f x g) σ.toRingHom hf W w).trans
    (suppliedGaloisEquivFundamentalGroup_point F K σ W w).symm

include hm in
/-- Repointing a rational Galois lift changes its chosen arithmetic label
by one inner automorphism, fixed for every field automorphism. -/
theorem exists_repointedRationalMark_conjugateLabel
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ X)
    (t : fiber (Spec.algebraMap F K ≫ mark) ≅ fiber y) :
    ∃ α : Gal(K/F), ∀ σ : Gal(K/F),
      arithmeticFundamentalGroupHom F K f y
        (continuousConjAut t (fieldSourceAbsoluteGaloisHom F K mark σ)) =
      α * σ * α⁻¹ := by
  let x := Spec.algebraMap F K ≫ mark
  let h : x ≫ f = Spec.algebraMap F K :=
    (Category.assoc _ _ _).trans ((congrArg (Spec.algebraMap F K ≫ ·) hm).trans
      (Category.comp_id _))
  let q : fiber (x ≫ f) ≅ fib F K := eqToIso (congrArg fiber h)
  let b : fiber (x ≫ f) ≅ fiber (y ≫ f) :=
    (pullbackFiberIso f x).symm ≪≫ Functor.isoWhiskerLeft (FiniteEtale.pullback f) t ≪≫
      pullbackFiberIso f y
  let d : fiber (y ≫ f) ≅ fib F K :=
    (nonempty_fiber_iso (y ≫ f) (Spec.algebraMap F K)).some
  let ε := suppliedGaloisEquivFundamentalGroup F K
  let δ : Aut (fib F K) := Aut.of (q.symm ≪≫ (b ≪≫ d))
  refine ⟨ε.symm δ, ?_⟩
  intro σ
  let g := fieldSourceAbsoluteGaloisHom F K mark σ
  have hn : b.conjAut (fundamentalGroupHom f x g) =
      fundamentalGroupHom f y (continuousConjAut t g) :=
    fundamentalGroupHom_conjAut f x y t g
  have hq : q.conjAut (fundamentalGroupHom f x g) = ε σ :=
    rationalMark_fieldProjection f mark hm σ
  have hc : (b ≪≫ d).conjAut (fundamentalGroupHom f x g) =
      δ * q.conjAut (fundamentalGroupHom f x g) * δ⁻¹ :=
    continuousConjAut_eq_conj q (b ≪≫ d) _
  change ε.symm (d.conjAut (fundamentalGroupHom f y (continuousConjAut t g))) =
    ε.symm δ * σ * (ε.symm δ)⁻¹
  rw [← hn, ← Iso.trans_conjAut, hc, hq, map_mul, map_mul, map_inv, ε.symm_apply_apply]

end AlgebraicGeometry.FiniteEtale

namespace GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication

open AlgebraicGeometry.FiniteEtale

attribute [local instance] finiteEtaleOverCategory finiteEtaleHasPullbacksAlong
  finiteEtaleIsStableUnderBaseChangeAlong

variable {F K : Type} [Field F] [Field K] [CharZero F] [CharZero K] [Algebra F K]
  [IsSepClosure F K] [IsSepClosed K]
  {X : Scheme} {f : X ⟶ Spec (.of F)} [IsProper f] [Smooth f] [GeometricallyConnected f]
  (G : RelativeGroupLaw F f) (hc : G.IsCommutative) (p : ℕ) [Fact p.Prime]

local notation "bmap" => Spec.algebraMap F K
local notation "Gη" => RelativeGroupLaw.baseChange (Spec.algebraMap F K) G
local notation "unitF" => Subtype.val (RelativeGroupLaw.one G (𝟙 (Spec (CommRingCat.of F))))
local notation "unitK" => Subtype.val (RelativeGroupLaw.one Gη (𝟙 (Spec (CommRingCat.of K))))

omit [CharZero F] [CharZero K] in
/-- The arithmetic kernel at the literal rational-unit point is abelian. -/
private theorem unitArithmeticKernel_mul_comm
    (a b : (arithmeticFundamentalGroupHom F K f (bmap ≫ unitF)).toMonoidHom.ker) :
    a * b = b * a := by
  let e := pullbackSymmetry f bmap
  let x := unitK ≫ e.hom
  have h : x ≫ pullback.snd bmap f = bmap ≫ unitF := by
    calc
      _ = unitK ≫ pullback.fst f bmap :=
        (Category.assoc _ _ _).trans
          (congrArg (unitK ≫ ·) (pullbackSymmetry_hom_comp_snd f bmap))
      _ = _ := (baseChange_unit_point_fst G bmap (𝟙 _)).trans
        (congrArg (· ≫ unitF) (Category.id_comp bmap))
  have H (z : Spec (.of K) ⟶ X) (hz : x ≫ pullback.snd bmap f = z) :
      ∀ a b : (arithmeticFundamentalGroupHom F K f z).toMonoidHom.ker,
        a * b = b * a := by
    subst z
    exact arithmeticKernel_mul_comm F K G x
  exact H _ h a b

omit [CharZero F] [CharZero K] [IsProper f] [Smooth f] [GeometricallyConnected f] in
/-- Projection of the actual geometric unit hom has trivial arithmetic label. -/
private theorem unitGeomToBase_mem_arithmeticKernel (a : π₁ᵉᵗ(unitK)) :
    unitGeomToBase G a ∈
      (arithmeticFundamentalGroupHom F K f (bmap ≫ unitF)).toMonoidHom.ker := by
  rw [arithmeticFundamentalGroupHom_ker]
  let pr := pullback.fst f bmap
  let q := pullback.snd f bmap
  let h : unitK ≫ pr = bmap ≫ unitF :=
    (baseChange_unit_point_fst G bmap (𝟙 _)).trans
      (congrArg (· ≫ unitF) (Category.id_comp bmap))
  let k : Spec (.of K) ⟶ Spec (.of F) := (bmap ≫ unitF) ≫ f
  have hcomp := pointedFundamentalGroupHom_comp pr f unitK (bmap ≫ unitF) k h rfl
  have hfactor (m : pullback f bmap ⟶ Spec (.of F)) (hm : m = q ≫ bmap)
      (hpt : unitK ≫ m = k) : pointedFundamentalGroupHom m unitK k hpt = 1 := by
    subst m
    exact pointedFundamentalGroupHom_constant q bmap unitK k hpt
  have hpt : unitK ≫ (pr ≫ f) = k :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) h)
  have hzero := hfactor (pr ≫ f) (Limits.pullback.condition (f := f) (g := bmap)) hpt
  have hfinal := hcomp.trans hzero
  change fundamentalGroupHom f (bmap ≫ unitF) (unitGeomToBase G a) = 1
  exact DFunLike.congr_fun hfinal a

/-- A conjugating element with the same original arithmetic label as the unit
lift acts on the native Tate coordinates by the same field automorphism. -/
theorem originalPrimePowerTateHom_conjugate_of_same_arithmetic_label
    (σ : Gal(K/F)) (c : π₁ᵉᵗ(bmap ≫ unitF)) (a b : π₁ᵉᵗ(unitK))
    (hlabel : arithmeticFundamentalGroupHom F K f (bmap ≫ unitF) c =
      arithmeticFundamentalGroupHom F K f (bmap ≫ unitF)
        (fieldSourceAbsoluteGaloisHom F K unitF σ))
    (hconj : unitGeomToBase G b = c * unitGeomToBase G a * c⁻¹) :
    (originalPrimePowerTateHom G hc p b).toAdd =
      TateModule.map p (AlgPoints.map σ.toAlgHom) (originalPrimePowerTateHom G hc p a).toAdd := by
  let q := arithmeticFundamentalGroupHom F K f (bmap ≫ unitF)
  let d := fieldSourceAbsoluteGaloisHom F K unitF σ
  have hlabel' : q c = q d := hlabel
  let w : q.toMonoidHom.ker := ⟨d⁻¹ * c, by
    change q (d⁻¹ * c) = 1
    rw [map_mul, map_inv, hlabel']
    exact _root_.inv_mul_cancel (q d)⟩
  let z : q.toMonoidHom.ker := ⟨unitGeomToBase G a, unitGeomToBase_mem_arithmeticKernel G a⟩
  have hw : d * w.val = c := by change d * (d⁻¹ * c) = c; group
  have hz : w.val * z.val = z.val * w.val :=
    congrArg Subtype.val (unitArithmeticKernel_mul_comm G w z)
  apply originalPrimePowerTateHom_rationalUnit_conjugate G hc p σ a b
  change unitGeomToBase G b = d * z.val * d⁻¹
  calc
    _ = c * z.val * c⁻¹ := hconj
    _ = (d * w.val) * z.val * (d * w.val)⁻¹ := by rw [hw]
    _ = d * (w.val * z.val) * w.val⁻¹ * d⁻¹ := by group
    _ = d * z.val * d⁻¹ := by rw [hz]; group

end GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
