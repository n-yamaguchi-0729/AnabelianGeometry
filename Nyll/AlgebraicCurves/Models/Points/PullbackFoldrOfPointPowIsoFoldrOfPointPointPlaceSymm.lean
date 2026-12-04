module

/-
Anthropic FLT upstream notice: Copyright 2026 Anthropic, PBC.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted Anthropic FLT source (pinned comparison revision):
https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/P2M/Sol/S_AlgebraicCurve_CurveModel_nonempty_pullback_foldr_ofPoint_pow_iso_foldr_ofPoint_pointEquivPlace_symm_of_pointEquivPlace_comp_eq_restrictAlong.lean
Upstream NOTICE: https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/NOTICE
Upstream per-file ATTRIBUTION (earlier FLT and Mathlib notices): https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/ATTRIBUTION.md

Local adaptation and maintenance: Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
AI assistance in local adaptation and maintenance: OpenAI Codex.
-/

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModuleMaps
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.SchemeTheory.Modules.Invertible.Rigidify
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealModuleTensorInvModuleIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealMulModuleIsoTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealMulInvModuleIsoTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackDual
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealIsoPullbackModuleComparison
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPullbackInvModuleIso
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI
public import Nyll.AlgebraicCurves.Models.Ramification.PullbackOfPointModuleIsoFoldrPowRamificationIndex

/-!
# Curve Model nonempty pullback foldr of Point pow iso foldr of Point point Equiv Place symm
of point Equiv Place comp eq restrict Along
-/

@[expose] public section

section ProofImplementation

open _root_.AlgebraicCurve.CurveModel (
  pullback_pointModule_iso_ramification_of_pointEquivPlace_comp_eq_restrictAlong)

namespace AlgebraicCurves.Models.Proofs.PointDivisorFoldPullback
open AlgebraicCurve.IsCurveOver in
attribute [-instance]
  instNontrivialKaehler
  instFreeKaehler
  toHasPrincipalDivisors
  instFiniteResidue
open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
open _root_.AlgebraicCurve.RationalFunctionField in
attribute [-instance]
  instNontrivialInftyValueGroup
attribute [-simp] AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection
  AlgebraicGeometry.Scheme.Modules.pullbackSection_def
  AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection
  AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver
  AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply
  AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint
attribute [-simp] AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none

universe u v

open _root_.CategoryTheory
open _root_.CategoryTheory.Limits
open _root_.CategoryTheory.MonoidalCategory
open _root_.AlgebraicGeometry

noncomputable section

namespace K6H8
namespace Tw

open _root_.AlgebraicGeometry.Scheme.IdealSheafData

variable {Y : Scheme.{u}}

/-- Reorders four tensor factors from `A, B, C, D` to `A, C, B, D`. -/
def shuffle (A B C D : Y.Modules) : (A ⊗ B) ⊗ (C ⊗ D) ≅ (A ⊗ C) ⊗ (B ⊗ D) :=
  α_ A B (C ⊗ D) ≪≫ whiskerLeftIso A ((α_ B C D).symm ≪≫ whiskerRightIso (β_ B C) D ≪≫ α_ C B D) ≪≫
    (α_ A C (B ⊗ D)).symm

/-- Reorders four tensor factors from `A, B, C, D` to `A, D, B, C`. -/
def shuffle' (A B C D : Y.Modules) : (A ⊗ B) ⊗ (C ⊗ D) ≅ (A ⊗ D) ⊗ (B ⊗ C) :=
  whiskerLeftIso (A ⊗ B) (β_ C D) ≪≫ shuffle A B D C

/-- The tensor product of the inverse module of `J` with the module of `K`. -/
abbrev pf (J K : Y.IdealSheafData) : Y.Modules := J.invModule ⊗ K.module

theorem nonempty_module_top_iso : Nonempty ((⊤ : Y.IdealSheafData).module ≅ 𝟙_ Y.Modules) := by
  obtain ⟨⟨e⟩, -⟩ := (isInvertible_top (X := Y)).nonempty_module_tensor_invModule_iso
  obtain ⟨μ⟩ := (isInvertible_top (X := Y)).nonempty_mul_module_iso_tensor (isInvertible_top (X :=
    Y))
  have hμ : (⊤ : Y.IdealSheafData).module ⊗ (⊤ : Y.IdealSheafData).module ≅ (⊤ :
    Y.IdealSheafData).module :=
    μ.symm ≪≫ eqToIso (congrArg Scheme.IdealSheafData.module (top_mul (⊤ : Y.IdealSheafData)))
  exact ⟨(ρ_ _).symm ≪≫ whiskerLeftIso _ e.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso hμ _ ≪≫ e⟩

theorem nonempty_invModule_top_iso : Nonempty ((⊤ : Y.IdealSheafData).invModule ≅ 𝟙_ Y.Modules) :=
  by
  obtain ⟨-, ⟨e⟩⟩ := (isInvertible_top (X := Y)).nonempty_module_tensor_invModule_iso
  obtain ⟨m⟩ := nonempty_module_top_iso (Y := Y)
  exact ⟨(ρ_ _).symm ≪≫ whiskerLeftIso _ m.symm ≪≫ e⟩

theorem nonempty_pf_top_top_iso : Nonempty (pf (⊤ : Y.IdealSheafData) ⊤ ≅ 𝟙_ Y.Modules) :=
  ((isInvertible_top (X := Y)).nonempty_module_tensor_invModule_iso).2

theorem IsInvertible.listProd {ι : Type v} (f : ι → Y.IdealSheafData) :
    ∀ (l : List ι), (∀ i ∈ l, (f i).IsInvertible) → (l.map f).prod.IsInvertible
  | [], _ => by
      simpa only [List.map_nil, List.prod_nil, one_eq_top] using (isInvertible_top (X := Y))
  | (i :: l), h => by
      rw [List.map_cons, List.prod_cons]
      exact (h i List.mem_cons_self).mul
        (IsInvertible.listProd f l (fun j hj => h j (List.mem_cons_of_mem i hj)))

theorem IsInvertible.finsetProd {ι : Type v} (f : ι → Y.IdealSheafData) (s : Finset ι)
    (h : ∀ i ∈ s, (f i).IsInvertible) : (∏ i ∈ s, f i).IsInvertible := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, one_eq_top] using (isInvertible_top (X := Y))
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (h a (Finset.mem_insert_self a s)).mul
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem nonempty_pf_mul_iso {J J' K K' : Y.IdealSheafData} (hJ : J.IsInvertible) (hJ' :
  J'.IsInvertible)
    (hK : K.IsInvertible) (hK' : K'.IsInvertible) :
    Nonempty (pf (J * J') (K * K') ≅ pf J K ⊗ pf J' K') := by
  obtain ⟨a⟩ := hJ.nonempty_mul_invModule_iso_tensor hJ'
  obtain ⟨b⟩ := hK.nonempty_mul_module_iso_tensor hK'
  exact ⟨(a ⊗ᵢ b) ≪≫ shuffle _ _ _ _⟩

/-- Reorders tensor factors and contracts the pair `B, D` using the given unit isomorphism. -/
def contract {A B C D : Y.Modules} (e : B ⊗ D ≅ 𝟙_ Y.Modules) : (A ⊗ B) ⊗ (C ⊗ D) ≅ A ⊗ C :=
  shuffle A B C D ≪≫ whiskerLeftIso _ e ≪≫ ρ_ _

theorem nonempty_pf_congr {J J' K K' : Y.IdealSheafData} (hJ : J.IsInvertible) (hJ' :
  J'.IsInvertible)
    (hK : K.IsInvertible) (hK' : K'.IsInvertible) (h : J * K' = J' * K) :
    Nonempty (pf J K ≅ pf J' K') := by
  obtain ⟨a⟩ := hJ.nonempty_mul_invModule_iso_tensor hK'
  obtain ⟨a'⟩ := hJ'.nonempty_mul_invModule_iso_tensor hK
  obtain ⟨-, ⟨eK⟩⟩ := hK.nonempty_module_tensor_invModule_iso
  obtain ⟨-, ⟨eK'⟩⟩ := hK'.nonempty_module_tensor_invModule_iso
  have c : J.invModule ⊗ K'.invModule ≅ J'.invModule ⊗ K.invModule :=
    a.symm ≪≫ eqToIso (congrArg Scheme.IdealSheafData.invModule h) ≪≫ a'
  have l : (J.invModule ⊗ K'.invModule) ⊗ (K.module ⊗ K'.module) ≅ pf J K :=
    contract eK'
  have r : (J'.invModule ⊗ K.invModule) ⊗ (K.module ⊗ K'.module) ≅ pf J' K' :=
    whiskerLeftIso _ (β_ _ _) ≪≫ contract eK
  exact ⟨l.symm ≪≫ whiskerRightIso c _ ≪≫ r⟩

variable {V : Type v}

/--
The iterated tensor product of inverse positive and ordinary negative ideal powers over a list.
-/
def twistL (P : V → Y.IdealSheafData) (D : V → ℤ) (l : List V) : Y.Modules :=
  l.foldr (fun v M => (P v ^ (D v).toNat).invModule ⊗ ((P v ^ (-(D v)).toNat).module ⊗ M)) (𝟙_
    Y.Modules)

@[scoped simp] theorem twistL_nil (P : V → Y.IdealSheafData) (D : V → ℤ) : twistL P D [] = 𝟙_
  Y.Modules := rfl

@[scoped simp] theorem twistL_cons (P : V → Y.IdealSheafData) (D : V → ℤ) (v : V) (l : List V) :
    twistL P D (v :: l) = (P v ^ (D v).toNat).invModule ⊗ ((P v ^ (-(D v)).toNat).module ⊗ twistL P
      D l) := rfl

theorem nonempty_twistL_iso_of_forall_eq (P P' : V → Y.IdealSheafData) (D : V → ℤ) :
    ∀ (l : List V), (∀ v ∈ l, P v = P' v) → Nonempty (twistL P D l ≅ twistL P' D l)
  | [], _ => ⟨(Iso.refl (𝟙_ Y.Modules) : twistL P D [] ≅ twistL P' D [])⟩
  | (v :: l), h => by
      obtain ⟨e⟩ := nonempty_twistL_iso_of_forall_eq P P' D l
        (fun w hw => h w (List.mem_cons_of_mem _ hw))
      have hv : P v = P' v := h v List.mem_cons_self
      refine ⟨?_⟩
      change (P v ^ (D v).toNat).invModule ⊗ ((P v ^ (-(D v)).toNat).module ⊗ twistL P D l) ≅
        (P' v ^ (D v).toNat).invModule ⊗ ((P' v ^ (-(D v)).toNat).module ⊗ twistL P' D l)
      exact eqToIso (congrArg (fun I : Y.IdealSheafData => (I ^ (D v).toNat).invModule) hv) ⊗ᵢ
        (eqToIso (congrArg (fun I : Y.IdealSheafData => (I ^ (-(D v)).toNat).module) hv) ⊗ᵢ e)

/-- The product of the positive ideal powers specified by `D` over the list `l`. -/
abbrev Jp (P : V → Y.IdealSheafData) (D : V → ℤ) (l : List V) : Y.IdealSheafData :=
  (l.map fun v => P v ^ (D v).toNat).prod
/-- The product of the negative ideal powers specified by `D` over the list `l`. -/
abbrev Jn (P : V → Y.IdealSheafData) (D : V → ℤ) (l : List V) : Y.IdealSheafData :=
  (l.map fun v => P v ^ (-(D v)).toNat).prod

theorem isInvertible_Jp (P : V → Y.IdealSheafData) (D : V → ℤ) (l : List V) (h : ∀ v ∈ l, (P
  v).IsInvertible) :
    (Jp P D l).IsInvertible :=
  IsInvertible.listProd _ l (fun v hv => (h v hv).pow _)
theorem isInvertible_Jn (P : V → Y.IdealSheafData) (D : V → ℤ) (l : List V) (h : ∀ v ∈ l, (P
  v).IsInvertible) :
    (Jn P D l).IsInvertible :=
  IsInvertible.listProd _ l (fun v hv => (h v hv).pow _)

theorem nonempty_twistL_iso_pf (P : V → Y.IdealSheafData) (D : V → ℤ) :
    ∀ (l : List V), (∀ v ∈ l, (P v).IsInvertible) → Nonempty (twistL P D l ≅ pf (Jp P D l) (Jn P D
      l))
  | [], _ => ⟨(nonempty_pf_top_top_iso (Y := Y)).some.symm⟩
  | (v :: l), h => by
      have hv : (P v).IsInvertible := h v List.mem_cons_self
      have hl : ∀ w ∈ l, (P w).IsInvertible := fun w hw => h w (List.mem_cons_of_mem _ hw)
      obtain ⟨e⟩ := nonempty_twistL_iso_pf P D l hl
      obtain ⟨m⟩ := nonempty_pf_mul_iso (hv.pow (D v).toNat) (isInvertible_Jp P D l hl)
        (hv.pow (-(D v)).toNat) (isInvertible_Jn P D l hl)
      refine ⟨whiskerLeftIso _ (whiskerLeftIso _ e) ≪≫ (α_ _ _ _).symm ≪≫ m.symm ≪≫ eqToIso ?_⟩
      simp only [Jp, Jn, List.map_cons, List.prod_cons]

theorem isInvertible_twistL (P : V → Y.IdealSheafData) (D : V → ℤ) :
    ∀ (l : List V), (∀ v ∈ l, (P v).IsInvertible) → Scheme.Modules.IsInvertible (twistL P D l)
  | [], _ => Scheme.Modules.isInvertible_unit Y
  | (v :: l), h => by
      have hv : (P v).IsInvertible := h v List.mem_cons_self
      rw [twistL_cons]
      exact (hv.pow _).isInvertible_invModule.tensor
        ((hv.pow _).isInvertible_module.tensor (isInvertible_twistL P D l (fun w hw => h w
          (List.mem_cons_of_mem _ hw))))

theorem nonempty_twistL_iso_unit_of_forall_eq_top (P : V → Y.IdealSheafData) (D : V → ℤ) :
    ∀ (l : List V), (∀ v ∈ l, P v = ⊤) → Nonempty (twistL P D l ≅ 𝟙_ Y.Modules)
  | [], _ => ⟨Iso.refl _⟩
  | (v :: l), h => by
      obtain ⟨e⟩ := nonempty_twistL_iso_unit_of_forall_eq_top P D l
        (fun w hw => h w (List.mem_cons_of_mem _ hw))
      obtain ⟨a⟩ := nonempty_invModule_top_iso (Y := Y)
      obtain ⟨b⟩ := nonempty_module_top_iso (Y := Y)
      have hv : P v = ⊤ := h v List.mem_cons_self
      have ha : (P v ^ (D v).toNat).invModule ≅ 𝟙_ Y.Modules :=
        eqToIso (by rw [hv, ← one_eq_top, one_pow]) ≪≫ a
      have hb : (P v ^ (-(D v)).toNat).module ≅ 𝟙_ Y.Modules :=
        eqToIso (by rw [hv, ← one_eq_top, one_pow]) ≪≫ b
      exact ⟨(ha ⊗ᵢ (hb ⊗ᵢ e)) ≪≫ whiskerLeftIso _ (λ_ _) ≪≫ λ_ _⟩

theorem comap_pow {Y' : Scheme.{u}} (I : Y.IdealSheafData) (f : Y' ⟶ Y) :
    ∀ n : ℕ, (I ^ n).comap f = I.comap f ^ n
  | 0 => by rw [pow_zero, pow_zero, one_eq_top, one_eq_top, comap_top]
  | (n + 1) => by rw [pow_succ, pow_succ, comap_mul, comap_pow I f n]

theorem nonempty_pullback_twistL_iso {Y' : Scheme.{u}} (f : Y' ⟶ Y) (P : V → Y.IdealSheafData)
    (Q : V → Y'.IdealSheafData) (D : V → ℤ) :
    ∀ (l : List V), (∀ v ∈ l, (P v).IsInvertible ∧ (P v).comap f = Q v ∧ (Q v).IsInvertible) →
      Nonempty ((Scheme.Modules.pullback f).obj (twistL P D l) ≅ twistL Q D l)
  | [], _ => ⟨Scheme.Modules.pullbackTensorUnitObjIso f⟩
  | (v :: l), h => by
      obtain ⟨hP, hPQ, hQ⟩ := h v List.mem_cons_self
      obtain ⟨e⟩ := nonempty_pullback_twistL_iso f P Q D l
        (fun w hw => h w (List.mem_cons_of_mem _ hw))
      have hc : ∀ n : ℕ, ((P v ^ n).comap f) = Q v ^ n := fun n => by rw [comap_pow, hPQ]
      have hc' : ∀ n : ℕ, ((P v ^ n).comap f).IsInvertible := fun n => by rw [hc]; exact hQ.pow n
      have em : (Scheme.Modules.pullback f).obj ((P v ^ (-(D v)).toNat).module) ≅ (Q v ^ (-(D
        v)).toNat).module := by
        have : IsIso ((P v ^ (-(D v)).toNat).pullbackModuleComparison f) :=
          (hP.pow (-(D v)).toNat).isIso_pullbackModuleComparison f (hc' _)
        exact asIso ((P v ^ (-(D v)).toNat).pullbackModuleComparison f) ≪≫
          eqToIso (congrArg Scheme.IdealSheafData.module (hc _))
      obtain ⟨ei0⟩ := (hP.pow (D v).toNat).nonempty_pullback_invModule_iso f (hc' _)
      have ei : (Scheme.Modules.pullback f).obj ((P v ^ (D v).toNat).invModule) ≅ (Q v ^ (D
        v).toNat).invModule :=
        ei0 ≪≫ eqToIso (congrArg Scheme.IdealSheafData.invModule (hc _))
      refine ⟨?_⟩
      change (Scheme.Modules.pullback f).obj ((P v ^ (D v).toNat).invModule ⊗ ((P v ^ (-(D
        v)).toNat).module ⊗ twistL P D l)) ≅
        (Q v ^ (D v).toNat).invModule ⊗ ((Q v ^ (-(D v)).toNat).module ⊗ twistL Q D l)
      exact Scheme.Modules.pullbackTensorObjIso f _ _ ≪≫
        (ei ⊗ᵢ (Scheme.Modules.pullbackTensorObjIso f _ _ ≪≫ (em ⊗ᵢ e)))

open Classical in
theorem Jp_toList_eq (P : V → Y.IdealSheafData) (D : V →₀ ℤ) (s : Finset V) (hs : D.support ⊆ s) :
    Jp P D D.support.toList = ∏ v ∈ s, P v ^ (D v).toNat := by
  rw [Jp, Finset.prod_map_toList]
  refine Finset.prod_subset hs (fun v _ hv => ?_)
  rw [Finsupp.notMem_support_iff.mp hv, Int.toNat_zero, pow_zero]

open Classical in
theorem Jn_toList_eq (P : V → Y.IdealSheafData) (D : V →₀ ℤ) (s : Finset V) (hs : D.support ⊆ s) :
    Jn P D D.support.toList = ∏ v ∈ s, P v ^ (-(D v)).toNat := by
  rw [Jn, Finset.prod_map_toList]
  refine Finset.prod_subset hs (fun v _ hv => ?_)
  rw [Finsupp.notMem_support_iff.mp hv, neg_zero, Int.toNat_zero, pow_zero]

/-- The tensor product of ideal powers over the finite support of the divisor coefficients. -/
abbrev twist (P : V → Y.IdealSheafData) (D : V →₀ ℤ) : Y.Modules := twistL P D D.support.toList

open Classical in
theorem nonempty_twist_add_iso (P : V → Y.IdealSheafData) (D D' : V →₀ ℤ)
    (h : ∀ v ∈ D.support ∪ D'.support, (P v).IsInvertible) :
    Nonempty (twist P (D + D') ≅ twist P D ⊗ twist P D') := by
  set s := D.support ∪ D'.support with hs_def
  have hD : D.support ⊆ s := Finset.subset_union_left
  have hD' : D'.support ⊆ s := Finset.subset_union_right
  have hDD' : (D + D').support ⊆ s := Finsupp.support_add
  have hinv : ∀ (E : V →₀ ℤ), E.support ⊆ s → ∀ v ∈ E.support.toList, (P v).IsInvertible :=
    fun E hE v hv => h v (hE (Finset.mem_toList.mp hv))
  have hPs : ∀ (g : V → ℕ), (∏ v ∈ s, P v ^ g v).IsInvertible :=
    fun g => IsInvertible.finsetProd _ s (fun v hv => (h v hv).pow _)
  obtain ⟨e⟩ := nonempty_twistL_iso_pf P (⇑(D + D')) (D + D').support.toList (hinv _ hDD')
  obtain ⟨e₁⟩ := nonempty_twistL_iso_pf P D D.support.toList (hinv _ hD)
  obtain ⟨e₂⟩ := nonempty_twistL_iso_pf P D' D'.support.toList (hinv _ hD')
  rw [Jp_toList_eq P _ s hDD', Jn_toList_eq P _ s hDD'] at e
  rw [Jp_toList_eq P _ s hD, Jn_toList_eq P _ s hD] at e₁
  rw [Jp_toList_eq P _ s hD', Jn_toList_eq P _ s hD'] at e₂
  have key : (∏ v ∈ s, P v ^ ((D + D') v).toNat) * ((∏ v ∈ s, P v ^ (-(D v)).toNat) * ∏ v ∈ s, P v
    ^ (-(D' v)).toNat) =
      ((∏ v ∈ s, P v ^ (D v).toNat) * ∏ v ∈ s, P v ^ (D' v).toNat) * ∏ v ∈ s, P v ^ (-((D + D')
        v)).toNat := by
    simp only [← Finset.prod_mul_distrib, ← pow_add]
    refine Finset.prod_congr rfl (fun v _ => ?_)
    congr 1
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega
  obtain ⟨c⟩ := nonempty_pf_congr (hPs _) ((hPs _).mul (hPs _)) (hPs _) ((hPs _).mul (hPs _)) key
  obtain ⟨m⟩ := nonempty_pf_mul_iso (hPs fun v => (D v).toNat) (hPs fun v => (D' v).toNat)
    (hPs fun v => (-(D v)).toNat) (hPs fun v => (-(D' v)).toNat)
  exact ⟨e ≪≫ c ≪≫ m ≪≫ (e₁.symm ⊗ᵢ e₂.symm)⟩

theorem twist_zero (P : V → Y.IdealSheafData) : twist P (0 : V →₀ ℤ) = 𝟙_ Y.Modules := by
  simp only [twist, Finsupp.support_zero, Finset.toList_empty, twistL_nil]

theorem isInvertible_twist (P : V → Y.IdealSheafData) (D : V →₀ ℤ) (h : ∀ v ∈ D.support, (P
  v).IsInvertible) :
    Scheme.Modules.IsInvertible (twist P D) :=
  isInvertible_twistL P D _ (fun v hv => h v (Finset.mem_toList.mp hv))

open Classical in
theorem nonempty_twist_single_sub_single_iso (P : V → Y.IdealSheafData) (u w : V)
    (hu : (P u).IsInvertible) (hw : (P w).IsInvertible) :
    Nonempty (twist P (Finsupp.single u 1 - Finsupp.single w 1) ≅ (P u).invModule ⊗ (P w).module)
      := by
  set D : V →₀ ℤ := Finsupp.single u 1 - Finsupp.single w 1 with hD
  have hsupp : D.support ⊆ {u, w} := by
    intro v hv
    have h := Finsupp.support_sub hv
    simp only [Finset.mem_union] at h
    rcases h with h | h
    · exact Finset.mem_insert.mpr
        (Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h)))
    · exact Finset.mem_insert_of_mem (Finsupp.support_single_subset h)
  have hinv : ∀ v ∈ D.support.toList, (P v).IsInvertible := by
    intro v hv
    have := hsupp (Finset.mem_toList.mp hv)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> assumption
  have hPs : ∀ (g : V → ℕ), (∏ v ∈ ({u, w} : Finset V), P v ^ g v).IsInvertible := by
    intro g
    refine IsInvertible.finsetProd _ _ (fun v hv => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> exact IsInvertible.pow ‹_› _
  obtain ⟨e⟩ := nonempty_twistL_iso_pf P (⇑D) D.support.toList hinv
  rw [Jp_toList_eq P D {u, w} hsupp, Jn_toList_eq P D {u, w} hsupp] at e
  have key : (∏ v ∈ ({u, w} : Finset V), P v ^ (D v).toNat) * P w = P u * ∏ v ∈ ({u, w} : Finset
    V), P v ^ (-(D v)).toNat := by
    by_cases huw : u = w
    · subst huw
      simp [hD]
    · rw [Finset.prod_pair huw, Finset.prod_pair huw]
      simp [hD, huw, Ne.symm huw]
  obtain ⟨c⟩ := nonempty_pf_congr (hPs _) hu (hPs _) hw key
  exact ⟨e ≪≫ c⟩

open _root_.AlgebraicGeometry.Scheme.IdealSheafData

theorem nonempty_pullback_pf_iso {Y' : Scheme.{u}} (f : Y' ⟶ Y) {J K : Y.IdealSheafData}
    (hJ : J.IsInvertible) (hK : K.IsInvertible) (hJ' : (J.comap f).IsInvertible) (hK' : (K.comap
      f).IsInvertible) :
    Nonempty ((Scheme.Modules.pullback f).obj (pf J K) ≅ pf (J.comap f) (K.comap f)) := by
  obtain ⟨ei⟩ := hJ.nonempty_pullback_invModule_iso f hJ'
  have := hK.isIso_pullbackModuleComparison f hK'
  exact ⟨Scheme.Modules.pullbackTensorObjIso f _ _ ≪≫ (ei ⊗ᵢ asIso (K.pullbackModuleComparison f))⟩

/-- The iterated tensor product using separately specified positive and negative exponents. -/
def twistL₂ {ι : Type v} (P : ι → Y.IdealSheafData) (pos neg : ι → ℕ) (l : List ι) : Y.Modules :=
  l.foldr (fun i M => (P i ^ pos i).invModule ⊗ ((P i ^ neg i).module ⊗ M)) (𝟙_ Y.Modules)

@[scoped simp] theorem twistL₂_nil {ι : Type v} (P : ι → Y.IdealSheafData) (pos neg : ι → ℕ) :
    twistL₂ P pos neg [] = 𝟙_ Y.Modules := rfl
@[scoped simp] theorem twistL₂_cons {ι : Type v} (P : ι → Y.IdealSheafData) (pos neg : ι → ℕ) (i :
  ι) (l : List ι) :
    twistL₂ P pos neg (i :: l) = (P i ^ pos i).invModule ⊗ ((P i ^ neg i).module ⊗ twistL₂ P pos
      neg l) := rfl

/-- The product of ideal powers with the specified positive exponents over the list. -/
abbrev Jp₂ {ι : Type v} (P : ι → Y.IdealSheafData) (pos : ι → ℕ) (l : List ι) : Y.IdealSheafData :=
  (l.map fun i => P i ^ pos i).prod

theorem isInvertible_Jp₂ {ι : Type v} (P : ι → Y.IdealSheafData) (pos : ι → ℕ) (l : List ι)
    (h : ∀ i ∈ l, (P i).IsInvertible) : (Jp₂ P pos l).IsInvertible :=
  IsInvertible.listProd _ l (fun i hi => (h i hi).pow _)

theorem nonempty_twistL₂_iso_pf {ι : Type v} (P : ι → Y.IdealSheafData) (pos neg : ι → ℕ) :
    ∀ (l : List ι), (∀ i ∈ l, (P i).IsInvertible) → Nonempty (twistL₂ P pos neg l ≅ pf (Jp₂ P pos
      l) (Jp₂ P neg l))
  | [], _ => ⟨(nonempty_pf_top_top_iso (Y := Y)).some.symm⟩
  | (i :: l), h => by
      have hi : (P i).IsInvertible := h i List.mem_cons_self
      have hl : ∀ w ∈ l, (P w).IsInvertible := fun w hw => h w (List.mem_cons_of_mem _ hw)
      obtain ⟨e⟩ := nonempty_twistL₂_iso_pf P pos neg l hl
      obtain ⟨m⟩ := nonempty_pf_mul_iso (hi.pow (pos i)) (isInvertible_Jp₂ P pos l hl)
        (hi.pow (neg i)) (isInvertible_Jp₂ P neg l hl)
      refine ⟨whiskerLeftIso _ (whiskerLeftIso _ e) ≪≫ (α_ _ _ _).symm ≪≫ m.symm ≪≫ eqToIso ?_⟩
      simp only [Jp₂, List.map_cons, List.prod_cons]

theorem isInvertible_twistL₂ {ι : Type v} (P : ι → Y.IdealSheafData) (pos neg : ι → ℕ) :
    ∀ (l : List ι), (∀ i ∈ l, (P i).IsInvertible) → Scheme.Modules.IsInvertible (twistL₂ P pos neg
      l)
  | [], _ => Scheme.Modules.isInvertible_unit Y
  | (i :: l), h => by
      have hi : (P i).IsInvertible := h i List.mem_cons_self
      rw [twistL₂_cons]
      exact (hi.pow _).isInvertible_invModule.tensor
        ((hi.pow _).isInvertible_module.tensor (isInvertible_twistL₂ P pos neg l (fun w hw => h w
          (List.mem_cons_of_mem _ hw))))

theorem nonempty_pullback_top_module_iso {Y' : Scheme.{u}} (g : Y' ⟶ Y) :
    Nonempty ((Scheme.Modules.pullback g).obj (⊤ : Y.IdealSheafData).module ≅ (⊤ :
      Y'.IdealSheafData).module) := by
  obtain ⟨a⟩ := nonempty_module_top_iso (Y := Y)
  obtain ⟨b⟩ := nonempty_module_top_iso (Y := Y')
  exact ⟨(Scheme.Modules.pullback g).mapIso a ≪≫ Scheme.Modules.pullbackTensorUnitObjIso g ≪≫
    b.symm⟩

theorem nonempty_pullback_pow_module_iso {Y' : Scheme.{u}} (g : Y' ⟶ Y) {K : Y.IdealSheafData} {L :
  Y'.IdealSheafData}
    (hK : K.IsInvertible) (hL : L.IsInvertible) (em : Nonempty ((Scheme.Modules.pullback g).obj
      K.module ≅ L.module)) :
    ∀ n : ℕ, Nonempty ((Scheme.Modules.pullback g).obj (K ^ n).module ≅ (L ^ n).module)
  | 0 => by
      rw [pow_zero, pow_zero, one_eq_top, one_eq_top]
      exact nonempty_pullback_top_module_iso g
  | (n + 1) => by
      obtain ⟨e⟩ := nonempty_pullback_pow_module_iso g hK hL em n
      obtain ⟨a⟩ := (hK.pow n).nonempty_mul_module_iso_tensor hK
      obtain ⟨b⟩ := (hL.pow n).nonempty_mul_module_iso_tensor hL
      rw [pow_succ, pow_succ]
      exact ⟨(Scheme.Modules.pullback g).mapIso a ≪≫ Scheme.Modules.pullbackTensorObjIso g _ _ ≪≫
        (e ⊗ᵢ em.some) ≪≫ b.symm⟩

theorem nonempty_pullback_listProd_module_iso {Y' : Scheme.{u}} (g : Y' ⟶ Y) {ι : Type v}
    (K : ι → Y.IdealSheafData) (L : ι → Y'.IdealSheafData)
    (hK : ∀ i, (K i).IsInvertible) (hL : ∀ i, (L i).IsInvertible)
    (em : ∀ i, Nonempty ((Scheme.Modules.pullback g).obj (K i).module ≅ (L i).module)) (n : ι → ℕ) :
    ∀ l : List ι, Nonempty ((Scheme.Modules.pullback g).obj (l.map fun i => K i ^ n i).prod.module ≅
      (l.map fun i => L i ^ n i).prod.module)
  | [] => by
      simpa only [List.map_nil, List.prod_nil, one_eq_top] using
        nonempty_pullback_top_module_iso (Y := Y) g
  | (i :: l) => by
      obtain ⟨e⟩ := nonempty_pullback_listProd_module_iso g K L hK hL em n l
      obtain ⟨p⟩ := nonempty_pullback_pow_module_iso g (hK i) (hL i) (em i) (n i)
      obtain ⟨a⟩ := ((hK i).pow (n i)).nonempty_mul_module_iso_tensor
        (IsInvertible.listProd _ l (fun j _ => (hK j).pow _))
      obtain ⟨b⟩ := ((hL i).pow (n i)).nonempty_mul_module_iso_tensor
        (IsInvertible.listProd _ l (fun j _ => (hL j).pow _))
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
      exact ⟨(Scheme.Modules.pullback g).mapIso a ≪≫ Scheme.Modules.pullbackTensorObjIso g _ _ ≪≫
        (p ⊗ᵢ e) ≪≫ b.symm⟩

theorem nonempty_pullback_invModule_iso_of_module_iso {Y' : Scheme.{u}} (g : Y' ⟶ Y) {J :
  Y.IdealSheafData} {J' : Y'.IdealSheafData}
    (hJ : J.IsInvertible) (em : Nonempty ((Scheme.Modules.pullback g).obj J.module ≅ J'.module)) :
    Nonempty ((Scheme.Modules.pullback g).obj J.invModule ≅ J'.invModule) := by
  obtain ⟨d⟩ := AlgebraicGeometry.Scheme.Modules.IsInvertible.pullback_dual g hJ.isInvertible_module
  exact ⟨d ≪≫ Scheme.Modules.dualMapIso em.some⟩

theorem nonempty_pullback_pf_iso_of_module_iso {Y' : Scheme.{u}} (g : Y' ⟶ Y) {J K :
  Y.IdealSheafData} {J' K' : Y'.IdealSheafData}
    (hJ : J.IsInvertible) (eJ : Nonempty ((Scheme.Modules.pullback g).obj J.module ≅ J'.module))
    (eK : Nonempty ((Scheme.Modules.pullback g).obj K.module ≅ K'.module)) :
    Nonempty ((Scheme.Modules.pullback g).obj (pf J K) ≅ pf J' K') := by
  obtain ⟨a⟩ := nonempty_pullback_invModule_iso_of_module_iso g hJ eJ
  exact ⟨Scheme.Modules.pullbackTensorObjIso g _ _ ≪≫ (a ⊗ᵢ eK.some)⟩

theorem nonempty_foldr_pow_module_iso_listProd_module {W : Type v} (P : W → Y.IdealSheafData) (e :
  W → ℕ)
    (h : ∀ w, (P w).IsInvertible) :
    ∀ l : List W, Nonempty (l.foldr (fun w N => ((P w) ^ (e w)).module ⊗ N) (𝟙_ Y.Modules) ≅
      (l.map fun w => P w ^ e w).prod.module)
  | [] => ⟨(nonempty_module_top_iso (Y := Y)).some.symm ≪≫
      eqToIso (by rw [List.map_nil, List.prod_nil, one_eq_top])⟩
  | (w :: l) => by
      obtain ⟨ih⟩ := nonempty_foldr_pow_module_iso_listProd_module P e h l
      obtain ⟨m⟩ := ((h w).pow (e w)).nonempty_mul_module_iso_tensor (IsInvertible.listProd _ l
        (fun j _ => (h j).pow _))
      rw [List.foldr_cons, List.map_cons, List.prod_cons]
      exact ⟨whiskerLeftIso _ ih ≪≫ m.symm⟩

theorem nonempty_pullback_twistL₂_iso {Y' : Scheme.{u}} (f : Y' ⟶ Y) {ι : Type v} (P : ι →
  Y.IdealSheafData)
    (Q : ι → Y'.IdealSheafData) (pos neg : ι → ℕ) :
    ∀ (l : List ι), (∀ i ∈ l, (P i).IsInvertible ∧ (P i).comap f = Q i ∧ (Q i).IsInvertible) →
      Nonempty ((Scheme.Modules.pullback f).obj (twistL₂ P pos neg l) ≅ twistL₂ Q pos neg l)
  | [], _ => ⟨Scheme.Modules.pullbackTensorUnitObjIso f⟩
  | (i :: l), h => by
      obtain ⟨hP, hPQ, hQ⟩ := h i List.mem_cons_self
      obtain ⟨e⟩ := nonempty_pullback_twistL₂_iso f P Q pos neg l
        (fun w hw => h w (List.mem_cons_of_mem _ hw))
      have hc : ∀ n : ℕ, ((P i ^ n).comap f) = Q i ^ n := fun n => by rw [comap_pow, hPQ]
      have hc' : ∀ n : ℕ, ((P i ^ n).comap f).IsInvertible := fun n => by rw [hc]; exact hQ.pow n
      have em : (Scheme.Modules.pullback f).obj ((P i ^ neg i).module) ≅ (Q i ^ neg i).module := by
        have : IsIso ((P i ^ neg i).pullbackModuleComparison f) :=
          (hP.pow (neg i)).isIso_pullbackModuleComparison f (hc' _)
        exact asIso ((P i ^ neg i).pullbackModuleComparison f) ≪≫ eqToIso (congrArg
          Scheme.IdealSheafData.module (hc _))
      obtain ⟨ei0⟩ := (hP.pow (pos i)).nonempty_pullback_invModule_iso f (hc' _)
      have ei : (Scheme.Modules.pullback f).obj ((P i ^ pos i).invModule) ≅ (Q i ^ pos i).invModule
        :=
        ei0 ≪≫ eqToIso (congrArg Scheme.IdealSheafData.invModule (hc _))
      refine ⟨?_⟩
      change (Scheme.Modules.pullback f).obj ((P i ^ pos i).invModule ⊗ ((P i ^ neg i).module ⊗
        twistL₂ P pos neg l)) ≅
        (Q i ^ pos i).invModule ⊗ ((Q i ^ neg i).module ⊗ twistL₂ Q pos neg l)
      exact Scheme.Modules.pullbackTensorObjIso f _ _ ≪≫ (ei ⊗ᵢ
        (Scheme.Modules.pullbackTensorObjIso f _ _ ≪≫ (em ⊗ᵢ e)))

theorem ker_comp_comap_of_isIso {T P P' : Scheme.{u}} (a : T ⟶ P') [IsClosedImmersion a] (e : P' ⟶
  P) [IsIso e] :
    (a ≫ e).ker.comap e = a.ker := by
  rw [← ker_fst_of_isClosedImmersion (a ≫ e) e]
  let l : T ⟶ pullback e (a ≫ e) :=
    pullback.lift a (𝟙 T) (Category.id_comp (a ≫ e)).symm
  have hl : l ≫ pullback.fst e (a ≫ e) = a := pullback.lift_fst _ _ _
  have hs : l ≫ pullback.snd e (a ≫ e) = 𝟙 T := pullback.lift_snd _ _ _
  have : IsIso (l ≫ pullback.snd e (a ≫ e)) := by
    rw [hs]
    infer_instance
  have : IsIso l := IsIso.of_isIso_comp_right l (pullback.snd e (a ≫ e))
  rw [← Scheme.Hom.ker_comp_of_isIso l (pullback.fst e (a ≫ e)), hl]

end K6H8.Tw

namespace K6H8

open Tw

open _root_.AlgebraicCurve
open _root_.NeronModelInfra
open _root_.AlgebraicGeometry.Scheme.IdealSheafData

/-- The point ideal associated to the place `W` on the identity base change of the curve model. -/
abbrev placeIdeal {k : Type u} [Field k] [IsAlgClosed k] {F : Type v} [Field F] [Algebra k F] (M :
  CurveModel k F) (W : Place k F) :
    (pullback M.toBase (𝟙 (Spec (CommRingCat.of k)))).IdealSheafData :=
  (RelEffCartierDiv.ofPoint M.toBase (M.pointEquivPlace.symm W).1 (M.pointEquivPlace.symm W).2).I

theorem isInvertible_placeIdeal {k : Type u} [Field k] [IsAlgClosed k] {F : Type v} [Field F]
  [Algebra k F] (M : CurveModel k F) (W : Place k F) :
    (placeIdeal M W).IsInvertible :=
  RelEffCartierDiv.isInvertible_I _

open Classical in
theorem nonempty_pullback_twistL₂_ofPoint_iso_twist
    {k : Type u} [Field k] [IsAlgClosed k]
    {F : Type v} [Field F] [Algebra k F] [HasPrincipalDivisors k F] {F' : Type v} [Field F']
      [Algebra k F'] [HasPrincipalDivisors k F']
    (M : CurveModel k F) (M' : CurveModel k F')
    (φ : F →ₐ[k] F') (hφ : φ.toRingHom.IsIntegral)
    (g : M'.C ⟶ M.C) (hg : g ≫ M.toBase = M'.toBase)
    (hgφ : ∀ x' : {q : Spec (CommRingCat.of k) ⟶ M'.C // q ≫ M'.toBase = 𝟙 _},
      M.pointEquivPlace ⟨x'.1 ≫ g, by rw [Category.assoc, hg]; exact x'.2⟩ = (M'.pointEquivPlace
        x').restrictAlong φ hφ)
    (gk : pullback M'.toBase (𝟙 (Spec (CommRingCat.of k))) ⟶ pullback M.toBase (𝟙 (Spec
      (CommRingCat.of k))))
    (hgk₁ : gk ≫ pullback.fst _ _ = pullback.fst _ _ ≫ g) (hgk₂ : gk ≫ pullback.snd _ _ =
      pullback.snd _ _)
    {n : ℕ} (x : Fin n → {q : Spec (CommRingCat.of k) ⟶ M.C // q ≫ M.toBase = 𝟙 _}) (pos neg : Fin
      n → ℕ)
    (Dbar : Divisor k F')
    (hDbar : ∀ W : Place k F', Dbar W = (Place.ramificationIndexAlong φ W : ℤ) *
      ∑ i, (if M.pointEquivPlace (x i) = W.restrictAlong φ hφ then ((pos i : ℤ) - (neg i : ℤ)) else
        0)) :
    Nonempty ((Scheme.Modules.pullback gk).obj
        (twistL₂ (fun i => (RelEffCartierDiv.ofPoint M.toBase (x i).1 (x i).2).I) pos neg
          (List.finRange n)) ≅
      twist (placeIdeal M') Dbar) := by
  set K : Fin n → (pullback M.toBase (𝟙 (Spec (CommRingCat.of k)))).IdealSheafData :=
    fun i => (RelEffCartierDiv.ofPoint M.toBase (x i).1 (x i).2).I with hK
  have hKinv : ∀ i, (K i).IsInvertible := fun i => RelEffCartierDiv.isInvertible_I _
  let fib : Fin n → Finset (Place k F') := fun i => Place.fiberAlong φ hφ (M.pointEquivPlace (x i))
  let e : Place k F' → ℕ := fun W => Place.ramificationIndexAlong φ W
  let L : Fin n → (pullback M'.toBase (𝟙 (Spec (CommRingCat.of k)))).IdealSheafData :=
    fun i => ((fib i).toList.map fun W => placeIdeal M' W ^ e W).prod
  have hLinv : ∀ i, (L i).IsInvertible := fun i =>
    IsInvertible.listProd _ _ (fun W _ => (isInvertible_placeIdeal M' W).pow _)
  have em : ∀ i, Nonempty ((Scheme.Modules.pullback gk).obj (K i).module ≅ (L i).module) := by
    intro i
    obtain ⟨c⟩ := pullback_pointModule_iso_ramification_of_pointEquivPlace_comp_eq_restrictAlong
      M M' φ hφ g hg hgφ gk hgk₁ hgk₂ (x i)
    obtain ⟨f⟩ := nonempty_foldr_pow_module_iso_listProd_module (placeIdeal M') e
      (isInvertible_placeIdeal M') (fib i).toList
    have f' : ((Place.fiberAlong φ hφ (M.pointEquivPlace (x i))).toList.foldr
        (fun W N => ((RelEffCartierDiv.ofPoint M'.toBase (M'.pointEquivPlace.symm W).1
          (M'.pointEquivPlace.symm W).2).I ^
          (Place.ramificationIndexAlong φ W)).module ⊗ N)
        (𝟙_ (pullback M'.toBase (𝟙 (Spec (CommRingCat.of k)))).Modules)) ≅ (L i).module := f
    exact ⟨c ≪≫ f'⟩
  obtain ⟨t₁⟩ := nonempty_twistL₂_iso_pf K pos neg (List.finRange n) (fun i _ => hKinv i)
  obtain ⟨pP⟩ := nonempty_pullback_listProd_module_iso gk K L hKinv hLinv em pos (List.finRange n)
  obtain ⟨pN⟩ := nonempty_pullback_listProd_module_iso gk K L hKinv hLinv em neg (List.finRange n)
  obtain ⟨t₂⟩ := nonempty_pullback_pf_iso_of_module_iso gk (isInvertible_Jp₂ K pos _ (fun i _ =>
    hKinv i)) ⟨pP⟩ ⟨pN⟩
  let S : Finset (Place k F') := Dbar.support ∪ Finset.univ.biUnion fib
  have hsuppS : Dbar.support ⊆ S := Finset.subset_union_left
  have hfibS : ∀ i, fib i ⊆ S := fun i => (Finset.subset_biUnion_of_mem fib (Finset.mem_univ
    i)).trans Finset.subset_union_right
  have hinvS : ∀ v ∈ Dbar.support.toList, (placeIdeal M' v).IsInvertible := fun v _ =>
    isInvertible_placeIdeal M' v
  obtain ⟨t₃⟩ := nonempty_twistL_iso_pf (placeIdeal M') (⇑Dbar) Dbar.support.toList hinvS
  rw [Jp_toList_eq _ Dbar S hsuppS, Jn_toList_eq _ Dbar S hsuppS] at t₃
  have hPs : ∀ (c : Place k F' → ℕ), (∏ W ∈ S, placeIdeal M' W ^ c W).IsInvertible :=
    fun c => IsInvertible.finsetProd _ S (fun W _ => (isInvertible_placeIdeal M' W).pow _)
  have hprod : ∀ (m : Fin n → ℕ), ((List.finRange n).map fun i => L i ^ m i).prod =
      ∏ W ∈ S, placeIdeal M' W ^ (∑ i, if W ∈ fib i then e W * m i else 0) := by
    intro m
    rw [← Fin.prod_univ_def]
    have h1 : ∀ i, L i ^ m i = ∏ W ∈ S, (if W ∈ fib i then placeIdeal M' W ^ (e W * m i) else 1) :=
      by
      intro i
      have hL : L i = ∏ W ∈ fib i, placeIdeal M' W ^ e W := by simp only [L, Finset.prod_map_toList]
      rw [hL, ← Finset.prod_pow, ← Finset.prod_filter]
      have hS : S.filter (· ∈ fib i) = fib i := by
        rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hfibS i)]
      rw [hS]
      refine Finset.prod_congr rfl (fun W _ => ?_)
      rw [pow_mul]
    simp_rw [h1]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl (fun W _ => ?_)
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    split_ifs <;> simp only [pow_zero]
  have key : ((List.finRange n).map fun i => L i ^ pos i).prod * (∏ W ∈ S, placeIdeal M' W ^
    (-(Dbar W)).toNat) =
      (∏ W ∈ S, placeIdeal M' W ^ (Dbar W).toNat) * ((List.finRange n).map fun i => L i ^ neg
        i).prod := by
    rw [hprod pos, hprod neg, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun W _ => ?_)
    rw [← pow_add, ← pow_add]
    congr 1
    have hW := hDbar W
    have hfibW : ∀ i, (W ∈ fib i ↔ M.pointEquivPlace (x i) = W.restrictAlong φ hφ) := fun i => by
      simp only [fib, Place.mem_fiberAlong]; exact eq_comm
    have hsum : (Dbar W : ℤ) = (∑ i, if W ∈ fib i then ((e W * pos i : ℕ) : ℤ) else 0) - (∑ i, if W
      ∈ fib i then ((e W * neg i : ℕ) : ℤ) else 0) := by
      rw [hW, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases h : W ∈ fib i
      · have h' : M.pointEquivPlace (x i) = W.restrictAlong φ hφ := (hfibW i).mp h
        rw [ite_eq_left h', ite_eq_left h, ite_eq_left h]; push_cast; ring
      · have h' : ¬ M.pointEquivPlace (x i) = W.restrictAlong φ hφ := fun hh => h ((hfibW i).mpr hh)
        rw [ite_eq_right h', ite_eq_right h, ite_eq_right h, mul_zero, sub_self]
    have hcast : ∀ (m : Fin n → ℕ), ((∑ i, if W ∈ fib i then e W * m i else 0 : ℕ) : ℤ) = ∑ i, if W
      ∈ fib i then ((e W * m i : ℕ) : ℤ) else 0 := by
      intro m
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs <;> rfl
    have hc1 := hcast pos
    have hc2 := hcast neg
    have h2 : ((Dbar W).toNat : ℤ) - ((-(Dbar W)).toNat : ℤ) = Dbar W := Int.toNat_sub_toNat_neg _
    omega
  have hJ' : (((List.finRange n).map fun i => L i ^ pos i).prod).IsInvertible :=
    IsInvertible.listProd _ _ (fun i _ => (hLinv i).pow _)
  have hK' : (((List.finRange n).map fun i => L i ^ neg i).prod).IsInvertible :=
    IsInvertible.listProd _ _ (fun i _ => (hLinv i).pow _)
  obtain ⟨c⟩ := nonempty_pf_congr hJ' (hPs _) hK' (hPs _) key
  exact ⟨(Scheme.Modules.pullback gk).mapIso t₁ ≪≫ t₂ ≪≫ c ≪≫ t₃.symm⟩

end K6H8
end
end AlgebraicCurves.Models.Proofs.PointDivisorFoldPullback

namespace AlgebraicCurve.CurveModel
noncomputable section

open _root_.AlgebraicCurves.Models.Proofs.PointDivisorFoldPullback
universe u v
open _root_.CategoryTheory
open _root_.CategoryTheory.Limits
open _root_.CategoryTheory.MonoidalCategory
open _root_.AlgebraicGeometry


open AlgebraicCurve in
open Classical in
theorem pullback_pointDivisor_foldr_iso_of_pointEquivPlace_comp_eq_restrictAlong
    {k : Type u} [Field k] [IsAlgClosed k]
    {F : Type v} [Field F] [Algebra k F] [HasPrincipalDivisors k F] {F' : Type v} [Field F']
      [Algebra k F'] [HasPrincipalDivisors k F']
    (M : CurveModel k F) (M' : CurveModel k F')
    (φ : F →ₐ[k] F') (hφ : φ.toRingHom.IsIntegral)
    (g : M'.C ⟶ M.C) (hg : g ≫ M.toBase = M'.toBase)
    (hgφ : ∀ x' : {q : Spec (CommRingCat.of k) ⟶ M'.C // q ≫ M'.toBase = 𝟙 _},
      M.pointEquivPlace ⟨x'.1 ≫ g, by rw [Category.assoc, hg]; exact x'.2⟩ = (M'.pointEquivPlace
        x').restrictAlong φ hφ)
    (gk : pullback M'.toBase (𝟙 (Spec (CommRingCat.of k))) ⟶ pullback M.toBase (𝟙 (Spec
      (CommRingCat.of k))))
    (hgk₁ : gk ≫ pullback.fst _ _ = pullback.fst _ _ ≫ g) (hgk₂ : gk ≫ pullback.snd _ _ =
      pullback.snd _ _)
    {n : ℕ} (x : Fin n → {q : Spec (CommRingCat.of k) ⟶ M.C // q ≫ M.toBase = 𝟙 _}) (pos neg : Fin
      n → ℕ)
    (Dbar : Divisor k F')
    (hDbar : ∀ W : Place k F', Dbar W = (Place.ramificationIndexAlong φ W : ℤ) *
      ∑ i, (if M.pointEquivPlace (x i) = W.restrictAlong φ hφ then ((pos i : ℤ) - (neg i : ℤ)) else
        0)) :
    Nonempty ((Scheme.Modules.pullback gk).obj
        ((List.finRange n).foldr (fun i N =>
            ((RelEffCartierDiv.ofPoint M.toBase (x i).1 (x i).2).I ^ pos i).invModule ⊗
              ((RelEffCartierDiv.ofPoint M.toBase (x i).1 (x i).2).I ^ neg i).module ⊗ N)
          (𝟙_ (pullback M.toBase (𝟙 (Spec (CommRingCat.of k)))).Modules)) ≅
      (Dbar.support.toList).foldr (fun W N =>
          ((RelEffCartierDiv.ofPoint M'.toBase (M'.pointEquivPlace.symm W).1
            (M'.pointEquivPlace.symm W).2).I ^ (Dbar W).toNat).invModule ⊗
            ((RelEffCartierDiv.ofPoint M'.toBase (M'.pointEquivPlace.symm W).1
              (M'.pointEquivPlace.symm W).2).I ^ (-(Dbar W)).toNat).module ⊗ N)
        (𝟙_ (pullback M'.toBase (𝟙 (Spec (CommRingCat.of k)))).Modules)) :=
  K6H8.nonempty_pullback_twistL₂_ofPoint_iso_twist M M' φ hφ g hg hgφ gk hgk₁ hgk₂ x pos neg Dbar
    hDbar

end
end AlgebraicCurve.CurveModel
end ProofImplementation

open AlgebraicGeometry.Scheme.Hom in
attribute [-instance]
  opensMapFinal
open AlgebraicGeometry.RelPicard.RigidifiedLineBundle in
attribute [-instance]
  setoid
  instInhabited
open AlgebraicGeometry.Scheme.IdealSheafData.IdealHom in
attribute [-instance]
  instNeg
  instSMulInt
  instAddCommGroup
  instAdd
  instSub
  instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop
  instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop
  instSMulNat
  instZero
open _root_.AlgebraicGeometry.Scheme.Modules in
attribute [-instance]
  preservesBinaryProducts_opensMap
  pullback_monoidal
  sheafify_isLocalization'
  preservesTerminal_opensMap
  pullback₀_monoidal
  preservesFiniteProducts_opensMap
  sheafifyPullback_lifting
open PresheafOfModules.PullbackMonoidal in
attribute [-instance]
  pullback_monoidal
  isIso_δ
open _root_.PresheafOfModules in
attribute [-instance]
  pushforward_laxMonoidal
open PresheafOfModules.PullbackMonoidal in
attribute [-instance]
  isIso_η
open _root_.PresheafOfModules in
attribute [-instance]
  free_monoidal
  restrictScalars_laxMonoidal
open PresheafOfModules.PullbackMonoidal in
attribute [-instance]
  isIso_δ_gS
open _root_.PresheafOfModules in
attribute [-instance]
  pullback_oplaxMonoidal
open PresheafOfModules.PullbackMonoidal in
attribute [-instance]
  instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb
open _root_.PresheafOfModules in
attribute [-instance]
  pullback_monoidal'
open AlgebraicCurve.IsCurveOver in
attribute [-instance]
  instNontrivialKaehler
  instFreeKaehler
  toHasPrincipalDivisors
  instFiniteResidue
open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
attribute [-instance] AlgebraicCurve.RationalFunctionField.instNontrivialInftyValueGroup
attribute [-simp] AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec
  AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app
  AlgebraicGeometry.Scheme.IdealSheafData.sres_sresTop
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec
  AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app
  AlgebraicGeometry.Scheme.IdealSheafData.sres_sres
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app PresheafOfModules.freeεIso_hom_app
  PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection
  AlgebraicGeometry.Scheme.Modules.pullbackSection_def
  AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection
  AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver
  AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply
  AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
attribute [-simp] AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint
