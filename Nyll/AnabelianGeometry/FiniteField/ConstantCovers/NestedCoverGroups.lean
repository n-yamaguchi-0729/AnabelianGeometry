/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison
public import Nyll.EtaleFundamentalGroups.GaloisCovers.PullbackComponent
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConstantIntermediateInclusion

/-! # Arithmetic subgroups of nested constant covers -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  (E : IntermediateField k κ)

variable [IsSepClosure k κ] [IsSepClosed κ]
  [FiniteDimensional k E] [hSepE : IsSepClosure E κ]
  [hFE : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X : Scheme.{u}} [hX : ConnectedSpace X]
  (f : X ⟶ Spec (.of k)) [hGeom : GeometricallyConnected f]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)

local notation "q" => arithmeticFundamentalGroupHom k κ f xi

local notation "qE" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f)
  (arithmeticConstantFieldLift k E κ f xi)

local notation "G" => nativeConstantCoverFixingGroup k κ E

local notation "aE" => KummerTheory.fixingSubgroupContinuousEquiv E

section NestedFullGroups

variable [Finite k] (F : IntermediateField k κ) [FiniteDimensional k F]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F)))]
  (hEF : E ≤ F)

local notation "WF" => CategoryTheory.Functor.obj (pullback f) (originalConstantFieldCover k F)

local notation "WE" => CategoryTheory.Functor.obj (pullback f) (originalConstantFieldCover k E)

local instance nestedConstantCover_connected (L : IntermediateField k κ)
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k L)))] :
    ConnectedSpace ((pullback f).obj (originalConstantFieldCover k L)).left :=
  GeometricallyConnected.geometrically_connectedSpace (Spec.algebraMap k L)
    (Limits.pullback.snd (Spec.algebraMap k L) f)
    (Limits.pullback.fst (Spec.algebraMap k L) f)
    (IsPullback.of_hasPullback (Spec.algebraMap k L) f).flip

local notation "xF" => arithmeticConstantFieldLift k F κ f xi

local notation "xE" => arithmeticConstantFieldLift k E κ f xi

local notation "iE" => pointedFundamentalGroupHom
  (Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k E))) f) xE xi
  (arithmeticConstantFieldLift_comp k E κ f xi)

local notation "iF" => pointedFundamentalGroupHom
  (Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k F))) f) xF xi
  (arithmeticConstantFieldLift_comp k F κ f xi)

local notation "GF" => nativeConstantCoverFixingGroup k κ F

local notation "IF" => constantCoverGroupEquivArithmeticPreimage k κ F f xi GF rfl

local notation "rEF" => constantIntermediatePullbackMap k κ E F hEF f

local notation "iEF" => pointedFundamentalGroupHom rEF xF xE
  (arithmeticConstantFieldLift_inclusion k κ E F hEF f xi)

omit [IsSepClosure k κ] [FiniteDimensional k E] hSepE hX hGeom [Finite k]
  [FiniteDimensional k F] in
/-- The original pointed inclusions in nested constant covers compose
literally, using their original arithmetic fiber points. -/
theorem nativeConstantCoverGroup_inclusion (γ : π₁ᵉᵗ(xF)) :
    iE (iEF γ) = iF γ := by
  let pE := Limits.pullback.snd (Spec.algebraMap k E) f
  let pF := Limits.pullback.snd (Spec.algebraMap k F) f
  have hEFPoint := arithmeticConstantFieldLift_inclusion k κ E F hEF f xi
  have hEPoint := arithmeticConstantFieldLift_comp k E κ f xi
  have hFPoint := arithmeticConstantFieldLift_comp k F κ f xi
  have hcomp := pointedFundamentalGroupHom_comp rEF pE xF xE xi hEFPoint hEPoint
  have hs : rEF ≫ pE = pF := constantIntermediatePullbackMap_snd k κ E F hEF f
  have hcongr {g g' : ((WF).left : Scheme) ⟶ X}
      (heq : g = g') (h : xF ≫ g = xi) (h' : xF ≫ g' = xi) :
      pointedFundamentalGroupHom g xF xi h = pointedFundamentalGroupHom g' xF xi h' := by
    subst g'
    rfl
  have hcompose : xF ≫ (rEF ≫ pE) = xi :=
    (Category.assoc xF rEF pE).symm.trans
      ((congrArg (fun a => a ≫ pE) hEFPoint).trans hEPoint)
  exact (DFunLike.congr_fun hcomp γ).trans
    (DFunLike.congr_fun (hcongr hs hcompose hFPoint) γ)

/-- The original open normal subgroup for the inclusion of two finite
constant covers. Normality follows from the actual finite constant field. -/
def nativeConstantCoverNestedSubgroup : OpenNormalSubgroup π₁ᵉᵗ(xE) := by
  have : Finite F := Module.finite_of_finite k
  have : _root_.IsGalois k F := inferInstance
  have hnormal : (F.fixingSubgroup : Subgroup Gal(κ/k)).Normal := inferInstance
  let H := (arithmeticPreimage q GF).comap (iE).toMonoidHom (iE).continuous
  exact { H with isNormal' := (hnormal.comap (q).toMonoidHom).comap (iE).toMonoidHom }

include hEF in
/-- The actual covering group is the original normal subgroup. Its map
is the original pointed finite-cover map, without a new point choice. -/
noncomputable def nativeConstantCoverNestedGroupEquiv :
    π₁ᵉᵗ(xF) ≃ₜ* (nativeConstantCoverNestedSubgroup k κ E f xi F).toSubgroup := by
  let : ConnectedSpace ((pullback f).obj (originalConstantFieldCover k E)).left :=
    nestedConstantCover_connected k κ f E
  let M := nativeConstantCoverNestedSubgroup k κ E f xi F
  have hmem (γ : π₁ᵉᵗ(xF)) : iEF γ ∈ M.toSubgroup := by
    change q (iE (iEF γ)) ∈ GF
    rw [nativeConstantCoverGroup_inclusion]
    exact (constantCoverGroupEquivArithmeticPreimage_coe k κ F f xi GF rfl γ) ▸
      (IF γ).property
  let t : π₁ᵉᵗ(xF) →ₜ* M.toSubgroup :=
    { toFun := fun γ => ⟨iEF γ, hmem γ⟩
      map_one' := Subtype.ext (iEF).map_one
      map_mul' := fun γ δ => Subtype.ext ((iEF).map_mul γ δ)
      continuous_toFun := (iEF).continuous_toFun.subtype_mk hmem }
  have ht : Function.Bijective t := by
    constructor
    · intro γ δ h
      exact pointedFundamentalGroupHom_injective (FiniteEtale.mk rEF) xF xE
        (arithmeticConstantFieldLift_inclusion k κ E F hEF f xi)
        (congrArg Subtype.val h)
    · intro y
      let z : arithmeticPreimage q GF := ⟨iE y.val, y.property⟩
      refine ⟨(IF).symm z, ?_⟩
      apply Subtype.ext
      apply pointedFundamentalGroupHom_injective WE xE xi
        (arithmeticConstantFieldLift_comp k E κ f xi)
      change iE (iEF ((IF).symm z)) = iE y.val
      exact (nativeConstantCoverGroup_inclusion k κ E f xi F hEF ((IF).symm z)).trans
        ((constantCoverGroupEquivArithmeticPreimage_coe k κ F f xi GF rfl
          ((IF).symm z)).symm.trans (congrArg Subtype.val ((IF).apply_symm_apply z)))
  exact ContinuousMulEquiv.ofBijectiveCompactToT2 t.toMonoidHom t.continuous ht

omit [FiniteDimensional k E] hSepE in
/-- The normal-subgroup comparison retains the original pointed map. -/
theorem nativeConstantCoverNestedGroupEquiv_coe (γ : π₁ᵉᵗ(xF)) :
    (nativeConstantCoverNestedGroupEquiv k κ E f xi F hEF γ).val = iEF γ := rfl

omit [FiniteDimensional k E] hSepE in
/-- The image of the original nested constant-cover map is its actual
arithmetic normal subgroup. -/
theorem nativeConstantCoverNestedGroup_range :
    (iEF).toMonoidHom.range = (nativeConstantCoverNestedSubgroup k κ E f xi F).toSubgroup := by
  apply Subgroup.ext
  intro γ
  constructor
  · rintro ⟨δ, rfl⟩
    exact (nativeConstantCoverNestedGroupEquiv k κ E f xi F hEF δ).property
  · intro hγ
    obtain ⟨δ, hδ⟩ :=
      (nativeConstantCoverNestedGroupEquiv k κ E f xi F hEF).surjective ⟨γ, hγ⟩
    exact ⟨δ, congrArg Subtype.val hδ⟩

omit [FiniteDimensional k E] hSepE in
include xi in
/-- The actual nested finite constant cover is Galois. Its original
stabilizer is the proved normal arithmetic preimage. -/
theorem constantIntermediatePullback_isGalois :
    let : ConnectedSpace ((pullback f).obj (originalConstantFieldCover k E)).left :=
      nestedConstantCover_connected k κ f E
    CategoryTheory.PreGaloisCategory.IsGalois (FiniteEtale.mk rEF) := by
  intro targetConnected
  let W := FiniteEtale.mk rEF
  have : ConnectedSpace W.left := nestedConstantCover_connected k κ f F
  have : CategoryTheory.PreGaloisCategory.IsConnected W :=
    isConnected_of_connectedSpace_left W
  have hpoint : xF ≫ rEF = xE := arithmeticConstantFieldLift_inclusion k κ E F hEF f xi
  let w := (fiberObjEquivHom xE W).symm (Over.homMk xF hpoint)
  have hstab : MulAction.stabilizer π₁ᵉᵗ(xE) w =
      (nativeConstantCoverNestedSubgroup k κ E f xi F).toSubgroup :=
    (pointedFundamentalGroupHom_range_eq_stabilizer W xF xE hpoint).symm.trans
      (nativeConstantCoverNestedGroup_range k κ E f xi F hEF)
  have hn : (MulAction.stabilizer π₁ᵉᵗ(xE) w).Normal := by
    rw [hstab]
    infer_instance
  exact isGalois_of_stabilizer_normal (fiber xE) W w hn

end NestedFullGroups

end AnabelianGeometry.ArithmeticIsomorphisms
