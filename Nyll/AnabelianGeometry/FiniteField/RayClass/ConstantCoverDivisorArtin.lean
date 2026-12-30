/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantCoverArtinTransfer
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.SourceTower
public import Nyll.AnabelianGeometry.FiniteField.RayClass.DivisorArtinConstantPullback

/-! # Artin transfer of divisors in the original constant covers -/

@[expose] public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open AnabelianGeometry.FiniteField.ArithmeticSection TopologicalSpace

open LocalClassFieldTheory
namespace FunctionField.RayClass

section Pullback

variable {a b K L : Type*} [Field a] [Field b] [Field K] [Field L] [Finite a] [Finite b]
    [Algebra a K] [Algebra a b] [Algebra a L] [Algebra b L] [Algebra K L]
    [IsScalarTower a b L] [IsScalarTower a K L] [Algebra.IsIntegral a b]
    [FiniteDimensional K L] [IsGalois K L]
    [Algebra (RatFunc a) K] [IsScalarTower a (RatFunc a) K] [FunctionField a K]
    [Algebra (RatFunc a) L] [IsScalarTower a (RatFunc a) L] [FunctionField a L]
    [Algebra (RatFunc b) L] [IsScalarTower b (RatFunc b) L] [FunctionField b L]
    [HasPrincipalDivisors a K] [HasPrincipalDivisors a L] [HasPrincipalDivisors b L]

/-- The conorm formula transported to another realization of the transfer
between the same ray quotients. -/
private theorem divisorAwayArtin_pullbackConstants_of_transfer (i : L →ₐ[K] SeparableClosure K)
    (m : Modulus a K) (n : Modulus b L) (hm : ∀ v, m v ≤ 1) (hn : ∀ w, n w ≤ 1)
    (hmod : modulusForgetConstants a b L n = reindexAlongPlaces L m)
    (T : (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) →
      (localAbsoluteAbelianProfinite L ⧸ artinRaySubgroup n))
    (hT : ∀ x, T x =
      QuotientGroup.quotientMulEquivOfEq ((congrArg artinRaySubgroup hmod.symm).trans
        (artinRaySubgroup_modulusForgetConstants a b L n hn))
          (nativeRayTransferOfEmbedding K L i a m hm x))
    (D : m.divAway) :
    ∃ E : n.divAway, E.val = Divisor.pullbackConstants b L D.val ∧
      T (Additive.toMul (divisorAwayArtin m D)) = Additive.toMul (divisorAwayArtin n E) := by
  obtain ⟨E, hE, h⟩ := divisorAwayArtin_pullbackConstants i m n hm hn hmod D
  exact ⟨E, hE, (hT _).trans h⟩

end Pullback
end FunctionField.RayClass

namespace EtaleFundamentalGroups.Tame

universe u

section NativeConstantSourceRay

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
  finiteEtaleOverCategory

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
  (E F : IntermediateField k κ) [FiniteDimensional k E] [FiniteDimensional k F]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F)))]
  (hEF : E ≤ F)
  {C X : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C]
  [IsIntegral X] [IsNormalIntegral X]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyConnected c] (j : X ⟶ C) [IsOpenImmersion j]
  [GeometricallyConnected (j ≫ c)]

-- Match the projections in the native modulus before specializing Artin reciprocity.
local notation "ZE" =>
  Comma.left (MorphismProperty.Comma.toComma
    (@Functor.obj (FiniteEtale (Spec (CommRingCat.of k))) _ (FiniteEtale X) _
      (pullback (j ≫ c)) (originalConstantFieldCover k E) :
      MorphismProperty.Over (@IsFiniteEtale : MorphismProperty Scheme) ⊤ X))

local notation "ZF" =>
  Comma.left (MorphismProperty.Comma.toComma
    (@Functor.obj (FiniteEtale (Spec (CommRingCat.of k))) _ (FiniteEtale X) _
      (pullback (j ≫ c)) (originalConstantFieldCover k F) :
      MorphismProperty.Over (@IsFiniteEtale : MorphismProperty Scheme) ⊤ X))

local instance artinSourceEIntegral : IsIntegral (ZE) :=
  constantBaseChangeCompactification_isIntegral k E (j ≫ c)

local instance artinSourceFIntegral : IsIntegral (ZF) :=
  constantBaseChangeCompactification_isIntegral k F (j ≫ c)

local notation "KE" => Scheme.functionField (ZE)

local notation "KF" => Scheme.functionField (ZF)

local notation "cE" => constantBaseChangeCompactificationStructure k E c

local notation "cF" => constantBaseChangeCompactificationStructure k F c

local notation "jE" => constantBaseChangeOpen k E c j

local notation "jF" => constantBaseChangeOpen k F c j

local notation "r" => constantIntermediatePullbackMap k κ E F hEF (j ≫ c)

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension

open LocalClassFieldTheory FunctionField.RayClass

open AnabelianGeometry.ArithmeticIsomorphisms

variable [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  [IsLocallyNoetherian X]
  (Ω : Type u) [Field Ω] [Algebra X.functionField Ω]
  [IsSepClosure X.functionField Ω] [IsSepClosed Ω]

local instance constantCoverDivisorPullback_connected :
    CategoryTheory.PreGaloisCategory.IsConnected (FiniteEtale.mk r) := by
  let W := FiniteEtale.mk r
  let : ConnectedSpace W.left := nestedConstantCover_connected k κ (j ≫ c) F
  exact isConnected_of_connectedSpace_left W

local notation "mE" => Inertia.openSourceBoundaryModulus cE jE

local notation "mF" => Inertia.openSourceBoundaryModulus cF jF

/-- The divisor conorm along the original finite constant cover. -/
def constantCoverDivisorConorm :
    let _ : Algebra E KE :=
      (@baseToFunctionField E _ (ZE) (artinSourceEIntegral k κ E c j) (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF :=
      (@baseToFunctionField F _ (ZF) (artinSourceFIntegral k κ F c j) (jF ≫ cF)).toAlgebra
    ∀ [HasPrincipalDivisors F KF], Divisor E KE →+ Divisor F KF := by
  intro coefficientE coefficientF principalF
  let : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
  let : Algebra KE KF := finiteEtaleFunctionFieldAlgebra (FiniteEtale.mk r)
  let : Algebra E KF := ((algebraMap F KF).comp (algebraMap E F)).toAlgebra
  have : IsScalarTower E F KF := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower E KE KF := constantCoverSource_coefficientTower k κ E F hEF c j
  have : FiniteDimensional KE KF :=
    finiteDimensional_functionField_of_finiteEtale_isConnected (FiniteEtale.mk r)
  exact Divisor.pullbackConstants F KF

omit [IsIntegral C] [IsNormalIntegral C] [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyConnected c] [IsOpenImmersion j] [IsAlgClosure k κ] [IsSepClosure k κ]
  [IsSepClosed κ] [IsLocallyNoetherian X] in
/-- A constant-cover conorm keeps the coefficient of the restricted place.
The field extension contributes ramification index one. -/
theorem constantCoverDivisorConorm_apply :
    let _ : Algebra E KE :=
      (@baseToFunctionField E _ (ZE) (artinSourceEIntegral k κ E c j) (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF :=
      (@baseToFunctionField F _ (ZF) (artinSourceFIntegral k κ F c j) (jF ≫ cF)).toAlgebra
    ∀ [HasPrincipalDivisors F KF] (D : Divisor E KE) (w : Place F KF),
      constantCoverDivisorConorm k κ E F hEF c j D w =
        D ((constantCoverSourceTower k κ E F hEF c j).restrictPlace w) := by
  intro coefficientE coefficientF principalF D w
  have : Finite E := Module.finite_of_finite k
  let tower := constantCoverSourceTower k κ E F hEF c j
  let : Algebra E F := tower.constants
  let : Algebra KE KF := tower.functionFields
  let : Algebra E KF := tower.smallerConstants
  have : IsScalarTower E F KF := tower.coefficientTower
  have : IsScalarTower E KE KF := tower.functionFieldTower
  have : FiniteDimensional KE KF := tower.finiteFunctionFields
  have : Algebra.IsIntegral KE KF := Algebra.IsIntegral.of_finite KE KF
  have : FiniteDimensional E F := tower.finiteConstants
  have : Algebra.IsSeparable E F := Algebra.IsAlgebraic.isSeparable_of_perfectField
  change Divisor.pullbackConstants F KF D w = D (w.restrictConstants KE)
  rw [Divisor.pullbackConstants_apply,
    Place.ramificationIndex_forgetConstants_eq_one_of_adjoin_range_eq_top
      tower.generatesFunctionField,
    Nat.cast_one, one_mul]

/-- The original covering transfer takes the Artin symbol of any divisor
away from the smaller boundary to the Artin symbol of its conorm. -/
theorem constantCoverRayTransfer_divisorAway :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra E KE :=
      (@baseToFunctionField E _ (ZE) (artinSourceEIntegral k κ E c j) (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF :=
      (@baseToFunctionField F _ (ZF) (artinSourceFIntegral k κ F c j) (jF ≫ cF)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF]
      [FunctionField F KF] [HasPrincipalDivisors F KF],
    let modulusE : FunctionField.RayClass.Modulus E KE := mE
    let modulusF : FunctionField.RayClass.Modulus F KF := mF
    let T : (localAbsoluteAbelianProfinite KE ⧸ artinRaySubgroup modulusE) →
        (localAbsoluteAbelianProfinite KF ⧸ artinRaySubgroup modulusF) :=
      fun x => constantCoverRayTransfer k κ E c j Ω F hEF x
    ∀ D : modulusE.divAway, ∃ D' : modulusF.divAway,
      D'.val = constantCoverDivisorConorm k κ E F hEF c j D.val ∧
      T (Additive.toMul (divisorAwayArtin modulusE D)) =
        Additive.toMul (divisorAwayArtin modulusF D') := by
  intro finiteE finiteF coefficientE coefficientF rationalE towerE functionFieldE principalE
    rationalF towerF functionFieldF principalF modulusE modulusF T D
  let : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
  let : Algebra KE KF := finiteEtaleFunctionFieldAlgebra (FiniteEtale.mk r)
  let : Algebra E KF := ((algebraMap F KF).comp (algebraMap E F)).toAlgebra
  have : IsScalarTower E F KF := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower E KE KF := constantCoverSource_coefficientTower k κ E F hEF c j
  have : FiniteDimensional KE KF :=
    finiteDimensional_functionField_of_finiteEtale_isConnected (FiniteEtale.mk r)
  have hconorm : constantCoverDivisorConorm k κ E F hEF c j = Divisor.pullbackConstants F KF :=
    rfl
  have : Algebra.IsIntegral E F := by
    have : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
    have : FiniteDimensional E F := FiniteDimensional.right k E F
    exact Algebra.IsIntegral.of_finite E F
  have : _root_.IsGalois KE KF :=
    isGalois_functionField_of_isGalois_finiteEtale (FiniteEtale.mk r)
      (constantIntermediatePullback_isGalois k κ E (j ≫ c)
        (X.genericExtensionMorphism Ω) F hEF)
  let presentation := ClassFieldTheory.FunctionField.finiteExtensionRatFuncAlgebra E KE KF
  let : Algebra (RatFunc E) KF := presentation.val
  have : IsScalarTower E (RatFunc E) KF := presentation.property.1
  have : FunctionField E KF := presentation.property.2
  have : HasPrincipalDivisors E KF :=
    FunctionField.hasPrincipalDivisors_of_extendedConstants E F KF
  let : Algebra KE Ω := (constantCoverSourceEmbedding k κ E c j Ω).toAlgebra
  let : Algebra KF Ω := (constantCoverSourceEmbedding k κ F c j Ω).toAlgebra
  have : IsScalarTower KE KF Ω := constantCoverSource_scalarTower k κ E c j Ω F hEF
  have : IsSepClosure KE Ω := constantCoverSource_isSepClosure k κ E c j Ω
  let eE := IsSepClosure.equiv KE (SeparableClosure KE) Ω
  let i := coverSourceNativeEmbedding KE KF Ω eE
  have hmod : modulusForgetConstants E F KF modulusF = reindexAlongPlaces KF modulusE :=
    constantCoverSource_boundaryModulus k κ E F hEF c j
  let hE := Inertia.openSourceBoundaryModulus_le_one cE jE
  let hF := Inertia.openSourceBoundaryModulus_le_one cF jF
  obtain ⟨D', hD', hArtin⟩ :=
    divisorAwayArtin_pullbackConstants_of_transfer (a := E) (b := F) (K := KE) (L := KF)
      i modulusE modulusF hE hF hmod T
      (fun z => constantCoverRayTransfer_artin k κ E F hEF c j Ω z) D
  have heq := DFunLike.congr_fun hconorm D.val
  exact ⟨D', hD'.trans heq.symm, hArtin⟩

/-- A prescribed conorm representative has the transferred Artin value. -/
theorem constantCoverRayTransfer_divisorAway_of_conorm :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra E KE :=
      (@baseToFunctionField E _ (ZE) (artinSourceEIntegral k κ E c j) (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF :=
      (@baseToFunctionField F _ (ZF) (artinSourceFIntegral k κ F c j) (jF ≫ cF)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF]
      [FunctionField F KF] [HasPrincipalDivisors F KF],
    let modulusE : FunctionField.RayClass.Modulus E KE := mE
    let modulusF : FunctionField.RayClass.Modulus F KF := mF
    let T : (localAbsoluteAbelianProfinite KE ⧸ artinRaySubgroup modulusE) →
        (localAbsoluteAbelianProfinite KF ⧸ artinRaySubgroup modulusF) :=
      fun x => constantCoverRayTransfer k κ E c j Ω F hEF x
    ∀ (D : modulusE.divAway) (D' : modulusF.divAway),
      D'.val = constantCoverDivisorConorm k κ E F hEF c j D.val →
      T (Additive.toMul (divisorAwayArtin modulusE D)) =
        Additive.toMul (divisorAwayArtin modulusF D') := by
  dsimp only
  intro ratE towerE funcE principalE ratF towerF funcF principalF D D' hD'
  obtain ⟨B, hB, h⟩ := constantCoverRayTransfer_divisorAway k κ E F hEF c j Ω D
  have he : B = D' := Subtype.ext (hB.trans hD'.symm)
  subst B
  dsimp only at h
  exact h

end NativeConstantSourceRay

end EtaleFundamentalGroups.Tame
