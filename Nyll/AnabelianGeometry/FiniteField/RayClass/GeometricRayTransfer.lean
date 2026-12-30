module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.AbelianActions.OuterGeometricPreimageAbelianization
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.TameCoverTransfer
public import Nyll.AnabelianGeometry.FiniteField.RayClass.TameAbelianRayComparison
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison
public import Nyll.EtaleFundamentalGroups.GaloisCovers.NativeAbelianNormNaturality

/-! # Geometric ray projections, transfer and norm -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u

open CategoryTheory.PreGaloisCategory AlgebraicCurve SchemeTheory

open AnabelianGeometry.ArithmeticIsomorphisms

section NativeTameConstantCover

attribute [local instance] Inertia.placeBaseAmbientAlgebra Inertia.placeBaseAmbientTower
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosed κ]
  (E : IntermediateField k κ)
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X U : Scheme.{u}} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  (c : X ⟶ Spec (.of k)) (j : U ⟶ X) [GeometricallyConnected (j ≫ c)]
  (Ω : Type u) [Field Ω] [Algebra U.functionField Ω] [IsSepClosed Ω]

local notation "fC" => j ≫ c

local notation "cE" => constantBaseChangeCompactificationStructure k E c

local notation "jE" => constantBaseChangeOpen k E c j

local notation "xC" => U.genericExtensionMorphism Ω

local notation "xE" => arithmeticConstantFieldLift k E κ fC xC

local notation "πC" => arithmeticFundamentalGroupHom k κ fC xC

local notation "πtC" => tameArithmeticProjection k κ c j xC

local notation "GC" => nativeConstantCoverFixingGroup k κ E

local notation "IC" => constantCoverGroupEquivArithmeticPreimage k κ E fC xC GC rfl

local notation "TC" => π₁ᵗ(cE, jE, xE)

local notation "HC" => arithmeticPreimage πtC GC

variable [IsSepClosure U.functionField Ω]

variable [Finite k] [IsAlgClosure k κ] [IsSepClosure k κ]
  [FiniteDimensional k E] [IsIntegral X] [IsNormalIntegral X]
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyConnected c]
  [IsOpenImmersion j]

variable [IsAlgClosure E κ] [IsSepClosure E κ]

section NativeRayComparison

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension

open LocalClassFieldTheory ProCGroups.Abelian AnabelianGeometry.FiniteField

local notation "ZE" => constantBaseChangeCompactification k E fC

local notation "KE" => Scheme.functionField ZE

local notation "pE" => Scheme.fromSpecStalk ZE (genericPoint ZE)

local notation "mE" => Inertia.openSourceBoundaryModulus cE jE

local notation "RE" =>
  localAbsoluteAbelianProfinite KE ⧸ FunctionField.RayClass.artinRaySubgroup mE

section NativeGeometricRay

open ProCGroups.ProC ProCGroups.Abelian.MixedAbelianProSigma

/-- Project the fixed original geometric abelian group to the actual ray
quotient of a native constant cover, through its proved arithmetic preimage. -/
noncomputable def constantCoverGeometricRayProjection (sigma : Set ℕ) :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE],
    AbelianProSigmaQuotient Set.univ (πtC).toMonoidHom.ker →ₜ* RE := by
  intro finiteE coefficient rational tower functionField principal
  let A := constantCoverRayTameAbelianEquiv k κ E c j Ω
  let B := TopologicalAbelianization.congr
    (constantCoverTameEquivArithmeticPreimage k κ E c j Ω)
  exact (ContinuousMonoidHom.ofClass A.symm).comp
    ((ContinuousMonoidHom.ofClass B.symm).comp
      (TwoPrimeSet.outerUnivGeometricToPreimageAbelianization sigma πtC GC))

omit [IsAlgClosure E κ] [IsSepClosure E κ] in
/-- The fixed geometric projection has its literal original-preimage value. -/
theorem constantCoverGeometricRayProjection_preimage (sigma : Set ℕ) :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE]
      (a : AbelianProSigmaQuotient Set.univ (πtC).toMonoidHom.ker),
    TopologicalAbelianization.congr (constantCoverTameEquivArithmeticPreimage k κ E c j Ω)
      (constantCoverRayTameAbelianEquiv k κ E c j Ω
        (constantCoverGeometricRayProjection k κ E c j Ω sigma a)) =
      TwoPrimeSet.outerUnivGeometricToPreimageAbelianization sigma πtC GC a := by
  intro finiteE coefficient rational tower functionField principal a
  let A := constantCoverRayTameAbelianEquiv k κ E c j Ω
  let B := TopologicalAbelianization.congr
    (constantCoverTameEquivArithmeticPreimage k κ E c j Ω)
  exact (congrArg B (A.apply_symm_apply _)).trans (B.apply_symm_apply _)

omit [IsAlgClosure k κ] [IsSepClosure k κ] [IsAlgClosure E κ] [IsSepClosure E κ] in
/-- The actual supplied Galois automorphism maps to its native ray class,
with the original closure comparison and original selected point retained. -/
theorem constantCoverRayTameAbelianEquiv_galois :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE],
    let _ : Algebra KE Ω := (constantCoverSourceEmbedding k κ E c j Ω).toAlgebra
    have _ : IsSepClosure KE Ω := constantCoverSource_isSepClosure k κ E c j Ω
    let e := IsSepClosure.equiv KE (SeparableClosure KE) Ω
    have h : ξ KE Ω ≫ pE = xE := constantCoverSourceEmbedding_spec k κ E c j Ω
    ∀ γ : Gal(Ω/KE),
    constantCoverRayTameAbelianEquiv k κ E c j Ω
        (QuotientGroup.mk' (FunctionField.RayClass.artinRaySubgroup mE)
          (localAbsoluteAbelianizationQuotientMap KE ((AlgEquiv.autCongr e).symm γ))) =
      TopologicalAbelianization.mk TC (tameProjection cE jE xE
        (h ▸ fieldSourceAbsoluteGaloisHom KE Ω pE γ)) := by
  intro finiteE coefficient rational tower functionField principal closureAlgebra sepClosure e h γ
  have hrep (z : Spec (.of Ω) ⟶ ZE) (hz : ξ KE Ω ≫ pE = z) :
      TopologicalAbelianization.map (tameProjection cE jE z)
          (hz ▸ nativeSourceAbelianHomOfClosure pE e
            (localAbsoluteAbelianizationQuotientMap KE ((AlgEquiv.autCongr e).symm γ))) =
        TopologicalAbelianization.mk (π₁ᵗ(cE, jE, z)) (tameProjection cE jE z
          (hz ▸ fieldSourceAbsoluteGaloisHom KE Ω pE γ)) := by
    cases hz
    let point := ξ KE Ω ≫ pE
    let t := tameProjection cE jE point
    let f := fieldSourceAbsoluteGaloisHom KE Ω pE
    let δ : Gal(SeparableClosure KE/KE) := (AlgEquiv.autCongr e).symm γ
    have h := nativeSourceAbelianHomOfClosure_mk pE e δ
    have hγ : AlgEquiv.autCongr e δ = γ := (AlgEquiv.autCongr e).apply_symm_apply γ
    have h' := h.trans (congrArg (fun σ =>
      TopologicalAbelianization.mk π₁ᵉᵗ(point) (f σ)) hγ)
    exact (congrArg (TopologicalAbelianization.map t) h').trans
      (TopologicalAbelianization.map_apply_mk t (f γ))
  exact (constantCoverRayTameAbelianEquiv_absolute k κ E c j Ω _).trans (hrep xE h)

end NativeGeometricRay

private theorem ray_eq_of_commutes {R A B : Type*} {e : R → B} (f : A → B)
    (he : Function.Injective e) {x y : R} {a a' : A} {b : B}
    (hx : e x = f a) (ha : a = a') (hy : e y = b) (hb : f a' = b) : x = y :=
  he (hx.trans ((congrArg f ha).trans (hb.trans hy.symm)))

section NativeRayTransfer

variable (F : IntermediateField k κ) [FiniteDimensional k F]
  [IsAlgClosure F κ] [IsSepClosure F κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F)))] (hEF : E ≤ F)

local notation "ZF" => constantBaseChangeCompactification k F fC

local notation "KF" => Scheme.functionField ZF

local notation "cF" => constantBaseChangeCompactificationStructure k F c

local notation "jF" => constantBaseChangeOpen k F c j

local notation "mF" => Inertia.openSourceBoundaryModulus cF jF

local notation "RF" =>
  localAbsoluteAbelianProfinite KF ⧸ FunctionField.RayClass.artinRaySubgroup mF

local notation "rEF" => constantIntermediatePullbackMap k κ E F hEF (j ≫ c)

local instance rayTransferCover_connected :
    CategoryTheory.PreGaloisCategory.IsConnected (FiniteEtale.mk rEF) := by
  let W := FiniteEtale.mk rEF
  let : ConnectedSpace W.left := nestedConstantCover_connected k κ fC F
  exact isConnected_of_connectedSpace_left W

/-- Native constant extension on the original ray quotients is induced by
the actual tame covering transfer at the original arithmetic fiber points. -/
noncomputable def constantCoverRayTransfer :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF]
      [FunctionField F KF] [HasPrincipalDivisors F KF], RE →ₜ* RF := by
  intro finiteE finiteF coefficientE coefficientF rationalE towerE functionFieldE principalE
    rationalF towerF functionFieldF principalF
  exact (ContinuousMonoidHom.ofClass
    (constantCoverRayTameAbelianEquiv k κ F c j Ω).symm).comp
      ((constantCoverTameTransfer k κ E c j Ω F hEF).comp
        (ContinuousMonoidHom.ofClass
          (constantCoverRayTameAbelianEquiv k κ E c j Ω)))

omit [IsAlgClosure E κ] [IsSepClosure E κ] [IsAlgClosure F κ] [IsSepClosure F κ] in
private theorem constantCoverRayTransfer_tameAbelian :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF]
      [FunctionField F KF] [HasPrincipalDivisors F KF] (a : RE),
    constantCoverRayTameAbelianEquiv k κ F c j Ω
        (constantCoverRayTransfer k κ E c j Ω F hEF a) =
      (constantCoverTameTransfer k κ E c j Ω F hEF)
        (constantCoverRayTameAbelianEquiv k κ E c j Ω a) := by
  intro finiteE finiteF coefficientE coefficientF rationalE towerE functionFieldE principalE
    rationalF towerF functionFieldF principalF a
  exact (constantCoverRayTameAbelianEquiv k κ F c j Ω).apply_symm_apply _

omit [IsAlgClosure E κ] [IsSepClosure E κ] [IsAlgClosure F κ] [IsSepClosure F κ] in
/-- The actual ray transfer is the original native absolute transfer on
every original absolute class. The actual covering fields, common closure,
Galois extension and source-point equalities are all supplied internally. -/
theorem constantCoverRayTransfer_mk :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF]
      [FunctionField F KF] [HasPrincipalDivisors F KF],
    let _ : Algebra KE Ω := (constantCoverSourceEmbedding k κ E c j Ω).toAlgebra
    let _ : Algebra KF Ω := (constantCoverSourceEmbedding k κ F c j Ω).toAlgebra
    let _ : Algebra KE KF := finiteEtaleFunctionFieldAlgebra (FiniteEtale.mk rEF)
    have _ : IsScalarTower KE KF Ω := constantCoverSource_scalarTower k κ E c j Ω F hEF
    have _ : FiniteDimensional KE KF :=
      finiteDimensional_functionField_of_finiteEtale_isConnected (FiniteEtale.mk rEF)
    have _ : _root_.IsGalois KE KF :=
      isGalois_functionField_of_isGalois_finiteEtale (FiniteEtale.mk rEF)
        (constantIntermediatePullback_isGalois k κ E (j ≫ c)
          (U.genericExtensionMorphism Ω) F hEF)
    have _ : IsSepClosure KE Ω := constantCoverSource_isSepClosure k κ E c j Ω
    let eE := IsSepClosure.equiv KE (SeparableClosure KE) Ω
    ∀ a : localAbsoluteAbelianProfinite KE,
    constantCoverRayTransfer k κ E c j Ω F hEF
        (QuotientGroup.mk' (FunctionField.RayClass.artinRaySubgroup mE) a) =
      QuotientGroup.mk' (FunctionField.RayClass.artinRaySubgroup mF)
        (FunctionField.nativeAbsoluteTransferOfEmbedding KE KF
          (coverSourceNativeEmbedding KE KF Ω eE) a) := by
  intro finiteE finiteF coefficientE coefficientF rationalE towerE functionFieldE principalE
    rationalF towerF functionFieldF principalF closureE closureF fieldAlgebra ambientTower
    finiteField galoisField sepClosureE eE a
  have : IsSepClosure KF Ω := constantCoverSource_isSepClosure k κ F c j Ω
  let eF := IsSepClosure.equiv KF (SeparableClosure KF) Ω
  let A := constantCoverRayTameAbelianEquiv k κ F c j Ω
  let f := constantCoverTameTransfer k κ E c j Ω F hEF
  let t := FunctionField.nativeAbsoluteTransferOfEmbedding KE KF
    (coverSourceNativeEmbedding KE KF Ω eE) a
  have hmap := constantCoverRayTransfer_tameAbelian k κ E c j Ω F hEF
    (QuotientGroup.mk' (FunctionField.RayClass.artinRaySubgroup mE) a)
  have hleft := constantCoverRayTameAbelianEquiv_absolute k κ E c j Ω a
  have hright := constantCoverRayTameAbelianEquiv_absolute k κ F c j Ω t
  refine ray_eq_of_commutes f A.injective hmap hleft hright ?_
  with_reducible exact constantCoverTameTransfer_nativeAbsolute k κ E c j Ω F hEF eE eF a

/-- The norm on actual native constant-cover ray quotients is induced by
the original pointed covering inclusion. -/
noncomputable def constantCoverRayNorm :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF]
      [FunctionField F KF] [HasPrincipalDivisors F KF], RF →ₜ* RE := by
  intro finiteE finiteF coefficientE coefficientF rationalE towerE functionFieldE principalE
    rationalF towerF functionFieldF principalF
  exact (ContinuousMonoidHom.ofClass
    (constantCoverRayTameAbelianEquiv k κ E c j Ω).symm).comp
      ((TopologicalAbelianization.map
        (constantCoverTameInclusion k κ E c j Ω F hEF)).comp
          (ContinuousMonoidHom.ofClass
            (constantCoverRayTameAbelianEquiv k κ F c j Ω)))

omit [IsAlgClosure E κ] [IsSepClosure E κ] [IsAlgClosure F κ] [IsSepClosure F κ] in
private theorem constantCoverRayNorm_tameAbelian :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF]
      [FunctionField F KF] [HasPrincipalDivisors F KF] (a : RF),
    constantCoverRayTameAbelianEquiv k κ E c j Ω
        (constantCoverRayNorm k κ E c j Ω F hEF a) =
      (TopologicalAbelianization.map (constantCoverTameInclusion k κ E c j Ω F hEF))
        (constantCoverRayTameAbelianEquiv k κ F c j Ω a) := by
  intro finiteE finiteF coefficientE coefficientF rationalE towerE functionFieldE principalE
    rationalF towerF functionFieldF principalF a
  exact (constantCoverRayTameAbelianEquiv k κ E c j Ω).apply_symm_apply _

omit [IsAlgClosure E κ] [IsSepClosure E κ] [IsAlgClosure F κ] [IsSepClosure F κ] in
/-- Every original native representative is mapped by the original
cross-closure absolute Galois restriction. Naturality of the actual
generic sources proves this square with no comparison hypothesis. -/
theorem constantCoverRayNorm_mk :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF]
      [FunctionField F KF] [HasPrincipalDivisors F KF],
    let _ : Algebra KE KF := finiteEtaleFunctionFieldAlgebra (FiniteEtale.mk rEF)
    ∀ a : localAbsoluteAbelianProfinite KF,
    constantCoverRayNorm k κ E c j Ω F hEF
        (QuotientGroup.mk' (FunctionField.RayClass.artinRaySubgroup mF) a) =
      QuotientGroup.mk' (FunctionField.RayClass.artinRaySubgroup mE)
        (FunctionField.nativeAbsoluteAbelianMap (algebraMap KE KF) a) := by
  intro finiteE finiteF coefficientE coefficientF rationalE towerE functionFieldE principalE
    rationalF towerF functionFieldF principalF fieldAlgebra a
  let : Algebra KE Ω := (constantCoverSourceEmbedding k κ E c j Ω).toAlgebra
  let : Algebra KF Ω := (constantCoverSourceEmbedding k κ F c j Ω).toAlgebra
  have : IsScalarTower KE KF Ω := constantCoverSource_scalarTower k κ E c j Ω F hEF
  have : IsSepClosure KE Ω := constantCoverSource_isSepClosure k κ E c j Ω
  have : IsSepClosure KF Ω := constantCoverSource_isSepClosure k κ F c j Ω
  let eE := IsSepClosure.equiv KE (SeparableClosure KE) Ω
  let eF := IsSepClosure.equiv KF (SeparableClosure KF) Ω
  let pF : Spec (.of KF) ⟶ ZF := Scheme.fromSpecStalk ZF (genericPoint ZF)
  let xF := arithmeticConstantFieldLift k F κ (j ≫ c) (U.genericExtensionMorphism Ω)
  have hE : ξ KE Ω ≫ pE = xE := constantCoverSourceEmbedding_spec k κ E c j Ω
  have hF : ξ KF Ω ≫ pF = xF := constantCoverSourceEmbedding_spec k κ F c j Ω
  have hpoint : xF ≫ rEF = xE :=
    arithmeticConstantFieldLift_inclusion k κ E F hEF (j ≫ c) (U.genericExtensionMorphism Ω)
  let i := pointedFundamentalGroupHom rEF xF xE hpoint
  have hsource := nativeSourceAbelianHomOfClosure_naturality_at
    rEF pE pF eE eF xE xF hE hF hpoint a
  have hprojection (z : TopologicalAbelianization π₁ᵉᵗ(xF)) :
      TopologicalAbelianization.map (constantCoverTameInclusion k κ E c j Ω F hEF)
          (TopologicalAbelianization.map (tameProjection cF jF xF) z) =
        TopologicalAbelianization.map (tameProjection cE jE xE)
          (TopologicalAbelianization.map i z) := by
    obtain ⟨γ, rfl⟩ := TopologicalAbelianization.surjective_mk π₁ᵉᵗ(xF) z
    change TopologicalAbelianization.mk TC
        (constantCoverTameInclusion k κ E c j Ω F hEF (tameProjection cF jF xF γ)) =
      TopologicalAbelianization.mk TC (tameProjection cE jE xE (i γ))
    exact congrArg (TopologicalAbelianization.mk TC)
      (constantCoverTameInclusion_projection k κ E c j Ω F hEF γ)
  let A := constantCoverRayTameAbelianEquiv k κ E c j Ω
  let f := (TopologicalAbelianization.map (constantCoverTameInclusion k κ E c j Ω F hEF))
  let t := FunctionField.nativeAbsoluteAbelianMap (algebraMap KE KF) a
  have hmap := constantCoverRayNorm_tameAbelian k κ E c j Ω F hEF
    (QuotientGroup.mk' (FunctionField.RayClass.artinRaySubgroup mF) a)
  have hleft := constantCoverRayTameAbelianEquiv_absolute k κ F c j Ω a
  have hright := constantCoverRayTameAbelianEquiv_absolute k κ E c j Ω t
  have hab := (hprojection (hF ▸ nativeSourceAbelianHomOfClosure pF eF a)).trans
    (congrArg (TopologicalAbelianization.map (tameProjection cE jE xE)) hsource)
  exact ray_eq_of_commutes f A.injective hmap hleft hright hab

end NativeRayTransfer

end NativeRayComparison

end NativeTameConstantCover

end EtaleFundamentalGroups.Tame
