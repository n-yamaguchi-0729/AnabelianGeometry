/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantCoverArtinTransfer
public import Nyll.AnabelianGeometry.FiniteField.RayClass.DivisorArtinComparison
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantFieldExtension
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FullConstants
public import Nyll.SchemeTheory.FunctionFields.GeometricFullConstants

/-! # Injectivity of transfer on the degree fibres of actual constant covers -/

@[expose] public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open FunctionField FunctionField.RayClass LocalClassFieldTheory ClassFormation
open AnabelianGeometry.ArithmeticIsomorphisms

namespace EtaleFundamentalGroups.Tame

private theorem exists_constantCompositumRestriction
    {a b K L : Type*} [Field a] [Finite a] [Field b] [Field K] [Field L]
    [Algebra a b] [FiniteDimensional a b] [Algebra a K] [Algebra a L]
    [Algebra b L] [Algebra K L] [IsScalarTower a b L] [IsScalarTower a K L]
    [FiniteDimensional K L] [IsGalois K L]
    (hgen : Algebra.adjoin K (Set.range (algebraMap b L)) = ⊤)
    (hfull : ∀ x : K, IsAlgebraic a x → x ∈ (algebraMap a K).range) :
    Module.finrank K L = Module.finrank a b ∧
      ∃ ρ : (L ≃ₐ[K] L) ≃* (b ≃ₐ[a] b),
        ∀ (σ : L ≃ₐ[K] L) (c : b), σ (algebraMap b L c) = algebraMap b L (ρ σ c) := by
  have : Finite b := Module.finite_of_finite a
  let f := IsScalarTower.toAlgHom a b L
  let D := f.fieldRange
  let e : b ≃ₐ[a] D := AlgEquiv.ofInjectiveField f
  have htop : IntermediateField.adjoin K (D : Set L) = ⊤ := by
    apply top_unique
    intro x _
    let M := (IntermediateField.adjoin K (D : Set L)).toSubalgebra
    have hM : Algebra.adjoin K (Set.range (algebraMap b L)) ≤ M :=
      Algebra.adjoin_le fun _ ⟨c, hc⟩ =>
        IntermediateField.subset_adjoin K (D : Set L) ⟨c, hc⟩
    rw [hgen] at hM
    exact hM (show x ∈ (⊤ : Subalgebra K L) from trivial)
  have : Finite D := Finite.of_equiv b e.toEquiv
  have hdegree : Module.finrank K L = Module.finrank a b := by
    have h := finrank_constantExtension (K := K) D (fun x hx => hfull x hx.isIntegral.isAlgebraic)
    rw [htop, IntermediateField.finrank_top'] at h
    exact h.trans e.toLinearEquiv.finrank_eq.symm
  let r : (L ≃ₐ[K] L) →* (b ≃ₐ[a] b) :=
    (AlgEquiv.restrictNormalHom b).comp (AlgEquiv.restrictScalarsHom a)
  have hr (σ : L ≃ₐ[K] L) (c : b) :
      σ (algebraMap b L c) = algebraMap b L (r σ c) :=
    ((σ.restrictScalars a).restrictNormal_commutes b c).symm
  have hinj : Function.Injective r := by
    intro σ τ h
    apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.ext
    intro x
    have hmem : x ∈ Algebra.adjoin K (Set.range (algebraMap b L)) := by
      rw [hgen]
      trivial
    exact (AlgHom.eqOn_adjoin_iff.mpr (by
      rintro _ ⟨c, rfl⟩
      change σ (algebraMap b L c) = τ (algebraMap b L c)
      rw [hr, hr, h])) hmem
  have hbij : Function.Bijective r := by
    apply (Nat.bijective_iff_injective_and_card _).mpr
    exact ⟨hinj, (IsGalois.card_aut_eq_finrank K L).trans
      (hdegree.trans (IsGalois.card_aut_eq_finrank a b).symm)⟩
  exact ⟨hdegree, MulEquiv.ofBijective r hbij, hr⟩

private theorem constantsAreBase_of_full
    {b L : Type*} [Field b] [Finite b] [Field L] [Algebra b L]
    [Algebra (RatFunc b) L] [IsScalarTower b (RatFunc b) L] [FunctionField b L]
    (hfull : ∀ x : L, IsAlgebraic b x → x ∈ (algebraMap b L).range) :
    ConstantsAreBase b L := by
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ LSpace (0 : Divisor (algebraicClosure b L) L) := by
      apply mem_lSpace_iff_ord.mpr
      rcases mem_lSpace_iff_ord.mp hx with h | h
      · exact Or.inl h
      · exact Or.inr fun w => h (w.forgetConstants (K := b))
    rw [constantsAreBase_fullConstants b L] at hx'
    obtain ⟨z, rfl⟩ := hx'
    exact hfull (z : L) (mem_algebraicClosure_iff.mp z.property)
  · rintro _ ⟨c, rfl⟩
    exact algebraMap_mem_lSpace_zero c

private theorem finrank_fullConstants
    {a b L : Type*} [Field a] [Field b] [Field L] [Algebra a b] [Algebra a L]
    [Algebra b L] [IsScalarTower a b L] [FiniteDimensional a b]
    (hL : ∀ x : L, IsAlgebraic b x → x ∈ (algebraMap b L).range) :
    Module.finrank a (algebraicClosure a L) = Module.finrank a b := by
  let f : b →ₐ[a] algebraicClosure a L :=
    (IsScalarTower.toAlgHom a b L).codRestrict (algebraicClosure a L).toSubalgebra (by
      intro x
      exact mem_algebraicClosure_iff.mpr
        ((Algebra.IsAlgebraic.isAlgebraic (R := a) x).algHom (IsScalarTower.toAlgHom a b L)))
  have hsurj : Function.Surjective f := by
    intro x
    have hx := (mem_algebraicClosure_iff.mp x.property).tower_top (L := b)
    obtain ⟨y, hy⟩ := hL x.val hx
    exact ⟨y, Subtype.ext hy⟩
  exact (AlgEquiv.ofBijective f ⟨f.injective, hsurj⟩).toLinearEquiv.finrank_eq.symm

private theorem nativeRayTransfer_degree_of_constantDegree
    {a K L : Type*} [Field a] [Finite a] [Field K] [Field L]
    [Algebra a K] [Algebra a L] [Algebra K L] [IsScalarTower a K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Algebra (RatFunc a) K] [IsScalarTower a (RatFunc a) K] [FunctionField a K]
    [Algebra (RatFunc a) L] [IsScalarTower a (RatFunc a) L] [FunctionField a L]
    [HasPrincipalDivisors a K] [HasPrincipalDivisors a L]
    (hK : Module.finrank a (algebraicClosure a K) = 1)
    (hL : Module.finrank a (algebraicClosure a L) = Module.finrank K L)
    (i : L →ₐ[K] SeparableClosure K) (m : RayClass.Modulus a K)
    (hm : ∀ v, m v ≤ 1) (x : localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) :
    rayAbelianDegree (reindexAlongPlaces L m) (nativeRayTransferOfEmbedding K L i a m hm x) =
      rayAbelianDegree m x := by
  have hnorm (d : IdeleClassGroup a K) :
      IdeleClassGroup.normalizedDegree (IdeleClassGroup.baseChange (L := L) d) =
        IdeleClassGroup.normalizedDegree d := by
    apply Multiplicative.ext
    have h := IdeleClassGroup.fullConstants_mul_normalizedDegree_baseChange (L := L) d
    rw [hL, hK, Nat.cast_one, mul_one] at h
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := K) (M := L)).ne') h
  let T := nativeRayTransferOfEmbedding K L i a m hm
  have hsame : (fun x => rayAbelianDegree (reindexAlongPlaces L m) (T x)) =
      rayAbelianDegree m := by
    apply (denseRange_rayClassAbsoluteArtin m).equalizer
    · exact (continuous_rayAbelianDegree (reindexAlongPlaces L m)).comp T.continuous_toFun
    · exact continuous_rayAbelianDegree m
    · funext r
      obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective (rayClassSubgroup m) r
      obtain ⟨w, rfl⟩ := IdeleClassGroup.mk_surjective d
      change rayAbelianDegree (reindexAlongPlaces L m) (T (rayClassAbsoluteArtin m
        (ideleToRayClass m w))) = rayAbelianDegree m
          (rayClassAbsoluteArtin m (ideleToRayClass m w))
      rw [show T (rayClassAbsoluteArtin m (ideleToRayClass m w)) = _ from
        (rayClassBaseChange_artin i m hm (ideleToRayClass m w)).symm,
        rayClassBaseChange_idele]
      rw [show ideleToRayClass m w = QuotientGroup.mk' (rayClassSubgroup m)
        (IdeleClassGroup.mk w) from rfl,
        show ideleToRayClass (reindexAlongPlaces L m) (IdeleGroup.baseChange w) =
          QuotientGroup.mk' (rayClassSubgroup (reindexAlongPlaces L m))
            (IdeleClassGroup.mk (IdeleGroup.baseChange w)) from rfl,
        rayAbelianDegree_rayClassAbsoluteArtin_mk, rayAbelianDegree_rayClassAbsoluteArtin_mk,
        ← IdeleClassGroup.baseChange_mk, hnorm]
  exact congrFun hsame x

private theorem nativeRayTransfer_degree_and_injective_of_constantCompositum
    {a b K L : Type*} [Field a] [Finite a] [Field b] [Finite b] [Field K] [Field L]
    [Algebra a b] [FiniteDimensional a b] [Algebra a K] [Algebra a L]
    [Algebra b L] [Algebra K L] [IsScalarTower a b L] [IsScalarTower a K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Algebra (RatFunc a) K] [IsScalarTower a (RatFunc a) K] [FunctionField a K]
    [Algebra (RatFunc a) L] [IsScalarTower a (RatFunc a) L] [FunctionField a L]
    [Algebra (RatFunc b) L] [IsScalarTower b (RatFunc b) L] [FunctionField b L]
    [HasPrincipalDivisors a K] [HasPrincipalDivisors a L] [HasPrincipalDivisors b L]
    (hgen : IntermediateField.adjoin b (Set.range (algebraMap K L)) = ⊤)
    (hK : ∀ x : K, IsAlgebraic a x → x ∈ (algebraMap a K).range)
    (hL : ∀ x : L, IsAlgebraic b x → x ∈ (algebraMap b L).range)
    (i : L →ₐ[K] SeparableClosure K) (m : RayClass.Modulus a K)
    (hm : ∀ v, m v ≤ 1) :
    (∀ x, rayAbelianDegree (reindexAlongPlaces L m)
        (nativeRayTransferOfEmbedding K L i a m hm x) = rayAbelianDegree m x) ∧
      Function.Injective (nativeRayTransferOfEmbedding K L i a m hm) := by
  have : IsCurveOver a L := FunctionField.isCurveOver a L
  have hconstants := (Algebra.isIntegral_and_adjoin_of_adjoin_original_eq_top (k := a) hgen).2
  have he (w : Place a L) : w.ramificationIndex K = 1 := by
    have h := Place.ramificationIndex_forgetConstants_eq_one_of_adjoin_range_eq_top
      (K := a) (K' := b) (F := K) (F' := L) hconstants (w.extendConstants b)
    have hw : (w.extendConstants b).forgetConstants (K := a) = w := Place.ext rfl
    rwa [hw] at h
  obtain ⟨hdegree, ρ, hρ⟩ := exists_constantCompositumRestriction hconstants hK
  have h₁ : Module.finrank a (algebraicClosure a K) = 1 :=
    (finrank_fullConstants (a := a) (b := a) hK).trans (Module.finrank_self a)
  have h₂ : Module.finrank a (algebraicClosure a L) = Module.finrank K L :=
    (finrank_fullConstants (a := a) (b := b) hL).trans hdegree.symm
  have hd := nativeRayTransfer_degree_of_constantDegree h₁ h₂ i m hm
  refine ⟨hd, ?_⟩
  intro x y hxy
  have heq : rayAbelianDegree m y = rayAbelianDegree m x :=
    (hd y).symm.trans ((congrArg (rayAbelianDegree (reindexAlongPlaces L m)) hxy).symm.trans (hd x))
  exact nativeRayTransfer_injOn_degreeFiber_of_fullConstants
    ρ hρ (constantsAreBase_of_full hL) he i m hm (rayAbelianDegree m x) rfl heq hxy

private theorem rayAbelianDegree_quotientMulEquivOfEq_forget
    {a b L : Type*} [Field a] [Finite a] [Field b] [Finite b] [Field L]
    [Algebra a b] [Algebra a L] [Algebra b L] [IsScalarTower a b L]
    [Algebra.IsIntegral a b]
    [Algebra (RatFunc a) L] [IsScalarTower a (RatFunc a) L] [FunctionField a L]
    [Algebra (RatFunc b) L] [IsScalarTower b (RatFunc b) L] [FunctionField b L]
    [HasPrincipalDivisors a L] [HasPrincipalDivisors b L]
    (s : RayClass.Modulus a L) (t : RayClass.Modulus b L)
    (h : artinRaySubgroup s = artinRaySubgroup t)
    (x : localAbsoluteAbelianProfinite L ⧸ artinRaySubgroup s) :
    rayAbelianDegree t (QuotientGroup.quotientMulEquivOfEq h x) = rayAbelianDegree s x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (artinRaySubgroup s) x
  have hg : QuotientGroup.quotientMulEquivOfEq h (QuotientGroup.mk' (artinRaySubgroup s) g) =
      QuotientGroup.mk' (artinRaySubgroup t) g := QuotientGroup.quotientMulEquivOfEq_mk h g
  rw [hg, rayAbelianDegree_mk, rayAbelianDegree_mk,
    absoluteAbelianDegree_forgetConstants a b L]

/-- Reindexing the target ray subgroup along a change of constants
preserves degree and injectivity of the original transfer. -/
private theorem rayTransfer_degree_and_injective_of_constantCompositum
    {a b K L : Type*} [Field a] [Finite a] [Field b] [Finite b] [Field K] [Field L]
    [Algebra a b] [FiniteDimensional a b] [Algebra a K] [Algebra a L]
    [Algebra b L] [Algebra K L] [IsScalarTower a b L] [IsScalarTower a K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Algebra (RatFunc a) K] [IsScalarTower a (RatFunc a) K] [FunctionField a K]
    [Algebra (RatFunc a) L] [IsScalarTower a (RatFunc a) L] [FunctionField a L]
    [Algebra (RatFunc b) L] [IsScalarTower b (RatFunc b) L] [FunctionField b L]
    [HasPrincipalDivisors a K] [HasPrincipalDivisors a L] [HasPrincipalDivisors b L]
    (hgen : IntermediateField.adjoin b (Set.range (algebraMap K L)) = ⊤)
    (hK : ∀ x : K, IsAlgebraic a x → x ∈ (algebraMap a K).range)
    (hL : ∀ x : L, IsAlgebraic b x → x ∈ (algebraMap b L).range)
    (i : L →ₐ[K] SeparableClosure K) (m : RayClass.Modulus a K)
    (n : RayClass.Modulus b L) (hm : ∀ v, m v ≤ 1) (hn : ∀ w, n w ≤ 1)
    (hmod : modulusForgetConstants a b L n = reindexAlongPlaces L m)
    (T : (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) →
      (localAbsoluteAbelianProfinite L ⧸ artinRaySubgroup n))
    (hT : ∀ x, T x =
      QuotientGroup.quotientMulEquivOfEq ((congrArg artinRaySubgroup hmod.symm).trans
        (artinRaySubgroup_modulusForgetConstants a b L n hn))
          (nativeRayTransferOfEmbedding K L i a m hm x)) :
    (∀ x, rayAbelianDegree n (T x) = rayAbelianDegree m x) ∧ Function.Injective T := by
  obtain ⟨hdegree, hinj⟩ := nativeRayTransfer_degree_and_injective_of_constantCompositum
    hgen hK hL i m hm
  have hq : artinRaySubgroup (reindexAlongPlaces L m) = artinRaySubgroup n :=
    (congrArg artinRaySubgroup hmod.symm).trans
      (artinRaySubgroup_modulusForgetConstants a b L n hn)
  refine ⟨fun x => ?_, fun x y hxy => ?_⟩
  · exact (congrArg (rayAbelianDegree n) (hT x)).trans
      ((rayAbelianDegree_quotientMulEquivOfEq_forget (reindexAlongPlaces L m) n hq _).trans
        (hdegree x))
  · exact hinj ((QuotientGroup.quotientMulEquivOfEq hq).injective
      ((hT x).symm.trans (hxy.trans (hT y))))

universe u

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
  nativeConstantCoverCompactification_smoothOfRelativeDimension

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

local notation "ZE" => constantBaseChangeCompactification k E (j ≫ c)
local notation "ZF" => constantBaseChangeCompactification k F (j ≫ c)
local notation "KE" => Scheme.functionField ZE
local notation "KF" => Scheme.functionField ZF
local notation "cE" => constantBaseChangeCompactificationStructure k E c
local notation "cF" => constantBaseChangeCompactificationStructure k F c
local notation "jE" => constantBaseChangeOpen k E c j
local notation "jF" => constantBaseChangeOpen k F c j
local notation "mE" => Inertia.openSourceBoundaryModulus cE jE
local notation "mF" => Inertia.openSourceBoundaryModulus cF jF
local notation "r" => constantIntermediatePullbackMap k κ E F hEF (j ≫ c)

omit [Finite k] [FiniteDimensional k E] [IsIntegral C] [IsNormalIntegral C]
  [IsProper c] [GeometricallyConnected c] in
private theorem constantCoverSource_fullConstants :
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ x : KE, IsAlgebraic E x → x ∈ (algebraMap E KE).range := by
  intro coefficient
  have : GeometricallyConnected (jE ≫ cE) := by
    rw [constantBaseChangeOpen_structure]
    exact MorphismProperty.pullback_fst
      (P := (show MorphismProperty Scheme from @GeometricallyConnected))
      (originalConstantFieldCover k E).hom (j ≫ c) inferInstance
  have : GeometricallyIntegral (jE ≫ cE) :=
    Smooth.geometricallyIntegral_of_geometricallyConnected (jE ≫ cE)
  let pE := Scheme.fromSpecStalk ZE (genericPoint ZE)
  have hpE : pE ≫ (jE ≫ cE) = Spec.map (CommRingCat.ofHom (algebraMap E KE)) :=
    fromSpecStalk_genericPoint_comp_base (jE ≫ cE)
  exact GeometricallyIntegral.genericFieldSource_fullConstants (jE ≫ cE) pE hpE

variable [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  [IsLocallyNoetherian X]
  (Ω : Type u) [Field Ω] [Algebra X.functionField Ω]
  [IsSepClosure X.functionField Ω] [IsSepClosed Ω]

/-- Transfer for the actual constant cover preserves degree in the
normalizations defined by the two arithmetic Frobenius generators, and is
injective. This includes proper curves with empty boundary. -/
theorem constantCoverRayTransfer_degree_and_injective :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF]
      [FunctionField F KF] [HasPrincipalDivisors F KF],
    let modulusE : FunctionField.RayClass.Modulus E KE := mE
    let modulusF : FunctionField.RayClass.Modulus F KF := mF
    let T := constantCoverRayTransfer k κ E c j Ω F hEF
    (∀ x, rayAbelianDegree modulusF (T x) = rayAbelianDegree modulusE x) ∧
      Function.Injective T := by
  intro finiteE finiteF coefficientE coefficientF rationalE towerE functionFieldE principalE
    rationalF towerF functionFieldF principalF modulusE modulusF T
  have : CategoryTheory.PreGaloisCategory.IsConnected (FiniteEtale.mk r) := by
    let W := FiniteEtale.mk r
    let : ConnectedSpace W.left := nestedConstantCover_connected k κ (j ≫ c) F
    exact isConnected_of_connectedSpace_left W
  let : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
  let : Algebra KE KF := finiteEtaleFunctionFieldAlgebra (FiniteEtale.mk r)
  let : Algebra E KF := ((algebraMap F KF).comp (algebraMap E F)).toAlgebra
  have : IsScalarTower E F KF := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower E KE KF := constantCoverSource_coefficientTower k κ E F hEF c j
  have : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  have : FiniteDimensional E F := FiniteDimensional.right k E F
  have : FiniteDimensional KE KF :=
    finiteDimensional_functionField_of_finiteEtale_isConnected (FiniteEtale.mk r)
  have : IsGalois KE KF :=
    isGalois_functionField_of_isGalois_finiteEtale (FiniteEtale.mk r)
      (constantIntermediatePullback_isGalois k κ E (j ≫ c)
        (X.genericExtensionMorphism Ω) F hEF)
  let presentation := ClassFieldTheory.FunctionField.finiteExtensionRatFuncAlgebra E KE KF
  let : Algebra (RatFunc E) KF := presentation.val
  have : IsScalarTower E (RatFunc E) KF := presentation.property.1
  have : FunctionField E KF := presentation.property.2
  have : HasPrincipalDivisors E KF := FunctionField.hasPrincipalDivisors_of_extendedConstants E F KF
  let : Algebra KE Ω := (constantCoverSourceEmbedding k κ E c j Ω).toAlgebra
  let : Algebra KF Ω := (constantCoverSourceEmbedding k κ F c j Ω).toAlgebra
  have : IsScalarTower KE KF Ω := constantCoverSource_scalarTower k κ E c j Ω F hEF
  have : IsSepClosure KE Ω := constantCoverSource_isSepClosure k κ E c j Ω
  let eE := IsSepClosure.equiv KE (SeparableClosure KE) Ω
  let i := coverSourceNativeEmbedding KE KF Ω eE
  have hgen : IntermediateField.adjoin F (Set.range (algebraMap KE KF)) = ⊤ :=
    constantCoverSource_adjoin_constants k κ E F hEF c j
  have hmod : modulusForgetConstants E F KF modulusF = reindexAlongPlaces KF modulusE :=
    constantCoverSource_boundaryModulus k κ E F hEF c j
  exact rayTransfer_degree_and_injective_of_constantCompositum
    (a := E) (b := F) (K := KE) (L := KF) hgen
    (constantCoverSource_fullConstants k κ E c j)
    (constantCoverSource_fullConstants k κ F c j) i modulusE modulusF
    (Inertia.openSourceBoundaryModulus_le_one cE jE)
    (Inertia.openSourceBoundaryModulus_le_one cF jF) hmod T
    (fun z => constantCoverRayTransfer_artin k κ E F hEF c j Ω z)

/-- The actual transfer between the tame abelianized fundamental groups of
the constant covers is injective, in particular on the Frobenius fibre. -/
theorem constantCoverTameTransfer_injective :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF]
      [FunctionField F KF] [HasPrincipalDivisors F KF],
    Function.Injective (constantCoverTameTransfer k κ E c j Ω F hEF) := by
  intro finiteE finiteF coefficientE coefficientF rationalE towerE functionFieldE principalE
    rationalF towerF functionFieldF principalF
  let e := constantCoverRayTameAbelianEquiv k κ E c j Ω
  let f := constantCoverRayTameAbelianEquiv k κ F c j Ω
  let T := constantCoverTameTransfer k κ E c j Ω F hEF
  have hinj := (constantCoverRayTransfer_degree_and_injective k κ E F hEF c j Ω).2
  intro x y hxy
  change T x = T y at hxy
  apply e.symm.injective
  apply hinj
  change f.symm (T (e (e.symm x))) = f.symm (T (e (e.symm y)))
  rw [e.apply_symm_apply, e.apply_symm_apply, hxy]

end EtaleFundamentalGroups.Tame
