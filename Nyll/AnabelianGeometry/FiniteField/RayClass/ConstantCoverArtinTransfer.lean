module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Places.Residue.ExactConstantExtensionDegree
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.SourcePlaces
public import Nyll.AnabelianGeometry.FiniteField.RayClass.GeometricRayTransfer
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.LocalGlobalCompatibility
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayBaseChange
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayEmbedding
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.NativeRayNorm

/-! # Transfer and norm on Artin symbols in a tower of constants -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u

open AlgebraicCurve FunctionField TopologicalSpace

private theorem quotientMulEquivOfEq_apply_mk'
    {G : Type*} [Group G] {M N : Subgroup G} [M.Normal] [N.Normal] (h : M = N) (x : G) :
    QuotientGroup.quotientMulEquivOfEq h (QuotientGroup.mk' M x) = QuotientGroup.mk' N x :=
  QuotientGroup.quotientMulEquivOfEq_mk h x

/-- Two transfers induced by the same map on representatives agree after
identifying the target subgroups. -/
private theorem quotientTransfer_of_mk
    {G H : Type*} [Group G] [Group H] (M : Subgroup G) [M.Normal]
    {N N' : Subgroup H} [N.Normal] [N'.Normal] (h : N = N') (f : G → H)
    (T : (G ⧸ M) → (H ⧸ N')) (U : (G ⧸ M) → (H ⧸ N))
    (hT : ∀ b, T (QuotientGroup.mk' M b) = QuotientGroup.mk' N' (f b))
    (hU : ∀ b, U (QuotientGroup.mk' M b) = QuotientGroup.mk' N (f b))
    (a : G ⧸ M) : T a = QuotientGroup.quotientMulEquivOfEq h (U a) := by
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective M a
  rw [hT, hU, quotientMulEquivOfEq_apply_mk']

section RationalPlaceTransfer

open LocalClassFieldTheory FunctionField.RayClass
open scoped AlgebraicCurve.Place

private theorem forgetConstants_unique_place_of_rational
    {a b K L : Type*} [Field a] [Field b] [Field K] [Field L]
    [Algebra a b] [Algebra a K] [Algebra b L] [Algebra a L] [Algebra K L]
    [IsScalarTower a b L] [IsScalarTower a K L] [Algebra.IsIntegral a b] [FiniteDimensional K L]
    (hgen : IntermediateField.adjoin b (Set.range (algebraMap K L)) = ⊤)
    (w : Place b L) (hrat : ((w.forgetConstants (K := a)).restrict K).IsRational)
    (z : Place a L) (hz : z.restrict K = (w.forgetConstants (K := a)).restrict K) :
    z = w.forgetConstants (K := a) := by
  have hw : z.extendConstants b = w :=
    Place.eq_of_comap_toValuationSubring_eq_of_isRational hgen _ hrat (z.extendConstants b) w
      (congrArg (fun v : Place a K => v.toValuationSubring) hz) rfl
  exact Place.ext (congrArg (fun v : Place b L => v.toValuationSubring) hw)

private theorem baseChange_placeIdele_of_unique
    {a K L : Type*} [Field a] [Field K] [Field L]
    [Algebra a K] [Algebra a L] [Algebra K L] [IsScalarTower a K L] [FiniteDimensional K L]
    (w : Place a L) (hunique : ∀ z : Place a L, z.restrict K = w.restrict K → z = w)
    (x : (w.restrict K).adicCompletionˣ) :
    IdeleGroup.baseChange (k := a) (K := K) (L := L) (IdeleGroup.placeIdele (w.restrict K) x) =
      IdeleGroup.placeIdele w (IdeleGroup.localBaseChange (K := K) w x) := by
  apply IdeleGroup.ext
  intro z
  rw [IdeleGroup.component_baseChange]
  change IdeleGroup.localBaseChange (K := K) z
    (IdeleGroup.component (z.restrict K) (IdeleGroup.placeIdele (w.restrict K) x)) =
    IdeleGroup.component z (IdeleGroup.placeIdele w (IdeleGroup.localBaseChange (K := K) w x))
  by_cases hz : z = w
  · subst z
    rw [IdeleGroup.component_placeIdele_same, IdeleGroup.component_placeIdele_same]
  · have hr : z.restrict K ≠ w.restrict K := fun h => hz (hunique z h)
    rw [IdeleGroup.component_placeIdele_of_ne _ _ _ hr,
      IdeleGroup.component_placeIdele_of_ne _ _ _ hz, map_one]

private theorem nativeRayTransfer_frobenius_of_unique
    {a K L : Type*} [Field a] [Finite a] [Field K] [Field L]
    [Algebra a K] [Algebra a L] [Algebra K L] [IsScalarTower a K L]
    [Algebra (RatFunc a) K] [IsScalarTower a (RatFunc a) K] [FunctionField a K]
    [Algebra (RatFunc a) L] [IsScalarTower a (RatFunc a) L] [FunctionField a L]
    [HasPrincipalDivisors a K] [HasPrincipalDivisors a L] [FiniteDimensional K L] [IsGalois K L]
    (i : L →ₐ[K] SeparableClosure K) (m : FunctionField.RayClass.Modulus a K)
    (hm : ∀ v, m v ≤ 1) (w : Place a L) (hw : m (w.restrict K) = 0)
    (hunique : ∀ z : Place a L, z.restrict K = w.restrict K → z = w)
    (he : w.ramificationIndex K = 1) :
    nativeRayTransferOfEmbedding K L i a m hm (arithmeticRayFrobenius m (w.restrict K) hw) =
      arithmeticRayFrobenius (reindexAlongPlaces L m) w hw := by
  let x := (unramifiedLocalRayFactorEquiv m (w.restrict K) hw).symm
    (Multiplicative.ofAdd (1 : ℤ))
  let n := reindexAlongPlaces L m
  let y := localRayBaseChange (L := L) m w x
  have hsingle : restrictedRayBaseChange (L := L) m
      (localRayToRestrictedProduct m (w.restrict K) x) = localRayToRestrictedProduct n w y := by
    apply RestrictedProduct.ext
    intro z
    change restrictedRayBaseChange (L := L) m
      (localRayToRestrictedProduct m (w.restrict K) x) z = localRayToRestrictedProduct n w y z
    by_cases hz : z = w
    · subst z
      rw [restrictedRayBaseChange_apply, localRayToRestrictedProduct_same,
        localRayToRestrictedProduct_same]
    · have hr : z.restrict K ≠ w.restrict K := fun h => hz (hunique z h)
      rw [restrictedRayBaseChange_apply,
        localRayToRestrictedProduct_of_ne m (w.restrict K) (z.restrict K) x hr,
        map_one, localRayToRestrictedProduct_of_ne n w z y hz]
  have horder : (localRayFactorOrder n w y).toAdd = 1 := by
    rw [localRayFactorOrder_baseChange, he, Nat.cast_one, one_mul]
    exact congrArg Multiplicative.toAdd
      ((unramifiedLocalRayFactorEquiv m (w.restrict K) hw).apply_symm_apply _)
  have hsquare : restrictedProductAbsoluteArtin n
      (restrictedRayBaseChange (L := L) m (localRayToRestrictedProduct m (w.restrict K) x)) =
      nativeRayTransferOfEmbedding K L i a m hm (arithmeticRayFrobenius m (w.restrict K) hw) :=
    restrictedProductAbsoluteArtin_baseChange_transferOfEmbedding K L i a m hm
      (localRayToRestrictedProduct m (w.restrict K) x)
  have hw' : n w = 0 := hw
  have hvalue : localRayAbsoluteArtin n w y = arithmeticRayFrobenius n w hw' := by
    rw [localRayAbsoluteArtin_eq_arithmeticFrobenius_zpow n w hw', horder, zpow_one]
  exact hsquare.symm.trans ((congrArg (restrictedProductAbsoluteArtin n) hsingle).trans hvalue)

/-- Evaluate the Artin symbol in the fixed completed extension. -/
@[irreducible] private noncomputable def completedArtinValue
    {A B : Type u} [Field A] [Field B] [TopologicalSpace A]
    (r : ValuativeRel A) (localField : @IsNonarchimedeanLocalField A _ r _)
    (a : Algebra A B) (degree : @FiniteDimensional A B _ _ a.toModule)
    (galois : @IsAbelianGalois A B _ _ a) (x : Aˣ) (z : B) : B :=
  @LocalClassFieldTheory.abelianLocalArtinMonoidHom A B
    _ _ a r _ localField degree galois x z

/-- Evaluate a reciprocity identity before specializing the two local fields. -/
private theorem completedArtinValue_of_automorphism
    {A B : Type u} [Field A] [Field B] [TopologicalSpace A]
    (r : ValuativeRel A) (localField : @IsNonarchimedeanLocalField A _ r _)
    (a : Algebra A B) (degree : @FiniteDimensional A B _ _ a.toModule)
    (galois : @IsAbelianGalois A B _ _ a) (x : Aˣ)
    (σ : @AlgEquiv A B B _ _ _ _ a.toSMul a.toSMul)
    (h : σ = @LocalClassFieldTheory.abelianLocalArtinMonoidHom A B
      _ _ a r _ localField degree galois x) (z : B) :
    σ z = completedArtinValue r localField a degree galois x z := by
  subst σ
  unfold completedArtinValue
  rfl

/-- A native local symbol and its completed symbol agree on the original
field inside the completion. -/
private theorem localArtin_algebraMap
    {a L D : Type u} [Field a] [Finite a] [Field L] [Field D]
    [Algebra a L] [Algebra a D] [Algebra L D] [IsScalarTower a L D]
    [Algebra (RatFunc a) L] [IsScalarTower a (RatFunc a) L] [FunctionField a L]
    [HasPrincipalDivisors a L] [HasPrincipalDivisors a D]
    [FiniteDimensional L D] [IsAbelianGalois L D]
    (w : Place a D) (x : (w.restrict L).adicCompletionˣ) (z : D) :
    let A := (w.restrict L).adicCompletion
    let B := w.adicCompletion
    let r : ValuativeRel A := placeCompletionValuativeRel (w.restrict L)
    have localField : @IsNonarchimedeanLocalField A _ r _ :=
      placeCompletion_isNonarchimedeanLocalField (w.restrict L)
    let α : Algebra A B := Place.kw_ffgc_algebraAdicCompletionComap L w
    have degree : @FiniteDimensional A B _ _ α.toModule :=
      Place.kw_ffgc_finiteDimensional_adicCompletion L w
    have galois : @IsAbelianGalois A B _ _ α :=
      IdeleGroup.completionIsAbelianGalois (K := L) w
    algebraMap D B (localArtin (K := L) w x z) =
      completedArtinValue r localField α degree galois x⁻¹
        (algebraMap D B z) := by
  intro A B relation localField α degree galois
  let s := localDecompositionArtin (K := L) w x
  have h := completedArtinValue_of_automorphism relation localField α degree galois x⁻¹
    (IdeleGroup.decompositionCompletionEquiv (K := L) w s)
    (localDecompositionArtin_completion_universe (K := L) w x) (algebraMap D B z)
  exact (IdeleGroup.decompositionCompletionEquiv_algebraMap (K := L) w s z).symm.trans h

/-- The maps on the actual completions agree on the dense original field,
independently of which finite constant field indexes the places. -/
private theorem completionComap_forgetConstants
    {a b L D : Type u} [Field a] [Field b] [Field L] [Field D]
    [Algebra a b] [Algebra a L] [Algebra b L]
    [Algebra a D] [Algebra b D] [Algebra L D] [Algebra.IsIntegral L D]
    [IsScalarTower a b D] [IsScalarTower a L D] [IsScalarTower b L D]
    (w : Place b D) :
    let u := w.forgetConstants (K := a)
    (Place.kw_ffgc_adicCompletionComap L u : (w.restrict L).adicCompletion →+* w.adicCompletion) =
      Place.kw_ffgc_adicCompletionComap L w := by
  intro u
  let A := (w.restrict L).adicCompletion
  let B := w.adicCompletion
  let f : A →+* B := Place.kw_ffgc_adicCompletionComap L u
  let g : A →+* B := Place.kw_ffgc_adicCompletionComap L w
  have hdense : DenseRange (algebraMap L A) :=
    IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap L (w.restrict L).heightOneSpectrum
  have hf : Continuous f := Place.continuous_adicCompletionComap L u
  have hg : Continuous g := Place.continuous_adicCompletionComap L w
  have h : (f : A → B) = g :=
    hdense.equalizer hf hg (by
      funext z
      exact (Place.adicCompletionComap_algebraMap_algebraMap L u z).symm.trans
        (Place.adicCompletionComap_algebraMap_algebraMap L w z))
  exact RingHom.ext (fun z => congrFun h z)

/-- Restriction and reindexing give the same valuation on the same
completion of the original base field. -/
private theorem completionValuativeRel_forgetConstants
    {a b L D : Type u} [Field a] [Field b] [Field L] [Field D]
    [Algebra a b] [Algebra a L] [Algebra b L]
    [Algebra a D] [Algebra b D] [Algebra L D] [Algebra.IsIntegral L D]
    [IsScalarTower a b D] [IsScalarTower a L D] [IsScalarTower b L D]
    (w : Place b D) :
    let u := w.forgetConstants (K := a)
    (placeCompletionValuativeRel (u.restrict L) : ValuativeRel (w.restrict L).adicCompletion) =
      placeCompletionValuativeRel (w.restrict L) := by
  rfl

/-- The Artin symbol on fixed local fields depends on the actual algebra
map, so equal completion algebras give the same value. -/
private theorem abelianLocalArtin_apply_eq_of_algebra_eq
    {A B : Type u} [Field A] [Field B] [TopologicalSpace A]
    (r₁ r₂ : ValuativeRel A) (hr : r₁ = r₂)
    (local₁ : @IsNonarchimedeanLocalField A _ r₁ _)
    (local₂ : @IsNonarchimedeanLocalField A _ r₂ _)
    (a₁ a₂ : Algebra A B) (h : a₁ = a₂)
    (finite₁ : @FiniteDimensional A B _ _ a₁.toModule)
    (finite₂ : @FiniteDimensional A B _ _ a₂.toModule)
    (galois₁ : @IsAbelianGalois A B _ _ a₁)
    (galois₂ : @IsAbelianGalois A B _ _ a₂) (x : Aˣ) (z : B) :
    completedArtinValue r₁ local₁ a₁ finite₁ galois₁ x z =
      completedArtinValue r₂ local₂ a₂ finite₂ galois₂ x z := by
  subst r₂
  subst a₂
  rfl

/-- The native local symbols at the same extending place agree when
viewed over either constant field. -/
private theorem localArtin_forgetConstants
    {a b L D : Type u} [Field a] [Finite a] [Field b] [Finite b] [Field L] [Field D]
    [Algebra a b] [Algebra a L] [Algebra b L] [IsScalarTower a b L] [Algebra.IsIntegral a b]
    [Algebra a D] [Algebra b D] [Algebra L D]
    [IsScalarTower a L D] [IsScalarTower b L D] [IsScalarTower a b D]
    [Algebra (RatFunc a) L] [IsScalarTower a (RatFunc a) L] [FunctionField a L]
    [Algebra (RatFunc b) L] [IsScalarTower b (RatFunc b) L] [FunctionField b L]
    [HasPrincipalDivisors a L] [HasPrincipalDivisors b L]
    [HasPrincipalDivisors a D] [HasPrincipalDivisors b D]
    [FiniteDimensional L D] [IsAbelianGalois L D]
    (w : Place b D) (x : (w.restrict L).adicCompletionˣ) :
    localArtin (K := L) (w.forgetConstants (K := a)) x =
      localArtin (K := L) w x := by
  let u := w.forgetConstants (K := a)
  apply AlgEquiv.ext
  intro z
  apply (algebraMap D w.adicCompletion).injective
  let A := (w.restrict L).adicCompletion
  let B := w.adicCompletion
  let r₁ : ValuativeRel A := placeCompletionValuativeRel (u.restrict L)
  let r₂ : ValuativeRel A := placeCompletionValuativeRel (w.restrict L)
  have hr : r₁ = r₂ := completionValuativeRel_forgetConstants (a := a) w
  let local₁ : @IsNonarchimedeanLocalField A _ r₁ _ :=
    placeCompletion_isNonarchimedeanLocalField (u.restrict L)
  let local₂ : @IsNonarchimedeanLocalField A _ r₂ _ :=
    placeCompletion_isNonarchimedeanLocalField (w.restrict L)
  let f₁ : A →+* B := Place.kw_ffgc_adicCompletionComap L u
  let f₂ : A →+* B := Place.kw_ffgc_adicCompletionComap L w
  have hf : f₁ = f₂ := completionComap_forgetConstants (a := a) w
  have ha : f₁.toAlgebra = f₂.toAlgebra := congrArg (fun f : A →+* B => f.toAlgebra) hf
  have d₁ : @FiniteDimensional A B _ _ f₁.toAlgebra.toModule :=
    Place.kw_ffgc_finiteDimensional_adicCompletion L u
  have d₂ : @FiniteDimensional A B _ _ f₂.toAlgebra.toModule :=
    Place.kw_ffgc_finiteDimensional_adicCompletion L w
  have g₁ : @IsAbelianGalois A B _ _ f₁.toAlgebra :=
    IdeleGroup.completionIsAbelianGalois (K := L) u
  have g₂ : @IsAbelianGalois A B _ _ f₂.toAlgebra :=
    IdeleGroup.completionIsAbelianGalois (K := L) w
  let j₁ : D →+* B := algebraMap D u.adicCompletion
  let j₂ : D →+* B := algebraMap D w.adicCompletion
  have hj : j₁ = j₂ := rfl
  let symbol₁ : B → B := completedArtinValue r₁ local₁ f₁.toAlgebra d₁ g₁ x⁻¹
  let symbol₂ : B → B := completedArtinValue r₂ local₂ f₂.toAlgebra d₂ g₂ x⁻¹
  have hlocal : symbol₁ (j₁ z) = symbol₂ (j₁ z) :=
    abelianLocalArtin_apply_eq_of_algebra_eq r₁ r₂ hr local₁ local₂
      f₁.toAlgebra f₂.toAlgebra ha d₁ d₂ g₁ g₂ x⁻¹ (j₁ z)
  have hl := localArtin_algebraMap (a := a) (L := L) (D := D) u x z
  have hw := localArtin_algebraMap (a := b) (L := L) (D := D) w x z
  have hleft : j₂ (localArtin (K := L) u x z) = j₁ (localArtin (K := L) u x z) :=
    congrArg (fun t : D →+* B => t (localArtin (K := L) u x z)) hj.symm
  have hz := congrArg (fun f : D →+* B => symbol₂ (f z)) hj
  have hcompleted := hlocal.trans hz
  have hsource := hleft.trans hl
  have htarget := hcompleted.trans hw.symm
  have h := hsource.trans htarget
  exact h

/-- On a given finite abelian extension, the symbols over either constant
field are computed in the same completion at an extending place. -/
private theorem placeFiniteArtin_forgetConstants
    {a b L D : Type u} [Field a] [Finite a] [Field b] [Finite b] [Field L] [Field D]
    [Algebra a b] [Algebra a L] [Algebra b L] [IsScalarTower a b L] [Algebra.IsIntegral a b]
    [Algebra a D] [Algebra b D] [Algebra L D]
    [IsScalarTower a L D] [IsScalarTower b L D] [IsScalarTower a b D]
    [Algebra (RatFunc a) L] [IsScalarTower a (RatFunc a) L] [FunctionField a L]
    [Algebra (RatFunc b) L] [IsScalarTower b (RatFunc b) L] [FunctionField b L]
    [HasPrincipalDivisors a L] [HasPrincipalDivisors b L]
    [HasPrincipalDivisors a D] [HasPrincipalDivisors b D]
    [FiniteDimensional L D] [IsAbelianGalois L D]
    (v : Place b L) (x : v.adicCompletionˣ) :
    abelianFiniteArtin a L D
        (IdeleClassGroup.mk (IdeleGroup.placeIdele (v.forgetConstants (K := a)) x)) =
      abelianFiniteArtin b L D (IdeleClassGroup.mk (IdeleGroup.placeIdele v x)) := by
  obtain ⟨w, hw⟩ := Place.exists_restrict_eq (M := D) v
  subst v
  let u := w.forgetConstants (K := a)
  have hl := localArtin_forgetConstants (a := a) (L := L) w x
  exact (localArtin_eq_abelianFiniteArtin_placeIdele a L D u x).symm.trans
    (hl.trans (localArtin_eq_abelianFiniteArtin_placeIdele b L D w x))

/-- The local reciprocity homomorphism only uses the two original completed
fields, so the same one-place idele has the same symbol after reindexing
the constant field. -/
private theorem placeAbsoluteArtin_forgetConstants
    {a b L : Type u} [Field a] [Finite a] [Field b] [Finite b] [Field L]
    [Algebra a b] [Algebra a L] [Algebra b L] [IsScalarTower a b L] [Algebra.IsIntegral a b]
    [Algebra (RatFunc a) L] [IsScalarTower a (RatFunc a) L] [FunctionField a L]
    [Algebra (RatFunc b) L] [IsScalarTower b (RatFunc b) L] [FunctionField b L]
    [HasPrincipalDivisors a L] [HasPrincipalDivisors b L]
    (v : Place b L) (x : v.adicCompletionˣ) :
    absoluteArtin a L (IdeleClassGroup.mk (IdeleGroup.placeIdele (v.forgetConstants (K := a)) x)) =
      absoluteArtin b L (IdeleClassGroup.mk (IdeleGroup.placeIdele v x)) := by
  apply ProCGroups.ProC.OpenNormalSubgroup.eq_of_forall_quotientProj_eq
  intro U
  let S := SeparableClosure L
  let D := absoluteFiniteQuotientField L U
  let : Algebra a S := ((algebraMap L S).comp (algebraMap a L)).toAlgebra
  let : Algebra b S := ((algebraMap L S).comp (algebraMap b L)).toAlgebra
  let : Algebra (RatFunc a) S := ((algebraMap L S).comp (algebraMap (RatFunc a) L)).toAlgebra
  let : Algebra (RatFunc b) S := ((algebraMap L S).comp (algebraMap (RatFunc b) L)).toAlgebra
  have : IsScalarTower a L S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower b L S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower (RatFunc a) L S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower (RatFunc b) L S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower a (RatFunc a) S := IsScalarTower.of_algebraMap_eq (fun y =>
    congrArg (algebraMap L S) (IsScalarTower.algebraMap_apply a (RatFunc a) L y))
  have : IsScalarTower b (RatFunc b) S := IsScalarTower.of_algebraMap_eq (fun y =>
    congrArg (algebraMap L S) (IsScalarTower.algebraMap_apply b (RatFunc b) L y))
  have : IsScalarTower a b S := IsScalarTower.of_algebraMap_eq (fun y =>
    congrArg (algebraMap L S) (IsScalarTower.algebraMap_apply a b L y))
  have : IsScalarTower a b D := IsScalarTower.of_algebraMap_eq fun t =>
    Subtype.ext (IsScalarTower.algebraMap_apply a b S t)
  have : IsCurveOver a D := ClassFieldTheory.FunctionField.finiteExtension_isCurveOver a L D
  have : IsCurveOver b D := ClassFieldTheory.FunctionField.finiteExtension_isCurveOver b L D
  have : HasPrincipalDivisors a D := IsCurveOver.hasPrincipalDivisors
  have : HasPrincipalDivisors b D := IsCurveOver.hasPrincipalDivisors
  let c₁ : IdeleClassGroup a L :=
    IdeleClassGroup.mk (IdeleGroup.placeIdele (v.forgetConstants (K := a)) x)
  let c₂ : IdeleClassGroup b L := IdeleClassGroup.mk (IdeleGroup.placeIdele v x)
  have h := placeFiniteArtin_forgetConstants (a := a) (b := b) (L := L) (D := D) v x
  have coordinate := congrArg (absoluteFiniteQuotientEquiv L U).symm h
  exact (absoluteArtin_finiteProjection a L U c₁).trans
    (coordinate.trans (absoluteArtin_finiteProjection b L U c₂).symm)

/-- Reindexing the ray quotient along a change of constants transports the
Frobenius at the same valuation ring. -/
private theorem forgetConstants_arithmeticRayFrobenius
    {a b L : Type*} [Field a] [Finite a] [Field b] [Finite b] [Field L]
    [Algebra a b] [Algebra a L] [Algebra b L] [IsScalarTower a b L]
    [Algebra.IsIntegral a b]
    [Algebra (RatFunc a) L] [IsScalarTower a (RatFunc a) L] [FunctionField a L]
    [Algebra (RatFunc b) L] [IsScalarTower b (RatFunc b) L] [FunctionField b L]
    [HasPrincipalDivisors a L] [HasPrincipalDivisors b L]
    (n : FunctionField.RayClass.Modulus b L) (hn : ∀ w, n w ≤ 1)
    (w : Place b L) (hw : n w = 0)
    (d : FunctionField.RayClass.Modulus a L) (hd : d = modulusForgetConstants a b L n)
    (hq : artinRaySubgroup d = artinRaySubgroup n)
    (hz : d (w.forgetConstants (K := a)) = 0) :
    QuotientGroup.quotientMulEquivOfEq hq
        (arithmeticRayFrobenius d (w.forgetConstants (K := a)) hz) =
      arithmeticRayFrobenius n w hw := by
  subst d
  exact rayForgetConstantsEquiv_arithmeticFrobenius a b L n hn w hw

private theorem forgetConstants_ramificationIndex_eq_one
    {a b K L : Type*} [Field a] [Field b] [Field K] [Field L]
    [Algebra a b] [Algebra a K] [Algebra a L] [Algebra b L] [Algebra K L]
    [IsScalarTower a b L] [IsScalarTower a K L]
    [Algebra.IsAlgebraic a b] [Algebra.IsSeparable a b]
    (hgen : IntermediateField.adjoin b (Set.range (algebraMap K L)) = ⊤)
    (w : Place b L) :
    (w.forgetConstants (K := a)).ramificationIndex K = 1 := by
  obtain ⟨integral, h⟩ := Algebra.isIntegral_and_adjoin_of_adjoin_original_eq_top (k := a) hgen
  let : Algebra.IsIntegral K L := integral
  exact Place.ramificationIndex_forgetConstants_eq_one_of_adjoin_range_eq_top h w

/-- At a unique unramified prolongation, transfer of the Frobenius class
is compatible with forgetting constants in the upstairs modulus. -/
private theorem rayTransfer_arithmeticFrobenius_of_rational
    {a b K L : Type u} [Field a] [Finite a] [Field b] [Finite b] [Field K] [Field L]
    [Algebra a b] [Algebra a K] [Algebra a L] [Algebra b L] [Algebra K L]
    [IsScalarTower a K L] [IsScalarTower a b L] [Algebra.IsIntegral a b]
    [Algebra (RatFunc a) K] [IsScalarTower a (RatFunc a) K] [FunctionField a K]
    [Algebra (RatFunc a) L] [IsScalarTower a (RatFunc a) L] [FunctionField a L]
    [Algebra (RatFunc b) L] [IsScalarTower b (RatFunc b) L] [FunctionField b L]
    [HasPrincipalDivisors a K] [HasPrincipalDivisors a L] [HasPrincipalDivisors b L]
    [FiniteDimensional K L] [IsGalois K L]
    (i : L →ₐ[K] SeparableClosure K)
    (m : FunctionField.RayClass.Modulus a K) (n : FunctionField.RayClass.Modulus b L)
    (T : (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) →
      (localAbsoluteAbelianProfinite L ⧸ artinRaySubgroup n))
    (hT : ∀ z, T (QuotientGroup.mk' (artinRaySubgroup m) z) =
      QuotientGroup.mk' (artinRaySubgroup n) (nativeAbsoluteTransferOfEmbedding K L i z))
    (hm : ∀ v, m v ≤ 1) (hn : ∀ w, n w ≤ 1)
    (hmod : modulusForgetConstants a b L n = reindexAlongPlaces L m)
    (hgen : IntermediateField.adjoin b (Set.range (algebraMap K L)) = ⊤)
    (w : Place b L) (hw : n w = 0) (hv : m ((w.forgetConstants (K := a)).restrict K) = 0)
    (hrat : ((w.forgetConstants (K := a)).restrict K).IsRational) :
    T (arithmeticRayFrobenius m ((w.forgetConstants (K := a)).restrict K) hv) =
      arithmeticRayFrobenius n w hw := by
  have hq : artinRaySubgroup (reindexAlongPlaces L m) = artinRaySubgroup n :=
    (congrArg artinRaySubgroup hmod.symm).trans (artinRaySubgroup_modulusForgetConstants a b L n hn)
  let v := w.forgetConstants (K := a)
  have hunique := forgetConstants_unique_place_of_rational (a := a) hgen w hrat
  have : Algebra.IsSeparable a b := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have he := forgetConstants_ramificationIndex_eq_one (a := a) hgen w
  have htransfer := quotientTransfer_of_mk (artinRaySubgroup m) hq
    (nativeAbsoluteTransferOfEmbedding K L i) T (nativeRayTransferOfEmbedding K L i a m hm)
    hT (nativeRayTransferOfEmbedding_mk K L i a m hm) (arithmeticRayFrobenius m (v.restrict K) hv)
  have hnative := nativeRayTransfer_frobenius_of_unique i m hm v hv hunique he
  have hchange := forgetConstants_arithmeticRayFrobenius n hn w hw
    (reindexAlongPlaces L m) hmod.symm hq hv
  exact htransfer.trans ((congrArg (QuotientGroup.quotientMulEquivOfEq hq) hnative).trans hchange)

/-- A local principal symbol transfers to the symbol at its unique extending
place by literal base change on the completion. -/
private theorem rayTransfer_principalLocal_of_unique
    {a b K L : Type u} [Field a] [Finite a] [Field b] [Finite b] [Field K] [Field L]
    [Algebra a b] [Algebra a K] [Algebra a L] [Algebra b L] [Algebra K L]
    [IsScalarTower a K L] [IsScalarTower a b L] [Algebra.IsIntegral a b]
    [Algebra (RatFunc a) K] [IsScalarTower a (RatFunc a) K] [FunctionField a K]
    [Algebra (RatFunc a) L] [IsScalarTower a (RatFunc a) L] [FunctionField a L]
    [Algebra (RatFunc b) L] [IsScalarTower b (RatFunc b) L] [FunctionField b L]
    [HasPrincipalDivisors a K] [HasPrincipalDivisors a L] [HasPrincipalDivisors b L]
    [FiniteDimensional K L] [IsGalois K L]
    (i : L →ₐ[K] SeparableClosure K)
    (m : FunctionField.RayClass.Modulus a K) (n : FunctionField.RayClass.Modulus b L)
    (T : (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) →
      (localAbsoluteAbelianProfinite L ⧸ artinRaySubgroup n))
    (hT : ∀ z, T (QuotientGroup.mk' (artinRaySubgroup m) z) =
      QuotientGroup.mk' (artinRaySubgroup n) (nativeAbsoluteTransferOfEmbedding K L i z))
    (w : Place b L)
    (hunique : ∀ z : Place a L,
      z.restrict K = (w.forgetConstants (K := a)).restrict K → z = w.forgetConstants (K := a))
    (u : Kˣ) :
    let v := (w.forgetConstants (K := a)).restrict K
    T (localRayAbsoluteArtin m v (principalToRayRestrictedProduct m u v)) =
      localRayAbsoluteArtin n w (principalToRayRestrictedProduct n
        (Units.map (algebraMap K L) u) w) := by
  intro v
  let w₀ := w.forgetConstants (K := a)
  let x : v.adicCompletionˣ := Units.map (algebraMap K v.adicCompletion) u
  let y := IdeleGroup.localBaseChange (K := K) w₀ x
  have hidele :
      IdeleClassGroup.baseChange (k := a) (K := K) (L := L)
          (IdeleClassGroup.mk (IdeleGroup.placeIdele v x)) =
        IdeleClassGroup.mk (IdeleGroup.placeIdele w₀ y) :=
    (IdeleClassGroup.baseChange_mk (K := K) (L := L)
      (IdeleGroup.placeIdele v x)).trans
      (congrArg IdeleClassGroup.mk (baseChange_placeIdele_of_unique w₀ hunique x))
  have ht := (absoluteArtin_baseChange_transferOfEmbedding K L i a
    (IdeleClassGroup.mk (IdeleGroup.placeIdele v x))).symm.trans
      (congrArg (fun C : IdeleClassGroup a L => absoluteArtin a L C) hidele)
  have hc := placeAbsoluteArtin_forgetConstants (a := a) w y
  have hy : y = Units.map (algebraMap L w.adicCompletion).toMonoidHom
      (Units.map (algebraMap K L).toMonoidHom u) := by
    apply Units.ext
    exact (Place.adicCompletionComap_algebraMap_algebraMap K w₀ (u : K)).symm
  change T (localRayAbsoluteArtin m v (QuotientGroup.mk' (localHigherUnitGroup v (m v)) x)) =
    localRayAbsoluteArtin n w (QuotientGroup.mk' (localHigherUnitGroup w (n w))
      (Units.map (algebraMap L w.adicCompletion).toMonoidHom
      (Units.map (algebraMap K L).toMonoidHom u)))
  rw [localRayAbsoluteArtin_mk, hT, localRayAbsoluteArtin_mk]
  apply congrArg (QuotientGroup.mk' (artinRaySubgroup n))
  exact ht.trans (hc.trans (congrArg (fun z : w.adicCompletionˣ =>
    absoluteArtin b L (IdeleClassGroup.mk (IdeleGroup.placeIdele w z))) hy))

/-- In a finite extension of constants all places have ramification index one,
so pulling back the divisor only reindexes its coefficients. -/
private theorem pullbackDivisor_eq_reindexAlongPlaces_of_constantExtension
    {a b K L : Type*} [Field a] [Finite a] [Field b] [Field K] [Field L]
    [Algebra a b] [Algebra a K] [Algebra a L] [Algebra b L] [Algebra K L]
    [IsScalarTower a K L] [IsScalarTower a b L] [Algebra.IsIntegral a b]
    [FiniteDimensional K L] (hgen : IntermediateField.adjoin b (Set.range (algebraMap K L)) = ⊤)
    (m : FunctionField.RayClass.Modulus a K) : pullbackDivisor L m = reindexAlongPlaces L m := by
  have : Algebra.IsSeparable a b := Algebra.IsAlgebraic.isSeparable_of_perfectField
  apply pullbackDivisor_eq_reindexAlongPlaces_of_unramified
  intro z
  have h := forgetConstants_ramificationIndex_eq_one (a := a) hgen (z.extendConstants b)
  have hz : (z.extendConstants b).forgetConstants (K := a) = z := Place.ext rfl
  rw [hz] at h
  exact h

/-- On Frobenius classes, the ray norm is determined by its original
absolute restriction and the change of boundary modulus. -/
private theorem rayNorm_arithmeticFrobenius_of_modulus_eq
    {a b K L : Type*} [Field a] [Finite a] [Field b] [Finite b] [Field K] [Field L]
    [Algebra a b] [Algebra a K] [Algebra a L] [Algebra b L] [Algebra K L]
    [IsScalarTower a K L] [IsScalarTower a b L] [Algebra.IsIntegral a b]
    [Algebra (RatFunc a) K] [IsScalarTower a (RatFunc a) K] [FunctionField a K]
    [Algebra (RatFunc a) L] [IsScalarTower a (RatFunc a) L] [FunctionField a L]
    [Algebra (RatFunc b) L] [IsScalarTower b (RatFunc b) L] [FunctionField b L]
    [HasPrincipalDivisors a K] [HasPrincipalDivisors a L] [HasPrincipalDivisors b L]
    [FiniteDimensional K L]
    (m : FunctionField.RayClass.Modulus a K) (n : FunctionField.RayClass.Modulus b L)
    (hn : ∀ w, n w ≤ 1)
    (hm : pullbackDivisor L m = modulusForgetConstants a b L n)
    (T : (localAbsoluteAbelianProfinite L ⧸ artinRaySubgroup n) →
      (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m))
    (hT : ∀ z, T (QuotientGroup.mk' (artinRaySubgroup n) z) =
      QuotientGroup.mk' (artinRaySubgroup m) (nativeAbsoluteAbelianMap (algebraMap K L) z))
    (w : Place b L) (hw : n w = 0) (hv : m ((w.forgetConstants (K := a)).restrict K) = 0) :
    T (arithmeticRayFrobenius n w hw) =
      arithmeticRayFrobenius m ((w.forgetConstants (K := a)).restrict K) hv ^
        (w.forgetConstants (K := a)).inertiaDeg K := by
  let v := w.forgetConstants (K := a)
  have hq : artinRaySubgroup (pullbackDivisor L m) = artinRaySubgroup n :=
    (congrArg artinRaySubgroup hm).trans (artinRaySubgroup_modulusForgetConstants a b L n hn)
  have hnorm (z : localAbsoluteAbelianProfinite L ⧸ artinRaySubgroup (pullbackDivisor L m)) :
      T (QuotientGroup.quotientMulEquivOfEq hq z) = nativeRayNorm m z := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (artinRaySubgroup (pullbackDivisor L m)) z
    exact (congrArg T (quotientMulEquivOfEq_apply_mk' hq y)).trans
      ((hT y).trans (nativeRayNorm_mk m y).symm)
  have hz : pullbackDivisor L m v = 0 := by
    rw [pullbackDivisor_apply, hv, mul_zero]
  have hf := forgetConstants_arithmeticRayFrobenius n hn w hw (pullbackDivisor L m) hm hq hz
  exact (congrArg T hf.symm).trans ((hnorm _).trans (nativeRayNorm_arithmeticFrobenius m v hv))

end RationalPlaceTransfer

section NativeConstantSourceRay

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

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

local notation "KE" =>
  Scheme.functionField (constantBaseChangeCompactification k E (j ≫ c))

local notation "KF" =>
  Scheme.functionField (constantBaseChangeCompactification k F (j ≫ c))

local notation "cE" => constantBaseChangeCompactificationStructure k E c

local notation "cF" => constantBaseChangeCompactificationStructure k F c

local notation "jE" => constantBaseChangeOpen k E c j

local notation "jF" => constantBaseChangeOpen k F c j

local notation "r" => constantIntermediatePullbackMap k κ E F hEF (j ≫ c)

local notation "rC" => constantIntermediatePullbackMap k κ E F hEF c

section NativeRayArtinTransfer

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension

open LocalClassFieldTheory FunctionField.RayClass

open AnabelianGeometry.ArithmeticIsomorphisms

variable [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  [IsAlgClosure E κ] [IsSepClosure E κ] [IsAlgClosure F κ] [IsSepClosure F κ]
  [IsLocallyNoetherian X] [QuasiSeparatedSpace X]
  (Ω : Type u) [Field Ω] [Algebra X.functionField Ω]
  [IsSepClosure X.functionField Ω] [IsSepClosed Ω]

local instance constantCoverArtinTransfer_connected :
    CategoryTheory.PreGaloisCategory.IsConnected (FiniteEtale.mk r) := by
  let W := FiniteEtale.mk r
  let : ConnectedSpace W.left := nestedConstantCover_connected k κ (j ≫ c) F
  exact isConnected_of_connectedSpace_left W

local notation "mE" => Inertia.openSourceBoundaryModulus cE jE

local notation "mF" => Inertia.openSourceBoundaryModulus cF jF

omit [IsAlgClosure E κ] [IsSepClosure E κ] [IsAlgClosure F κ] [IsSepClosure F κ]
  [QuasiSeparatedSpace X] in
/-- The original native covering transfer is the original CFT transfer,
after the proved equality of the actual boundary subgroups. All coefficient
and function-field comparisons come from this same native constant cover. -/
theorem constantCoverRayTransfer_artin :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF]
      [FunctionField F KF] [HasPrincipalDivisors F KF],
    let _ : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    let _ : Algebra KE KF := finiteEtaleFunctionFieldAlgebra (FiniteEtale.mk r)
    let _ : Algebra E KF := ((algebraMap F KF).comp (algebraMap E F)).toAlgebra
    have _ : IsScalarTower E F KF := IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsScalarTower E KE KF :=
      constantCoverSource_coefficientTower k κ E F hEF c j
    have _ : Algebra.IsIntegral E F := by
      have : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
      have : FiniteDimensional E F := FiniteDimensional.right k E F
      exact Algebra.IsIntegral.of_finite E F
    have _ : FiniteDimensional KE KF :=
      finiteDimensional_functionField_of_finiteEtale_isConnected (FiniteEtale.mk r)
    have _ : _root_.IsGalois KE KF :=
      isGalois_functionField_of_isGalois_finiteEtale (FiniteEtale.mk r)
        (constantIntermediatePullback_isGalois k κ E (j ≫ c)
          (X.genericExtensionMorphism Ω) F hEF)
    let presentation := ClassFieldTheory.FunctionField.finiteExtensionRatFuncAlgebra E KE KF
    let _ : Algebra (RatFunc E) KF := presentation.val
    have _ : IsScalarTower E (RatFunc E) KF := presentation.property.1
    have _ : FunctionField E KF := presentation.property.2
    have _ : HasPrincipalDivisors E KF :=
      FunctionField.hasPrincipalDivisors_of_extendedConstants E F KF
    let _ : Algebra KE Ω := (constantCoverSourceEmbedding k κ E c j Ω).toAlgebra
    let _ : Algebra KF Ω := (constantCoverSourceEmbedding k κ F c j Ω).toAlgebra
    have _ : IsScalarTower KE KF Ω := constantCoverSource_scalarTower k κ E c j Ω F hEF
    have _ : IsSepClosure KE Ω := constantCoverSource_isSepClosure k κ E c j Ω
    let eE := IsSepClosure.equiv KE (SeparableClosure KE) Ω
    let i := coverSourceNativeEmbedding KE KF Ω eE
    let modulusE : FunctionField.RayClass.Modulus E KE := mE
    let modulusF : FunctionField.RayClass.Modulus F KF := mF
    have hmod : modulusForgetConstants E F KF modulusF = reindexAlongPlaces KF modulusE :=
      constantCoverSource_boundaryModulus k κ E F hEF c j
    have hquot : artinRaySubgroup (reindexAlongPlaces KF modulusE) = artinRaySubgroup modulusF :=
      (congrArg artinRaySubgroup hmod.symm).trans
        (artinRaySubgroup_modulusForgetConstants E F KF modulusF
          (Inertia.openSourceBoundaryModulus_le_one cF jF))
    ∀ a : localAbsoluteAbelianProfinite KE ⧸ artinRaySubgroup modulusE,
    constantCoverRayTransfer k κ E c j Ω F hEF a =
      QuotientGroup.quotientMulEquivOfEq hquot
        (nativeRayTransferOfEmbedding KE KF i E modulusE
          (Inertia.openSourceBoundaryModulus_le_one cE jE) a) := by
  intro finiteE finiteF coefficientE coefficientF rationalE towerE functionFieldE principalE
    rationalF towerF functionFieldF principalF constantAlgebra fieldAlgebra groundAlgebra
    coefficientTower fieldTower constantIntegral finiteField galoisField presentation
    rationalEF towerEF functionFieldEF principalEF closureE closureF ambientTower
    sepClosureE eE i modulusE modulusF hmod hquot a
  let hE := Inertia.openSourceBoundaryModulus_le_one cE jE
  exact quotientTransfer_of_mk (artinRaySubgroup modulusE) hquot
    (nativeAbsoluteTransferOfEmbedding KE KF i)
    (constantCoverRayTransfer k κ E c j Ω F hEF)
    (nativeRayTransferOfEmbedding KE KF i E modulusE hE)
    (fun z => constantCoverRayTransfer_mk k κ E c j Ω F hEF z)
    (nativeRayTransferOfEmbedding_mk KE KF i E modulusE hE) a

omit [IsAlgClosure E κ] [IsSepClosure E κ] [IsAlgClosure F κ] [IsSepClosure F κ]
  [QuasiSeparatedSpace X] in
/-- At a rational place the actual native constant-cover transfer preserves
the original arithmetic Frobenius. Rationality gives the unique unramified
extension; the boundary identity is supplied by the actual open-pair square. -/
theorem constantCoverRayTransfer_arithmeticFrobenius :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF]
      [FunctionField F KF] [HasPrincipalDivisors F KF],
    let _ : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    let _ : Algebra KE KF := finiteEtaleFunctionFieldAlgebra (FiniteEtale.mk r)
    let _ : Algebra E KF := ((algebraMap F KF).comp (algebraMap E F)).toAlgebra
    have _ : IsScalarTower E F KF := IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsScalarTower E KE KF :=
      constantCoverSource_coefficientTower k κ E F hEF c j
    have _ : Algebra.IsIntegral E F := by
      have : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
      have : FiniteDimensional E F := FiniteDimensional.right k E F
      exact Algebra.IsIntegral.of_finite E F
    have _ : FiniteDimensional KE KF :=
      finiteDimensional_functionField_of_finiteEtale_isConnected (FiniteEtale.mk r)
    let modulusE : FunctionField.RayClass.Modulus E KE := mE
    let modulusF : FunctionField.RayClass.Modulus F KF := mF
    have hmod : modulusForgetConstants E F KF modulusF = reindexAlongPlaces KF modulusE :=
      constantCoverSource_boundaryModulus k κ E F hEF c j
    ∀ (w : Place F KF) (hw : modulusF w = 0)
      (_hrat : ((w.forgetConstants (K := E)).restrict KE).IsRational),
    have hv : modulusE ((w.forgetConstants (K := E)).restrict KE) = 0 :=
      (congrArg (fun m : FunctionField.RayClass.Modulus E KF =>
        m (w.forgetConstants (K := E))) hmod).symm.trans
          ((modulusForgetConstants_forgetConstants E F KF modulusF w).trans hw)
    let T := constantCoverRayTransfer k κ E c j Ω F hEF
    T (arithmeticRayFrobenius modulusE ((w.forgetConstants (K := E)).restrict KE) hv) =
      arithmeticRayFrobenius modulusF w hw := by
  intro finiteE finiteF coefficientE coefficientF rationalE towerE functionFieldE principalE
    rationalF towerF functionFieldF principalF constantAlgebra fieldAlgebra groundAlgebra
    coefficientTower fieldTower constantIntegral finiteField modulusE modulusF hmod w hw hrat hv T
  let : IsScalarTower E KE KF := fieldTower
  let : Algebra.IsIntegral KE KF := Algebra.IsIntegral.of_finite KE KF
  have galoisField : _root_.IsGalois KE KF :=
    isGalois_functionField_of_isGalois_finiteEtale (FiniteEtale.mk r)
      (constantIntermediatePullback_isGalois k κ E (j ≫ c)
        (X.genericExtensionMorphism Ω) F hEF)
  let presentation := ClassFieldTheory.FunctionField.finiteExtensionRatFuncAlgebra E KE KF
  let rationalEF : Algebra (RatFunc E) KF := presentation.val
  have towerEF : IsScalarTower E (RatFunc E) KF := presentation.property.1
  have functionFieldEF : FunctionField E KF := presentation.property.2
  have principalEF : HasPrincipalDivisors E KF :=
    FunctionField.hasPrincipalDivisors_of_extendedConstants E F KF
  let : Algebra KE Ω := (constantCoverSourceEmbedding k κ E c j Ω).toAlgebra
  let : Algebra KF Ω := (constantCoverSourceEmbedding k κ F c j Ω).toAlgebra
  have : IsScalarTower KE KF Ω := constantCoverSource_scalarTower k κ E c j Ω F hEF
  have : IsSepClosure KE Ω := constantCoverSource_isSepClosure k κ E c j Ω
  let eE := IsSepClosure.equiv KE (SeparableClosure KE) Ω
  let i := coverSourceNativeEmbedding KE KF Ω eE
  have hgen := constantCoverSource_adjoin_constants k κ E F hEF c j
  have hT (z : localAbsoluteAbelianProfinite KE) :
      T (QuotientGroup.mk' (artinRaySubgroup modulusE) z) =
        QuotientGroup.mk' (artinRaySubgroup modulusF)
          (nativeAbsoluteTransferOfEmbedding KE KF i z) :=
    constantCoverRayTransfer_mk k κ E c j Ω F hEF z
  exact @rayTransfer_arithmeticFrobenius_of_rational E F KE KF _ finiteE _ finiteF _ _
    constantAlgebra coefficientE groundAlgebra coefficientF fieldAlgebra
    fieldTower coefficientTower constantIntegral
    rationalE towerE functionFieldE rationalEF towerEF functionFieldEF
    rationalF towerF functionFieldF principalE principalEF principalF finiteField galoisField
    i modulusE modulusF T hT (Inertia.openSourceBoundaryModulus_le_one cE jE)
    (Inertia.openSourceBoundaryModulus_le_one cF jF) hmod hgen w hw hv hrat

omit [IsAlgClosure E κ] [IsSepClosure E κ] [IsAlgClosure F κ] [IsSepClosure F κ]
  [QuasiSeparatedSpace X] in
/-- At every rational native place, the same original covering transfer
sends a function's local principal symbol to the symbol of its literal field
inclusion. Uniqueness of the place above it and finite-coefficient local
reciprocity supply the square; no local-decomposition premise is used. -/
theorem constantCoverRayTransfer_principalLocal :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF]
      [FunctionField F KF] [HasPrincipalDivisors F KF],
    let _ : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    let _ : Algebra KE KF := finiteEtaleFunctionFieldAlgebra (FiniteEtale.mk r)
    let _ : Algebra E KF := ((algebraMap F KF).comp (algebraMap E F)).toAlgebra
    have _ : IsScalarTower E F KF := IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsScalarTower E KE KF :=
      constantCoverSource_coefficientTower k κ E F hEF c j
    have _ : Algebra.IsIntegral E F := by
      have : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
      have : FiniteDimensional E F := FiniteDimensional.right k E F
      exact Algebra.IsIntegral.of_finite E F
    have _ : FiniteDimensional KE KF :=
      finiteDimensional_functionField_of_finiteEtale_isConnected (FiniteEtale.mk r)
    let modulusE : FunctionField.RayClass.Modulus E KE := mE
    let modulusF : FunctionField.RayClass.Modulus F KF := mF
    ∀ (w : Place F KF)
      (_hrat : ((w.forgetConstants (K := E)).restrict KE).IsRational) (a : KEˣ),
    let v := (w.forgetConstants (K := E)).restrict KE
    let aF : KFˣ := Units.map (algebraMap KE KF).toMonoidHom a
    let T := (constantCoverRayTransfer k κ E c j Ω F hEF).toMonoidHom
    T (localRayAbsoluteArtin modulusE v (principalToRayRestrictedProduct modulusE a v)) =
      localRayAbsoluteArtin modulusF w (principalToRayRestrictedProduct modulusF aF w) := by
  intro finiteE finiteF coefficientE coefficientF rationalE towerE functionFieldE principalE
    rationalF towerF functionFieldF principalF constantAlgebra fieldAlgebra groundAlgebra
    coefficientTower fieldTower constantIntegral finiteField modulusE modulusF w hrat a v aF T
  let : IsScalarTower E KE KF := fieldTower
  let : Algebra.IsIntegral KE KF := Algebra.IsIntegral.of_finite KE KF
  have galoisField : _root_.IsGalois KE KF :=
    isGalois_functionField_of_isGalois_finiteEtale (FiniteEtale.mk r)
      (constantIntermediatePullback_isGalois k κ E (j ≫ c)
        (X.genericExtensionMorphism Ω) F hEF)
  let presentation := ClassFieldTheory.FunctionField.finiteExtensionRatFuncAlgebra E KE KF
  let rationalEF : Algebra (RatFunc E) KF := presentation.val
  have towerEF : IsScalarTower E (RatFunc E) KF := presentation.property.1
  have functionFieldEF : FunctionField E KF := presentation.property.2
  have principalEF : HasPrincipalDivisors E KF :=
    FunctionField.hasPrincipalDivisors_of_extendedConstants E F KF
  let : Algebra KE Ω := (constantCoverSourceEmbedding k κ E c j Ω).toAlgebra
  let : Algebra KF Ω := (constantCoverSourceEmbedding k κ F c j Ω).toAlgebra
  have : IsScalarTower KE KF Ω := constantCoverSource_scalarTower k κ E c j Ω F hEF
  have : IsSepClosure KE Ω := constantCoverSource_isSepClosure k κ E c j Ω
  let eE := IsSepClosure.equiv KE (SeparableClosure KE) Ω
  let i := coverSourceNativeEmbedding KE KF Ω eE
  let wE := w.forgetConstants (K := E)
  have hgen := constantCoverSource_adjoin_constants k κ E F hEF c j
  have hunique := @forgetConstants_unique_place_of_rational E F KE KF
    inferInstance inferInstance inferInstance inferInstance
    constantAlgebra coefficientE coefficientF groundAlgebra fieldAlgebra
    coefficientTower fieldTower constantIntegral finiteField hgen w hrat
  have hT (z : localAbsoluteAbelianProfinite KE) :
      T (QuotientGroup.mk' (artinRaySubgroup modulusE) z) =
        QuotientGroup.mk' (artinRaySubgroup modulusF)
          (nativeAbsoluteTransferOfEmbedding KE KF i z) :=
    constantCoverRayTransfer_mk k κ E c j Ω F hEF z
  have hv := @rayTransfer_principalLocal_of_unique E F KE KF _ finiteE _ finiteF _ _
    constantAlgebra coefficientE groundAlgebra coefficientF fieldAlgebra
    fieldTower coefficientTower constantIntegral
    rationalE towerE functionFieldE rationalEF towerEF functionFieldEF
    rationalF towerF functionFieldF principalE principalEF principalF finiteField galoisField
    i modulusE modulusF T hT w hunique a
  exact hv

omit [IsAlgClosure E κ] [IsSepClosure E κ] [IsAlgClosure F κ] [IsSepClosure F κ]
  [QuasiSeparatedSpace X] in
/-- The actual native constant-cover norm sends every upstairs interior
Frobenius to the exact residue-degree power downstairs. The covering
inclusion, native norm reciprocity and constant-field reindexing are the
original maps throughout. -/
theorem constantCoverRayNorm_arithmeticFrobenius :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF]
      [FunctionField F KF] [HasPrincipalDivisors F KF],
    let _ : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    let _ : Algebra KE KF := finiteEtaleFunctionFieldAlgebra (FiniteEtale.mk r)
    let _ : Algebra E KF := ((algebraMap F KF).comp (algebraMap E F)).toAlgebra
    have _ : IsScalarTower E F KF := IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsScalarTower E KE KF :=
      constantCoverSource_coefficientTower k κ E F hEF c j
    have _ : Algebra.IsIntegral E F := by
      have : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
      have : FiniteDimensional E F := FiniteDimensional.right k E F
      exact Algebra.IsIntegral.of_finite E F
    have _ : FiniteDimensional KE KF :=
      finiteDimensional_functionField_of_finiteEtale_isConnected (FiniteEtale.mk r)
    let modulusE : FunctionField.RayClass.Modulus E KE := mE
    let modulusF : FunctionField.RayClass.Modulus F KF := mF
    have hmod : modulusForgetConstants E F KF modulusF = reindexAlongPlaces KF modulusE :=
      constantCoverSource_boundaryModulus k κ E F hEF c j
    ∀ (w : Place F KF) (hw : modulusF w = 0),
    have hv : modulusE ((w.forgetConstants (K := E)).restrict KE) = 0 :=
      (congrArg (fun m : FunctionField.RayClass.Modulus E KF =>
        m (w.forgetConstants (K := E))) hmod).symm.trans
          ((modulusForgetConstants_forgetConstants E F KF modulusF w).trans hw)
    let T := constantCoverRayNorm k κ E c j Ω F hEF
    T (arithmeticRayFrobenius modulusF w hw) =
      arithmeticRayFrobenius modulusE ((w.forgetConstants (K := E)).restrict KE) hv ^
        (w.forgetConstants (K := E)).inertiaDeg KE := by
  intro finiteE finiteF coefficientE coefficientF rationalE towerE functionFieldE principalE
    rationalF towerF functionFieldF principalF constantAlgebra fieldAlgebra groundAlgebra
    coefficientTower fieldTower constantIntegral finiteField modulusE modulusF hmod w hw hv T
  let : IsScalarTower E KE KF := fieldTower
  let : Algebra.IsIntegral KE KF := Algebra.IsIntegral.of_finite KE KF
  let presentation := ClassFieldTheory.FunctionField.finiteExtensionRatFuncAlgebra E KE KF
  let rationalEF : Algebra (RatFunc E) KF := presentation.val
  have towerEF : IsScalarTower E (RatFunc E) KF := presentation.property.1
  have functionFieldEF : FunctionField E KF := presentation.property.2
  have principalEF : HasPrincipalDivisors E KF :=
    FunctionField.hasPrincipalDivisors_of_extendedConstants E F KF
  have hgen := constantCoverSource_adjoin_constants k κ E F hEF c j
  have hr := @pullbackDivisor_eq_reindexAlongPlaces_of_constantExtension E F KE KF
    _ finiteE _ _ _ constantAlgebra coefficientE groundAlgebra coefficientF fieldAlgebra
    fieldTower coefficientTower constantIntegral finiteField hgen modulusE
  exact @rayNorm_arithmeticFrobenius_of_modulus_eq E F KE KF _ finiteE _ finiteF _ _
    constantAlgebra coefficientE groundAlgebra coefficientF fieldAlgebra
    fieldTower coefficientTower constantIntegral
    rationalE towerE functionFieldE rationalEF towerEF functionFieldEF
    rationalF towerF functionFieldF principalE principalEF principalF finiteField
    modulusE modulusF (Inertia.openSourceBoundaryModulus_le_one cF jF) (hr.trans hmod.symm) T
    (fun z => constantCoverRayNorm_mk k κ E c j Ω F hEF z) w hw hv

omit [IsAlgClosure E κ] [IsSepClosure E κ] [IsAlgClosure F κ] [IsSepClosure F κ]
  [QuasiSeparatedSpace X] in
/-- An extension by exactly the original closed-point degree gives an
actual rational lift and sends its Frobenius to the original Frobenius,
with no residue-degree power to cancel. This statement precedes any
reconstructed field map and applies to the original native norm. -/
theorem constantCoverRayNorm_arithmeticFrobenius_of_degree_eq :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF]
      [FunctionField F KF] [HasPrincipalDivisors F KF],
    let _ : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    let _ : Algebra KE KF := finiteEtaleFunctionFieldAlgebra (FiniteEtale.mk r)
    let _ : Algebra E KF := ((algebraMap F KF).comp (algebraMap E F)).toAlgebra
    have _ : IsScalarTower E F KF := IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsScalarTower E KE KF :=
      constantCoverSource_coefficientTower k κ E F hEF c j
    have _ : Algebra.IsIntegral E F := by
      have : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
      have : FiniteDimensional E F := FiniteDimensional.right k E F
      exact Algebra.IsIntegral.of_finite E F
    have _ : FiniteDimensional KE KF :=
      finiteDimensional_functionField_of_finiteEtale_isConnected (FiniteEtale.mk r)
    have hmod : modulusForgetConstants E F KF mF = reindexAlongPlaces KF mE :=
      constantCoverSource_boundaryModulus k κ E F hEF c j
    ∀ (w : Place F KF) (hw : mF w = 0)
      (_hdegree : Module.finrank E F = ((w.forgetConstants (K := E)).restrict KE).deg),
    have hv : mE ((w.forgetConstants (K := E)).restrict KE) = 0 :=
      (congrArg (fun m : FunctionField.RayClass.Modulus E KF =>
        m (w.forgetConstants (K := E))) hmod).symm.trans
          ((modulusForgetConstants_forgetConstants E F KF mF w).trans hw)
    w.IsRational ∧
      constantCoverRayNorm k κ E c j Ω F hEF (arithmeticRayFrobenius mF w hw) =
        arithmeticRayFrobenius mE ((w.forgetConstants (K := E)).restrict KE) hv := by
  intro finiteE finiteF coefficientE coefficientF rationalE towerE functionFieldE principalE
    rationalF towerF functionFieldF principalF constantAlgebra fieldAlgebra groundAlgebra
    coefficientTower fieldTower constantIntegral finiteField hmod w hw hdegree hv
  let : IsScalarTower E KE KF := fieldTower
  let : Algebra.IsIntegral KE KF := Algebra.IsIntegral.of_finite KE KF
  have : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  have : FiniteDimensional E F := FiniteDimensional.right k E F
  have : Algebra.IsSeparable KE KF :=
    isSeparable_functionField_of_finiteEtale_isConnected (FiniteEtale.mk r)
  have : IsCurveOver E KE := FunctionField.isCurveOver E KE
  have hstage := constantCoverSource_adjoin_constants k κ E F hEF c j
  have hgen : Algebra.adjoin KE (Set.range (algebraMap F KF)) = ⊤ :=
    (@Algebra.isIntegral_and_adjoin_of_adjoin_original_eq_top E F KE KF
      inferInstance inferInstance inferInstance inferInstance
      constantAlgebra inferInstance coefficientE groundAlgebra coefficientF fieldAlgebra
      coefficientTower fieldTower hstage).2
  have hf := Place.inertiaDeg_eq_one_of_constantExtension_degree_eq hgen w hdegree
  refine ⟨Place.isRational_of_constantExtension_degree_dvd hgen w (dvd_of_eq hdegree.symm), ?_⟩
  simpa only [hf, pow_one] using
    constantCoverRayNorm_arithmeticFrobenius k κ E F hEF c j Ω w hw

end NativeRayArtinTransfer

end NativeConstantSourceRay

end EtaleFundamentalGroups.Tame
