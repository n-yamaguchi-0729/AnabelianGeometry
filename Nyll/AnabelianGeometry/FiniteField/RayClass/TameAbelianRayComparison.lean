/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverHyperbolicity
public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryPlaceCardinality
public import Nyll.EtaleFundamentalGroups.Inertia.GeometricBoundaryDegree
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ConstantBaseChangeCompactification
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoefficientBaseChangePlaces
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoefficientBaseChangePoints
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConstantFieldDeckAction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldPointSemilinearNaturality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.NativeSourceAbelianComparison
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointPlaceTransport
public import Nyll.EtaleFundamentalGroups.Tame.ArtinFrobeniusDetection
public import Nyll.EtaleFundamentalGroups.Tame.RationalPointFrobenius
public import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral

/-! # The tame abelian quotient and its ray class coordinates -/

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

local notation "WC" => CategoryTheory.Functor.obj
  (C := FiniteEtale (Spec (CommRingCat.of k))) (D := FiniteEtale U) (pullback fC)
  (originalConstantFieldCover k E)

local notation "cE" => constantBaseChangeCompactificationStructure k E c

local notation "jE" => constantBaseChangeOpen k E c j

local notation "xC" => U.genericExtensionMorphism Ω

local notation "xE" => arithmeticConstantFieldLift k E κ fC xC

local notation "iE" => pointedFundamentalGroupHom
  (CategoryTheory.Comma.hom (MorphismProperty.Comma.toComma WC)) xE xC
  (arithmeticConstantFieldLift_comp k E κ fC xC)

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
  Inertia.smoothOpenCurve

local instance nativeRayCoefficientPullback_isIntegral :
    IsIntegral (Limits.pullback (Spec.algebraMap k E) fC) := by
  exact (inferInstance : IsIntegral (WC).left)

local instance nativeRayArithmeticPreimage_normal : (HC).toSubgroup.Normal := by
  have : Finite E := Module.finite_of_finite k
  have : _root_.IsGalois k E := inferInstance
  exact (inferInstance : E.fixingSubgroup.Normal).comap (πtC).toMonoidHom

open LocalClassFieldTheory ProCGroups.Abelian AnabelianGeometry.FiniteField

local notation "KE" => AlgebraicGeometry.Scheme.functionField
  (CategoryTheory.Comma.left (CategoryTheory.MorphismProperty.Comma.toComma WC))

local notation "pE" => AlgebraicGeometry.Scheme.fromSpecStalk
  (constantBaseChangeCompactification k E fC)
  (genericPoint (constantBaseChangeCompactification k E fC))

local notation "mE" => Inertia.openSourceBoundaryModulus cE jE

local notation "RE" =>
  localAbsoluteAbelianProfinite KE ⧸ FunctionField.RayClass.artinRaySubgroup mE

/-- The actual native closure comparison ends at the original arithmetic
fiber point of this same constant cover. -/
noncomputable def constantCoverSourceFiberIso :
    fiber ((WC).left.genericExtensionMorphism (SeparableClosure KE)) ≅ fiber xE := by
  let : Algebra KE Ω := (constantCoverSourceEmbedding k κ E c j Ω).toAlgebra
  have : IsSepClosure KE Ω := constantCoverSource_isSepClosure k κ E c j Ω
  let e := IsSepClosure.equiv KE (SeparableClosure KE) Ω
  exact fieldSourceClosureFiberIso pE e ≪≫
    eqToIso (congrArg fiber (constantCoverSourceEmbedding_spec k κ E c j Ω))

/-- The original ray quotient of the native constant-cover field is compared
with the tame group at the SAME original arithmetic fiber point. -/
noncomputable def constantCoverRayTameAbelianEquiv :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE],
    RE ≃ₜ* TopologicalAbelianization TC := by
  intro finiteConstants coefficientAlgebra rationalAlgebra rationalTower
    functionField principalDivisors
  exact (rayClassTameAbelianEquiv cE jE).trans
    (TopologicalAbelianization.congr
      (tameBasepointChange cE jE (constantCoverSourceFiberIso k κ E c j Ω)))

omit [IsAlgClosure k κ] [IsSepClosure k κ] [IsAlgClosure E κ] [IsSepClosure E κ] in
/-- The native ray comparison retains the actual absolute source map at the
original arithmetic point, with its proved literal source-point equality. -/
theorem constantCoverRayTameAbelianEquiv_absolute :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE],
    let _ : Algebra KE Ω := (constantCoverSourceEmbedding k κ E c j Ω).toAlgebra
    have _ : IsSepClosure KE Ω := constantCoverSource_isSepClosure k κ E c j Ω
    let e := IsSepClosure.equiv KE (SeparableClosure KE) Ω
    have h : ξ KE Ω ≫ pE = xE := constantCoverSourceEmbedding_spec k κ E c j Ω
    ∀ a : localAbsoluteAbelianProfinite KE,
    constantCoverRayTameAbelianEquiv k κ E c j Ω
        (QuotientGroup.mk' (FunctionField.RayClass.artinRaySubgroup mE) a) =
      TopologicalAbelianization.map (tameProjection cE jE xE)
        (h ▸ nativeSourceAbelianHomOfClosure pE e a) := by
  intro finiteConstants coefficientAlgebra rationalAlgebra rationalTower
    functionField principalDivisors closureAlgebra sepClosure e h a
  change TopologicalAbelianization.congr
    (tameBasepointChange cE jE (constantCoverSourceFiberIso k κ E c j Ω))
      (rayClassTameAbelianEquiv cE jE
        (QuotientGroup.mk' (FunctionField.RayClass.artinRaySubgroup mE) a)) = _
  exact rayClassTameAbelianEquiv_absolute_point_transport cE jE Ω e xE h a

/-- The literal coefficient action on rational points of the native constant
cover, using the original compactification's structural map. -/
noncomputable def constantCoverCoefficientRationalPoint (τ : Gal(E/k))
    (P : {P : Spec (.of E) ⟶ (WC).left // P ≫ (jE ≫ cE) = 𝟙 _}) :
    {P : Spec (.of E) ⟶ (WC).left // P ≫ (jE ≫ cE) = 𝟙 _} := by
  have hP : P.val ≫ Limits.pullback.fst (Spec.algebraMap k E) (j ≫ c) = 𝟙 _ := by
    change P.val ≫ Limits.pullback.fst (originalConstantFieldCover k E).hom fC = _
    rw [← constantBaseChangeOpen_structure k E c j]
    exact P.property
  let Q := coefficientBaseChangeRationalPoint k E (j ≫ c) τ ⟨P.val, hP⟩
  refine ⟨Q.val, ?_⟩
  rw [constantBaseChangeOpen_structure k E c j]
  exact Q.property

omit [IsSepClosed κ] [IsLocallyNoetherian U] [Finite k] [IsAlgClosure k κ]
  [IsSepClosure k κ] [FiniteDimensional k E] [IsAlgClosure E κ] [IsSepClosure E κ] in
/-- The native coefficient action on an actual rational point induces
the forward coefficient action on that same point's valuation ring. -/
theorem constantCoverCoefficientRationalPoint_place (τ : Gal(E/k)) :
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ P : {P : Spec (.of E) ⟶ (WC).left // P ≫ (jE ≫ cE) = 𝟙 _},
      (Inertia.rationalPointEquivDegreeOneInteriorPlace cE jE
          (constantCoverCoefficientRationalPoint k κ E c j τ P)).val =
        coefficientBaseChangePlaceEquiv k E (j ≫ c) τ (jE ≫ cE)
          (constantBaseChangeOpen_structure k E c j)
          (Inertia.rationalPointEquivDegreeOneInteriorPlace cE jE P).val := by
  intro coefficient P
  let θ := coefficientBaseChangeIso k E (j ≫ c) τ
  let Q := constantCoverCoefficientRationalPoint k κ E c j τ P
  let x := (Inertia.rationalPointEquivDegreeOneClosedPoint (jE ≫ cE) P).val
  let y : closedPoints (WC).left := ⟨θ.hom x.val, by
    let f : (WC).left ≃ₜ (WC).left := θ.hom.homeomorph
    have himage : IsClosed (f '' ({x.val} : Set (WC).left)) :=
      f.isClosedMap _ x.property
    have hsingleton : f '' ({x.val} : Set (WC).left) = {θ.hom x.val} :=
      Set.image_singleton (f := f) (a := x.val)
    exact (congrArg (fun S : Set (WC).left => IsClosed S) hsingleton).mp himage⟩
  have hcenter : (Inertia.rationalPointEquivDegreeOneClosedPoint (jE ≫ cE) Q).val =
      y := by
    apply Subtype.ext
    change θ.hom (P.val (Spec.map (CommRingCat.ofHom τ.symm.toRingHom)
      (IsLocalRing.closedPoint E))) = θ.hom (P.val (IsLocalRing.closedPoint E))
    exact congrArg (fun z => θ.hom (P.val z)) (Subsingleton.elim _ _)
  apply Place.ext
  rw [Inertia.rationalPointEquivDegreeOneInteriorPlace_apply_val,
    Inertia.rationalPointEquivDegreeOneInteriorPlace_apply_val]
  have hplace := coefficientBaseChangePlaceEquiv_toValuationSubring k E fC τ
    (jE ≫ cE) (constantBaseChangeOpen_structure k E c j)
    (Inertia.closedPointPlace (jE ≫ cE) x)
  rw [hcenter]
  exact (Inertia.closedPointPlace_iso_toValuationSubring (jE ≫ cE) (jE ≫ cE) θ x).trans
    hplace.symm

omit [IsSepClosure k κ] [IsAlgClosure E κ] in
/-- The native ray value is the original point section evaluated at the
same finite-field Frobenius, at any specified original fiber comparison. -/
theorem constantCoverRayTameAbelianEquiv_rationalPoint :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE],
    let _ : Fintype E := Fintype.ofFinite E
    ∀ (P : {P : Spec (.of E) ⟶ (WC).left // P ≫ (jE ≫ cE) = 𝟙 _})
      (tP : fiber (ξ E κ ≫ P.val) ≅ fiber xE),
      constantCoverRayTameAbelianEquiv k κ E c j Ω
          (rationalPointRayFrobenius cE jE P) =
        TopologicalAbelianization.mk TC (tameProjection cE jE xE
          (repointedFieldPointGaloisHom E κ P.val xE tP
            (FiniteField.frobeniusAlgEquivOfAlgebraic E κ))) := by
  intro finiteE coefficient rational tower functionField principal finitePoints P tP
  let s := constantCoverSourceFiberIso k κ E c j Ω
  let η := (WC).left.genericExtensionMorphism (SeparableClosure KE)
  have hRay : rayClassTameAbelianEquiv cE jE (rationalPointRayFrobenius cE jE P) =
      TopologicalAbelianization.mk (π₁ᵗ(cE, jE, η)) (tameProjection cE jE η
        (repointedFieldPointGaloisHom E κ P.val η (tP ≪≫ s.symm)
          (FiniteField.frobeniusAlgEquivOfAlgebraic E κ))) := by
    rw [rayClassTameAbelianEquiv_apply]
    exact (tameRationalPointGaloisFrobenius_eq_artin cE jE P κ (tP ≪≫ s.symm)).symm
  change TopologicalAbelianization.congr (tameBasepointChange cE jE s)
    (rayClassTameAbelianEquiv cE jE (rationalPointRayFrobenius cE jE P)) = _
  rw [hRay, TopologicalAbelianization.congr_apply_mk, tameBasepointChange_projection]
  apply congrArg (TopologicalAbelianization.mk TC)
  apply congrArg (tameProjection cE jE xE)
  change s.conjAut ((tP ≪≫ s.symm).conjAut
    (fieldSourceAbsoluteGaloisHom E κ P.val
      (FiniteField.frobeniusAlgEquivOfAlgebraic E κ))) = _
  rw [← Iso.trans_conjAut, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  rfl

omit [IsAlgClosure E κ] in
/-- Moving a rational point by the actual finite coefficient deck map
conjugates its native Frobenius through the original pointed inclusion.
The coefficient action and the deck comparison are constructed from the
same original arithmetic element. -/
theorem constantCoverRayRationalPointFrobenius_conjugation :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE]
      (g : π₁ᵉᵗ(xC))
      (P : {P : Spec (.of E) ⟶ (WC).left // P ≫ (jE ≫ cE) = 𝟙 _}),
      TopologicalAbelianization.congr (constantCoverTameEquivArithmeticPreimage k κ E c j Ω)
        (constantCoverRayTameAbelianEquiv k κ E c j Ω
          (rationalPointRayFrobenius cE jE
            (constantCoverCoefficientRationalPoint k κ E c j
              ((πC g).restrictNormal E) P))) =
        TopologicalAbelianization.congr
          (Subgroup.conjNormalContinuousMulEquiv (HC).toSubgroup
            ((tameProjection c j xC g)⁻¹))
          (TopologicalAbelianization.congr
            (constantCoverTameEquivArithmeticPreimage k κ E c j Ω)
            (constantCoverRayTameAbelianEquiv k κ E c j Ω
              (rationalPointRayFrobenius cE jE P))) := by
  intro finiteE coefficient rational tower functionField principal g P
  let : Fintype E := Fintype.ofFinite E
  let γ := πC g
  let τ := γ.restrictNormal E
  let θ := (coefficientBaseChangeIso k E (j ≫ c) τ).hom
  let Q := constantCoverCoefficientRationalPoint k κ E c j τ P
  have hdeck : ∃ t : pullback θ ⋙ fiber xE ≅ fiber xE,
      ∀ a : π₁ᵉᵗ(xE),
        iE (autHomOfCompIso (pullback θ) t a) = g⁻¹ * iE a * g := by
    dsimp only [θ]
    rw [← constantFieldDeck_hom_eq_coefficientBaseChangeIso k E fC τ]
    exact exists_arithmeticConstantFieldDeckFiberIso k E κ fC xC g
  obtain ⟨t, ht⟩ := hdeck
  have hP : P.val ≫ Limits.pullback.fst (Spec.algebraMap k E) (j ≫ c) = 𝟙 _ := by
    change P.val ≫ Limits.pullback.fst (originalConstantFieldCover k E).hom fC = _
    rw [← constantBaseChangeOpen_structure k E c j]
    exact P.property
  have hpoint : Spec.map (CommRingCat.ofHom γ.toRingHom) ≫ (ξ E κ ≫ Q.val) =
      (ξ E κ ≫ P.val) ≫ θ :=
    coefficientBaseChangeRationalPoint_source k E (j ≫ c) τ κ γ
      (fun a => (AlgEquiv.restrictNormal_commutes γ E a).symm) ⟨P.val, hP⟩
  obtain ⟨sP⟩ := nonempty_fiber_iso (ξ E κ ≫ P.val) xE
  obtain ⟨sQ, hsQ⟩ := exists_repointedFieldPointGaloisHom_semilinear_pushforward
    k E κ Ω θ P.val Q.val xE γ hpoint sP t
  change TopologicalAbelianization.congr
    (constantCoverTameEquivArithmeticPreimage k κ E c j Ω)
      (constantCoverRayTameAbelianEquiv k κ E c j Ω
        (rationalPointRayFrobenius cE jE Q)) = _
  rw [constantCoverRayTameAbelianEquiv_rationalPoint k κ E c j Ω Q sQ,
    constantCoverRayTameAbelianEquiv_rationalPoint k κ E c j Ω P sP]
  simp only [TopologicalAbelianization.congr_apply_mk]
  apply congrArg (TopologicalAbelianization.mk HC)
  apply Subtype.ext
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic E κ
  let a : π₁ᵉᵗ(xE) := repointedFieldPointGaloisHom E κ P.val xE sP σ
  let b : π₁ᵉᵗ(xE) := repointedFieldPointGaloisHom E κ Q.val xE sQ σ
  have hb : b = autHomOfCompIso (pullback θ) t a := hsQ σ
  change (constantCoverTameEquivArithmeticPreimage k κ E c j Ω
      (tameProjection cE jE xE b)).val =
    (tameProjection c j xC g)⁻¹ *
      (constantCoverTameEquivArithmeticPreimage k κ E c j Ω
        (tameProjection cE jE xE a)).val *
      ((tameProjection c j xC g)⁻¹)⁻¹
  rw [hb]
  calc
    _ = tameProjection c j xC (iE (autHomOfCompIso (pullback θ) t a)) :=
      constantCoverTameEquivArithmeticPreimage_coe k κ E c j Ω _
    _ = tameProjection c j xC (g⁻¹ * iE a * g) :=
      congrArg (tameProjection c j xC) (ht a)
    _ = _ := by
      rw [map_mul, map_mul, map_inv, inv_inv,
        constantCoverTameEquivArithmeticPreimage_coe k κ E c j Ω a]

open scoped BigOperators in
omit [IsSepClosed κ] [IsLocallyNoetherian U] [IsAlgClosure k κ]
  [IsSepClosure k κ] [IsAlgClosure E κ] in
/-- The original geometric boundary bound supplies the actual reduced boundary
degree at every finite constant stage, including the original stage.
No rationality or splitting of the boundary is needed. -/
theorem constantCoverSource_boundaryDegree_gt_one
    (hr : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c j)) :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE],
      (1 : ℤ) < ∑ v ∈ (mE).support, (v.deg : ℤ) := by
  intro finiteE coefficient rational tower functionField
  have : GeometricallyConnected cE :=
    inferInstanceAs (GeometricallyConnected
      (Limits.pullback.fst (originalConstantFieldCover k E).hom c))
  have : GeometricallyIntegral cE :=
    Smooth.geometricallyIntegral_of_geometricallyConnected cE
  let B := GeometricBoundaryPoint E κ cE jE
  have hcard : 3 ≤ Nat.card B :=
    (geometricBoundaryPoint_card_constantCover k E κ c j).symm ▸ hr
  have : Finite B := Nat.finite_of_card_ne_zero
    (lt_of_lt_of_le (by decide : 0 < 3) hcard).ne'
  let : Fintype B := Fintype.ofFinite B
  have hfin : 3 ≤ Fintype.card B := by
    rw [← Nat.card_eq_fintype_card]
    exact hcard
  let points : Fin 3 ↪ B := (Fin.castLEEmb hfin).trans (Fintype.equivFin B).symm.toEmbedding
  let L := SeparableClosure KE
  let : Algebra E L := Algebra.compHom L (algebraMap E KE)
  have : IsScalarTower E KE L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsSepClosed L := IsSepClosure.sep_closed KE
  obtain ⟨places⟩ := nonempty_geometricBoundaryPoint_embedding_places E κ cE jE L
  let W := points.trans places
  exact Inertia.one_lt_sum_openSourceBoundary_degrees_of_three_geometric_places cE jE L
    (fun a => (W a).val) (Subtype.val_injective.comp W.injective) (fun a => (W a).property)

end NativeRayComparison

end NativeTameConstantCover

end EtaleFundamentalGroups.Tame
