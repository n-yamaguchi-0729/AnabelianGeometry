module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GaloisCovers.FiberQuotient
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenSquareFunctionField
public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteDivisorialFiniteQuotientNaturality
public import Nyll.EtaleFundamentalGroups.Inertia.GenericPlaceInertiaImage
public import Nyll.EtaleFundamentalGroups.Inertia.BoundaryPlaceStabilizers
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertiaPrimaryImages
public import Nyll.AnabelianGeometry.FiniteField.BoundaryDeckTrace
public import Nyll.ProCGroups.ProC.MaximalQuotients.CofinalCyclicStabilizers

/-! # The original cover boundary as a place chart -/

@[expose] public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups

attribute [local instance] CurveModel.isIntegral

/-- The compactified boundary of the original open cover consists exactly
of the places above the original boundary. This uses the same function-field
extension as the original finite cover, with the original map on functions. -/
def compactifiedOpenCoverBoundaryEquiv
    {K : Type} [Field K] [IsAlgClosed K]
    {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    [Algebra K X.functionField] [Algebra K Y.functionField]
    [Algebra X.functionField Y.functionField] [IsScalarTower K X.functionField Y.functionField]
    [FiniteDimensional X.functionField Y.functionField]
    [_root_.IsGalois X.functionField Y.functionField]
    (M : CurveModel K X.functionField) (N : CurveModel K Y.functionField)
    (d : N.C ⟶ M.C) (hd : d ≫ M.toBase = N.toBase)
    [IsFinite d] (hsurj : Function.Surjective d)
    (j : X ⟶ M.C) (k : Y ⟶ N.C) (f : Y ⟶ X)
    (hj : DenseRange j) (hk : DenseRange k) (hf : DenseRange f)
    (hsquare : k ≫ d = f ≫ j)
    (hbase : algebraMap X.functionField X.functionField =
      (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    (hcover : algebraMap Y.functionField Y.functionField =
      (k.functionFieldMap hk).comp N.ffEquiv.toRingHom)
    (hfield : algebraMap X.functionField Y.functionField = f.functionFieldMap hf)
    (hboundary : ∀ y : N.C, y ∉ Set.range k ↔ d y ∉ Set.range j) :
    N.openBoundaryPlaces k ≃
      Place.galoisPlacePreimage (L := Y.functionField) (M.openBoundaryPlaces j) := by
  let φ := M.finiteCurveFieldMap N d hd hsurj
  let hφ := M.finiteCurveFieldMap_integral N d hd hsurj
  have hmap : φ.toRingHom = algebraMap X.functionField Y.functionField :=
    (finiteCurveFieldMap_eq_of_literal_open_square M N d hd hsurj
      j k f hj hk hf hsquare hbase hcover).trans hfield.symm
  have hrestrict (w : Place K Y.functionField) :
      w.restrictAlong φ hφ = w.restrict X.functionField := by
    apply Place.ext
    ext a
    change φ.toRingHom a ∈ w.toValuationSubring ↔
      algebraMap X.functionField Y.functionField a ∈ w.toValuationSubring
    rw [hmap]
  have hset : N.openBoundaryPlaces k =
      {w : Place K Y.functionField | w.restrict X.functionField ∈ M.openBoundaryPlaces j} := by
    rw [M.openBoundaryPlaces_eq_restrict_preimage N d hd hsurj j k hboundary]
    ext w
    change w.restrictAlong φ hφ ∈ M.openBoundaryPlaces j ↔
      w.restrict X.functionField ∈ M.openBoundaryPlaces j
    rw [hrestrict]
  exact Set.equivOfEq hset

universe u

/-- Any quotient with the kernel of the actual pointed Galois cover has
its literal function-field Galois group as deck group. The representative
formula specifies which deck automorphism the equivalence uses. -/
theorem exists_finiteEtaleGaloisCoverFunctionFieldDeckEquiv
    {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (W : FiniteEtale X) (hW : IsGalois W) (w : (fiber xi).obj W)
    {D : Type*} [Group D] (q : π₁ᵉᵗ(xi) →* D) (hq : Function.Surjective q) :
    let : IsGalois W := hW
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let : Algebra X.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    let d := finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom xi W hW w
    q.ker = d.ker →
      ∃ e : D ≃* Gal(W.left.functionField/X.functionField), ∀ g, e (q g) = d g := by
  intro galois integral algebra d hk
  have hd : Function.Surjective d :=
    finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom_surjective xi W hW w
  let eq := QuotientGroup.quotientKerEquivOfSurjective q hq
  let ed := QuotientGroup.quotientKerEquivOfSurjective d hd
  let e := (eq.symm.trans (QuotientGroup.quotientMulEquivOfEq hk)).trans ed
  refine ⟨e, ?_⟩
  intro g
  change ed (QuotientGroup.quotientMulEquivOfEq hk (eq.symm (q g))) = d g
  have hqmk : q g = eq (QuotientGroup.mk' q.ker g) := rfl
  rw [hqmk, eq.symm_apply_apply]
  rfl

end EtaleFundamentalGroups

namespace EtaleFundamentalGroups.Inertia

open AnabelianGeometry.WeightFiltration

universe u

private theorem genericPoint_comp_genericExtension
    (U : Scheme.{u}) [IsIntegral U] (Ω : Type u) [Field Ω] [Algebra U.functionField Ω] :
    ξ U.functionField Ω ≫ U.genericExtensionMorphism U.functionField =
      U.genericExtensionMorphism Ω := by
  simp only [Scheme.genericExtensionMorphism]
  rw [← Spec.map_comp_assoc]
  congr 1

/-- In the actual pointed finite abelian cover, the original geometric
boundary inertia images are exactly the stabilizers of the extending
places. The same pointed quotient supplies the deck automorphisms. -/
theorem range_pointedCoverBoundaryInertia_eq_stabilizers
    {U : Scheme} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
    [ConnectedSpace U]
    (Ω : Type) [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    {k : Type} [Field k] [IsAlgClosed k] [Algebra k U.functionField]
    [IsCurveOver k U.functionField] (S : Set (Place k U.functionField))
    [∀ v : S, Algebra v.val.toValuationSubring Ω]
    [∀ v : S, IsScalarTower v.val.toValuationSubring U.functionField Ω]
    (Q : ∀ v : S, Ideal (integralClosure v.val.toValuationSubring Ω))
    [∀ v : S, (Q v).IsMaximal]
    (W : FiniteEtale U) (hW : IsGalois W)
    (w : (fiber (U.genericExtensionMorphism Ω)).obj W) :
    let : IsGalois W := hW
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let K := U.functionField
    let L := W.left.functionField
    let : Algebra K L := finiteEtaleFunctionFieldAlgebra W
    let : FiniteDimensional K L := finiteDimensional_functionField_of_finiteEtale_isConnected W
    let : _root_.IsGalois K L := isGalois_functionField_of_isGalois_finiteEtale W hW
    let : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq' rfl
    let d := finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom
      (U.genericExtensionMorphism Ω) W hW w
    IsMulCommutative (Gal(L/K)) →
      Set.range (fun v : S => (genericPlaceInertia U v.val (Q v)).map d) =
        Set.range (MulAction.stabilizer Gal(L/K) :
          Place.galoisPlacePreimage (L := L) S → Subgroup Gal(L/K)) := by
  intro galois integral K L alg dim fieldGalois kalg ktower d hAb
  let : IsMulCommutative (Gal(L/K)) := hAb
  let h := genericPoint_comp_genericExtension U Ω
  let x := (absoluteGenericFiberIso U Ω).inv.app W w
  let g := genericPointLiftRebase h W
    (fiberObjEquivHom (ξ K Ω ≫ U.genericExtensionMorphism K) W x)
  let j := finiteEtaleGenericHomFunctionFieldAlgHom W g
  let : Algebra L Ω := j.toRingHom.toAlgebra
  let : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq fun z => (j.commutes z).symm
  let : ∀ v : S, IsScalarTower v.val.toValuationSubring L Ω := fun v => by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change algebraMap v.val.toValuationSubring Ω a =
      j (algebraMap v.val.toValuationSubring L a)
    rw [IsScalarTower.algebraMap_apply v.val.toValuationSubring K Ω,
      IsScalarTower.algebraMap_apply v.val.toValuationSubring K L]
    exact (j.commutes (algebraMap v.val.toValuationSubring K a)).symm
  let r := AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L
  have hd : d.comp (absoluteGenericGaloisToFundamentalGroup U Ω) = r := by
    apply MonoidHom.ext
    intro σ
    exact (finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom_apply
      (U.genericExtensionMorphism Ω) W hW w
      (absoluteGenericGaloisToFundamentalGroup U Ω σ)).trans
        (restrictNormalHom_eq_finiteEtaleAutFunctionFieldAlgEquiv_absoluteGenericGalois_rebased
          Ω W hW w σ).symm
  let (v : S) : MulSemiringAction Gal(Ω/K) (integralClosure v.val.toValuationSubring Ω) :=
    IsIntegralClosure.MulSemiringAction v.val.toValuationSubring K Ω _
  have hI (v : S) : (genericPlaceInertia U v.val (Q v)).map d =
      ((Q v).inertia Gal(Ω/K)).map r := by
    calc
      _ = (((Q v).inertia Gal(Ω/K)).map (absoluteGenericGaloisToFundamentalGroup U Ω)).map d :=
        congrArg (fun H => H.map d) (genericPlaceInertia_eq_absoluteInertiaImage U v.val (Q v))
      _ = _ := by rw [Subgroup.map_map, hd]
  exact (congrArg Set.range (funext hI)).trans
    (range_boundaryPlace_stabilizer_eq_absoluteInertia_image (L := L) S Q)

end EtaleFundamentalGroups.Inertia
