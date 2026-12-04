module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.AlignedMetabelianBasePoint
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.AlignedFiniteModelPoints
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.FiniteModelGeometricBoundaryChart
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.PointedRationalModelPreimage
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.GenusZeroFiniteModels
public import Nyll.GaloisCohomology.FieldTheory.FinitelyGeneratedExtensions
public import Nyll.SchemeTheory.FunctionFields.GeometricIntegrality
public import Nyll.SchemeTheory.Morphisms.GeometricallyIrreducibleConnected

/-!
# The finite rational model inputs of the original genus-zero opens

The compactifications and their original boundary sizes supply a common
finite Galois field and actual rational models. Each original arithmetic point
is compared with the aligned generic point of the same original open. The
geometric charts and retained preimage comparisons use those same points.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve
open ProCGroups ProCGroups.ProC
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

local instance compactOriginalModelProjectionKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

/-- The original proper and open models over the same finite field, retaining
both coefficient squares and the original open inclusion. -/
structure GenusZeroFiniteRationalModel
    (k E : Type) [Field k] [Field E] [Algebra k E]
    {C : Scheme} (c : C ⟶ Spec (.of k)) (U : C.Opens) where
  /-- The literal split projective boundary labels. -/
  labels : Finset (Projectivization E (E × E))
  /-- The open remains hyperbolic. -/
  card_ge_three : 3 ≤ labels.card
  /-- The actual finite base change of the proper curve. -/
  properIso : Limits.pullback c (specMap k E) ≅ (projectiveLineRatFuncModel E).C
  /-- The proper model preserves the finite coefficient projection. -/
  properBase : properIso.hom ≫ (projectiveLineRatFuncModel E).toBase =
    Limits.pullback.snd c (specMap k E)
  /-- The actual finite base change of the original open. -/
  openIso : Limits.pullback (specMap k E) (U.ι ≫ c) ≅ (rationalConfigurationOpen labels : Scheme)
  /-- The open model preserves the finite coefficient projection. -/
  openBase : openIso.hom ≫ ((rationalConfigurationOpen labels).ι ≫ π E 1) =
    Limits.pullback.fst (specMap k E) (U.ι ≫ c)
  /-- The model open inclusion is the original open inclusion after base change. -/
  openChart : openIso.hom ≫ (rationalConfigurationOpen labels).ι =
    (openBaseChangeIso c (specMap k E) U).hom ≫
      (Limits.pullback.fst c (specMap k E) ⁻¹ᵁ U).ι ≫ properIso.hom

private theorem openCurve_surjective
    {k : Type} [Field k] {C : Scheme} (c : C ⟶ Spec (.of k)) (U : C.Opens)
    [Nonempty (U : Scheme)] : Surjective (U.ι ≫ c) :=
  ⟨fun y => ⟨Nonempty.some inferInstance, Subsingleton.elim _ y⟩⟩

/-- A nonempty open of a geometrically integral scheme remains geometrically integral over
the base field. -/
theorem geometricallyIntegral_originalOpen
    {k : Type} [Field k] {C : Scheme} (c : C ⟶ Spec (.of k)) [GeometricallyIntegral c]
    (U : C.Opens) [Nonempty (U : Scheme)] : GeometricallyIntegral (U.ι ≫ c) := by
  have : Surjective (U.ι ≫ c) := openCurve_surjective c U
  exact GeometricallyIntegral.comp_of_isOpenImmersion U.ι c

/-- The scalar extension of a geometrically integral scheme to a field is integral. -/
theorem originalOpen_integralScalarChange
    (k E : Type) [Field k] [Field E] [Algebra k E]
    {X : Scheme} (f : X ⟶ Spec (.of k)) [GeometricallyIntegral f] :
    IsIntegral (Limits.pullback (specMap k E) f) :=
  IsIntegral.of_isIso (pullbackSymmetry f (specMap k E)).hom

/-- The exact per-curve input at fixed finite rational models. The algebraic
closure of the original function field supplies the same ambient field for
all three geometric points. -/
def alignedGenusZeroRationalModelInput
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ] [IsSepClosure k κ]
    (E : IntermediateField k κ) [FiniteDimensional k E] [Infinite E] [IsSepClosure E κ]
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    {C : Scheme} (c : C ⟶ Spec (.of k)) [GeometricallyIntegral c]
    (U : C.Opens) (hU : (U : Set C).Nonempty)
    (M : GenusZeroFiniteRationalModel k E c U)
    {Λ : Type} [Field Λ] [IsSepClosed Λ] (x : Spec (.of Λ) ⟶ (U : Scheme))
    (p : ℕ) [Fact p.Prime] : Prop :=
  let X := (U : Scheme)
  let f := U.ι ≫ c
  let _hC : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  let _hN : Nonempty X := ⟨⟨hU.choose, hU.choose_spec⟩⟩
  let _hI : IsIntegral X := isIntegral_of_isOpenImmersion U.ι
  let _hf : GeometricallyIntegral f := geometricallyIntegral_originalOpen c U
  let _hfconn : GeometricallyConnected f := GeometricallyIrreducible.geometricallyConnected f
  let Ω := AlgebraicClosure X.functionField
  let xi := X.genericExtensionMorphism Ω
  let q := arithmeticFundamentalGroupHom k κ f x
  let q' := arithmeticFundamentalGroupHom k κ f xi
  ∃ t : fiber x ≅ fiber xi,
    ∃ ht : ∀ z, q' (continuousConjAut t z) = q z,
    let e := arithmeticProPMetabelianCongr p q q' (continuousConjAut t) ht
    (∀ z, arithmeticProPMetabelianProjection p q' (e z) =
      arithmeticProPMetabelianProjection p q z) ∧
    let _AkΩ : Algebra k Ω := (Spec.preimage (xi ≫ f)).hom.toAlgebra
    ∃ b : κ →ₐ[k] Ω,
      let _AκΩ : Algebra κ Ω := b.toRingHom.toAlgebra
      let _hkκΩ : IsScalarTower k κ Ω :=
        IsScalarTower.of_algebraMap_eq fun a => (b.commutes a).symm
      let hbase : xi ≫ f = ξ k Ω := (Spec.map_preimage (xi ≫ f)).symm
      ∃ _halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hbase)).symm =
          ((nonempty_fiber_iso (xi ≫ f) (ξ k κ)).some).symm,
        let cE := Limits.pullback.fst (specMap k E) f
        let Y := Limits.pullback (specMap E κ) cE
        let Cκ := Limits.pullback (specMap k κ) f
        let V := originalFieldGeometricScheme E κ M.labels
        let T := geometricConstantCoverIso k E κ f
        let Jκ := rationalModelGeometricIso k E κ f M.labels M.openIso M.openBase
        let B := T.symm ≪≫ Jκ
        let _hE : IsIntegral (Limits.pullback (specMap k E) f) :=
          originalOpen_integralScalarChange k E f
        let _hCκ : IsIntegral Cκ := originalOpen_integralScalarChange k κ f
        let _hY : IsIntegral Y := IsIntegral.of_isIso T.inv
        ∃ a : Y.functionField →+* Ω,
          let _AY : Algebra Y.functionField Ω := a.toAlgebra
          let _AV : Algebra V.functionField Ω := namedBaseTransportAmbientAlgebra Jκ Ω
          let _ACκ : Algebra Cκ.functionField Ω := namedBaseTransportAmbientAlgebra B.symm Ω
          let y := Y.genericExtensionMorphism Ω
          let u := Cκ.genericExtensionMorphism Ω
          let v := V.genericExtensionMorphism Ω
          @IsAlgClosure Y.functionField Ω _ _ _ DivisionSemiring.to_moduleIsTorsionFree ∧
          @IsAlgClosure Cκ.functionField Ω _ _ _ DivisionSemiring.to_moduleIsTorsionFree ∧
          @IsAlgClosure V.functionField Ω _ _ _ DivisionSemiring.to_moduleIsTorsionFree ∧
          y ≫ T.hom = u ∧ y ≫ Jκ.hom = v ∧ u ≫ B.hom = v ∧
          u ≫ Limits.pullback.fst (specMap k κ) f = ξ κ Ω ∧
          v ≫ Limits.pullback.fst (specMap E κ)
                ((rationalConfigurationOpen M.labels).ι ≫ π E 1) = ξ κ Ω ∧
          u ≫ Limits.pullback.snd (specMap k κ) f = xi ∧
          y ≫ Limits.pullback.snd (specMap E κ) cE = arithmeticConstantFieldLift k E κ f xi ∧
          ∃ hx : arithmeticConstantFieldLift k E κ f xi ≫ M.openIso.hom =
              rationalConfigurationArithmeticBasePoint E κ M.labels Ω,
            (type_of% (exists_nativePointedRationalModelPreimage k κ
              E p f xi M.labels M.openIso
                M.openBase hx)) ∧
            (type_of% (exists_finiteModel_geometric_boundary_chart k E κ c U M.properIso
              M.properBase M.labels M.openIso M.openBase M.openChart))

/-- Construct the actual per-curve geometric and arithmetic input from its
given finite rational model and any given original geometric point. -/
theorem exists_alignedGenusZeroRationalModelInput
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ] [IsSepClosure k κ]
    (E : IntermediateField k κ) [FiniteDimensional k E] [Infinite E]
    [hSepE : IsSepClosure E κ]
    [hFE : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    {C : Scheme} (c : C ⟶ Spec (.of k)) [GeometricallyIntegral c]
    (U : C.Opens) (hU : (U : Set C).Nonempty)
    (M : GenusZeroFiniteRationalModel k E c U)
    {Λ : Type} [Field Λ] [IsSepClosed Λ] (x : Spec (.of Λ) ⟶ (U : Scheme))
    (p : ℕ) [Fact p.Prime] : alignedGenusZeroRationalModelInput k κ E c U hU M x p := by
  unfold alignedGenusZeroRationalModelInput
  intro X f hC hN hI hf hfconn Ω xi q q'
  obtain ⟨t, ht, hm, hcoef⟩ := exists_aligned_arithmeticProPMetabelian_basepoint
    k κ Ω f x xi p
  refine ⟨t, ht, hm, ?_⟩
  intro AkΩ
  obtain ⟨b, hb⟩ := hcoef
  refine ⟨b, ?_⟩
  intro AκΩ hkκΩ hbase
  have halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hbase)).symm =
      ((nonempty_fiber_iso (xi ≫ f) (ξ k κ)).some).symm := hb
  refine ⟨halign, ?_⟩
  intro cE Y Cκ V T Jκ B hE hCκ hY
  obtain ⟨a, ha⟩ := exists_aligned_finiteModel_points k E κ Ω f hbase halign
    M.labels M.openIso M.openBase
  refine ⟨a, ?_⟩
  intro AY AV ACκ y u v
  obtain ⟨hYC, hUC, hVC, hyu, hyv, hUcoef, hVcoef, hUx, hyE, hM⟩ := ha
  have hTB : T.hom ≫ B.hom = Jκ.hom := by
    change T.hom ≫ T.inv ≫ Jκ.hom = Jκ.hom
    exact T.hom_inv_id_assoc _
  have huB : u ≫ B.hom = v :=
    (congrArg (· ≫ B.hom) hyu.symm).trans
      ((Category.assoc y T.hom B.hom).trans ((congrArg (y ≫ ·) hTB).trans hyv))
  refine ⟨hYC, hUC, hVC, hyu, hyv, huB, hUcoef, hVcoef, hUx, hyE, hM.symm, ?_⟩
  refine ⟨?_, exists_finiteModel_geometric_boundary_chart
    k E κ c U M.properIso M.properBase M.labels M.openIso M.openBase M.openChart⟩
  exact exists_nativePointedRationalModelPreimage k κ E p f xi M.labels M.openIso
    M.openBase (hSepE := hSepE) (hFE := hFE) (hGeom := hfconn) hM.symm

/-- The original genus-zero opens supply one finite Galois field, actual
rational models with their original inclusions, and the aligned input for
each of the two specified original geometric points. -/
theorem exists_genusZeroFiniteRationalModelInputs
    (k : Type) [Field k] [CharZero k] [Field.FG k]
    {C₁ C₂ : Scheme} (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
    [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
    (U₁ : C₁.Opens) (U₂ : C₂.Opens)
    (hU₁ : (U₁ : Set C₁).Nonempty) (hU₂ : (U₂ : Set C₂).Nonempty)
    (hg₁ : geometricGenus k c₁ = 0) (hg₂ : geometricGenus k c₂ = 0)
    (hr₁ : 3 ≤ Nat.card
      {x : closedPoints (Limits.pullback c₁ (specMap k (AlgebraicClosure k)) : Scheme) //
        x.val ∉ Limits.pullback.fst c₁ (specMap k (AlgebraicClosure k)) ⁻¹ᵁ U₁})
    (hr₂ : 3 ≤ Nat.card
      {x : closedPoints (Limits.pullback c₂ (specMap k (AlgebraicClosure k)) : Scheme) //
        x.val ∉ Limits.pullback.fst c₂ (specMap k (AlgebraicClosure k)) ⁻¹ᵁ U₂})
    {Λ₁ Λ₂ : Type} [Field Λ₁] [Field Λ₂] [IsSepClosed Λ₁] [IsSepClosed Λ₂]
    (x₁ : Spec (.of Λ₁) ⟶ (U₁ : Scheme)) (x₂ : Spec (.of Λ₂) ⟶ (U₂ : Scheme))
    (p : ℕ) [Fact p.Prime] :
    let κ := AlgebraicClosure k
    ∃ E : FiniteGaloisIntermediateField k κ,
      let _hChar : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
      let _hFG : Field.FG E :=
        FieldTheory.fg_of_finiteDimensional k E (inferInstance : Field.FG k)
      let _hEκ : IsAlgClosure E κ :=
        ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) (L := E) (A := κ)⟩
      let _hSepE : IsSepClosure E κ := inferInstance
      let _hFE : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
        constantField_specMap_isFiniteEtale k E
      ∃ (M₁ : GenusZeroFiniteRationalModel k E c₁ U₁)
        (M₂ : GenusZeroFiniteRationalModel k E c₂ U₂),
        alignedGenusZeroRationalModelInput k κ E.toIntermediateField c₁ U₁ hU₁ M₁ x₁ p ∧
        alignedGenusZeroRationalModelInput k κ E.toIntermediateField c₂ U₂ hU₂ M₂ x₂ p := by
  intro κ
  obtain ⟨E, s, t, hs, ht, I₁, I₂, hI₁, hI₂, Js, Jt, hJs, hJt, hJsChart, hJtChart⟩ :=
    exists_common_rational_models_of_geometricGenus_zero
      k c₁ c₂ U₁ U₂ hU₁ hU₂ hg₁ hg₂ hr₁ hr₂
  refine ⟨E, ?_⟩
  intro hChar hFG hEκ hSepE hFE
  let M₁ : GenusZeroFiniteRationalModel k E c₁ U₁ :=
    ⟨s, hs, I₁, hI₁, Js, hJs, hJsChart⟩
  let M₂ : GenusZeroFiniteRationalModel k E c₂ U₂ :=
    ⟨t, ht, I₂, hI₂, Jt, hJt, hJtChart⟩
  exact ⟨M₁, M₂,
    exists_alignedGenusZeroRationalModelInput k κ E.toIntermediateField
      c₁ U₁ hU₁ M₁ x₁ p (hSepE := hSepE) (hFE := hFE),
    exists_alignedGenusZeroRationalModelInput k κ E.toIntermediateField
      c₂ U₂ hU₂ M₂ x₂ p (hSepE := hSepE) (hFE := hFE)⟩

end AnabelianGeometry.WeightFiltration
