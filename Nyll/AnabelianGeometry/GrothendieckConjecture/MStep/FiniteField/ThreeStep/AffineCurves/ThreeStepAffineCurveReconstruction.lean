/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenus
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Models.Construction.OfSmoothProperCurve
public import Nyll.AlgebraicCurves.Models.Ramification.OpenBoundary
public import Nyll.AnabelianGeometry.FiniteField.GenusZeroConstantModel
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.ModelOverlap
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Integral
public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberIso
public import Nyll.EtaleFundamentalGroups.GaloisCovers.CompactificationBoundary
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenSubgroupFundamentalGroup
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps
public import Nyll.EtaleFundamentalGroups.GeometricFiber.Functoriality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FundamentalGroup
public import Nyll.EtaleFundamentalGroups.Purity.PuncturedSpectrumConnectedRestriction
public import Nyll.ProCGroups.Abelian.ArithmeticFirstQuotient
public import Nyll.ProCGroups.Abelian.ArithmeticThreeStepCovers
public import Nyll.SchemeTheory.FunctionFields.GeometricIntegrality
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.ThreeStep.AffineCurves.ThreeStepNativeDeckSquare
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.SchemeIsomorphism
public import Nyll.AlgebraicCurves.Models.Construction.SmoothOpenCompactification
public import Nyll.AnabelianGeometry.FiniteField.Inertia.NormalCoverBoundary
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverHyperbolicity
public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryPlaceCardinality
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveH1Cardinality
public import Nyll.EtaleFundamentalGroups.GaloisCovers.PullbackComponent
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFieldExtensionConjugacy
public import Nyll.ProCGroups.Abelian.ArithmeticThreeStepCongr
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Commutators.DerivedSeriesAndQuotients
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ThreeStepCoverConstants
public import Nyll.EtaleFundamentalGroups.GaloisCovers.NativeThreeStepCoverRepointing
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
public import Nyll.SchemeTheory.Morphisms.GeometricallyIrreducibleConnected

/-!
# Scheme reconstruction from original geometric three-step quotients

A source normal cover with enough geometric boundary determines its target
cover from the original marked quotient. Their full constants are identified
inside the original closure, and native repointing retains the actual cover
inclusions. Weak mixed reconstruction and the proved deck squares then
produce an isomorphism of the original base schemes.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

attribute [local instance]
  threeStepKernelCompact
  threeStepOpenSubgroupTopologicalGroup
  threeStepOpenSubgroupCompact

/-- A source normal cover with three geometric boundary points suffices:
the target cover, its full constants, both native pointings, the marked
mixed isomorphism and all scheme deck squares are constructed internally.
The original three-step isomorphism need not lift to the full groups. -/
theorem exists_schemeIso_of_threeStep_and_source_cover
    (k E κ F : Type) [Field k] [Finite k] [Field E] [Finite E]
    [Field κ] [IsAlgClosed κ] [Algebra k κ] [IsSepClosure k κ]
    [Algebra k E] [Algebra E κ] [IsScalarTower k E κ] [IsSepClosure E κ]
    [Field F] [Algebra k F] (M : CurveModel k F)
    {S T C : Scheme} [IsIntegral S] [IsNormalIntegral S] [IsAffine S]
    [IsIntegral T] [IsNormalIntegral T] [IsAffine T] [IsLocallyNoetherian T]
    [IsIntegral C]
    (fS : S ⟶ Spec (.of k)) (jT : T ⟶ M.C)
    [IsOpenImmersion jT] [QuasiCompact jT] [QuasiSeparated jT]
    (A : FiniteEtale S) [CategoryTheory.PreGaloisCategory.IsGalois A]
    (cA : C ⟶ Spec (.of E)) [IsProper cA] [SmoothOfRelativeDimension 1 cA]
    [GeometricallyIntegral cA] (jA : A.left ⟶ C) [IsOpenImmersion jA]
    (hA : (jA ≫ cA) ≫ Spec.map (CommRingCat.ofHom (algebraMap k E)) = A.hom ≫ fS)
    {ΩS ΩT : Type} [Field ΩS] [Field ΩT] [IsSepClosed ΩS] [IsSepClosed ΩT]
    (xS : Spec (.of ΩS) ⟶ S) (xT : Spec (.of ΩT) ⟶ T) :
    let πS₀ := arithmeticFundamentalGroupHom k κ fS xS
    let πT₀ := arithmeticFundamentalGroupHom k κ (jT ≫ M.toBase) xT
    ∀ (e₀ : ArithmeticThreeStepQuotient πS₀.toMonoidHom.ker ≃ₜ*
        ArithmeticThreeStepQuotient πT₀.toMonoidHom.ker)
      (_ : ∀ z, arithmeticThreeStepProjection πT₀ (e₀ z) =
        arithmeticThreeStepProjection πS₀ z)
      (H : OpenSubgroup (ArithmeticThreeStepQuotient πS₀.toMonoidHom.ker))
      [H.toSubgroup.Normal]
      (_ : arithmeticFirstKernel (arithmeticThreeStepProjection πS₀).toMonoidHom.ker ≤
        H.toSubgroup) (yA : (fiber xS).obj A)
      (_ : MulAction.stabilizer π₁ᵉᵗ(xS) yA = (threeStepCoverPreimage πS₀ H).toSubgroup),
      3 ≤ Nat.card (GeometricBoundaryPoint E κ cA jA) → Nonempty (S ≅ T) := by
  intro πS₀ πT₀ e₀ he₀ H hNormal hfirst yA hyA hthree
  let : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  let : IsNormalIntegral M.C := Smooth.isNormalIntegral_of_isIntegral M.toBase
  let : IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  let HT := transportThreeStepCover πS₀ πT₀ e₀ H
  have hfirstT := transportThreeStepCover_first πS₀ πT₀ e₀ he₀ H hfirst
  obtain ⟨B, hGB, zB, hzB, eB₀, heB₀, hBdata⟩ :=
    exists_galoisCover_fullConstants_of_normalSubgroup k κ F M jT xT
      (threeStepCoverPreimage πT₀ HT)
  let : CategoryTheory.PreGaloisCategory.IsGalois B := hGB
  let : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
  let : IsIntegral B.left := isIntegral_left_of_isConnected_finiteEtale B
  let : IsNormalIntegral A.left := isNormalIntegral_left_of_isConnected_finiteEtale A
  let : IsNormalIntegral B.left := isNormalIntegral_left_of_isConnected_finiteEtale B
  let : IsFiniteEtale A.hom := A.prop
  let : IsFiniteEtale B.hom := B.prop
  let cB₀ : B.left ⟶ Spec (.of k) := (show B.left ⟶ T from B.hom) ≫ jT ≫ M.toBase
  let : Algebra k B.left.functionField := (baseToFunctionField cB₀).toAlgebra
  let E₂ := algebraicClosure k B.left.functionField
  let qB := connectedCoverGenericComposite B ≫ jT
  let jB := connectedCoverCompactificationInclusion jT B
  obtain ⟨hE₂, cB, σ, _hcB, hpB, hsB, hgB, _hosB, hogB, hobB, _hgenB⟩ := hBdata
  let : Finite E₂ := hE₂
  let : Algebra E₂ κ := σ.toRingHom.toAlgebra
  let : IsScalarTower k E₂ κ := IsScalarTower.of_algHom σ
  let : IsSepClosure E₂ κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E₂ κ⟩
  let : IsProper cB := hpB
  let : SmoothOfRelativeDimension 1 cB := hsB
  let : GeometricallyIntegral cB := hgB
  let : GeometricallyIntegral (jB ≫ cB) := hogB
  let : IsIntegral qB.normalization := GeometricallyIntegral.isIntegral_of_subsingleton cB
  let : Smooth cA := SmoothOfRelativeDimension.smooth 1 cA
  let : Smooth cB := SmoothOfRelativeDimension.smooth 1 cB
  let : IsNormalIntegral C := Smooth.isNormalIntegral_of_isIntegral cA
  let : IsNormalIntegral qB.normalization := Smooth.isNormalIntegral_of_isIntegral cB
  let : GeometricallyIntegral (jA ≫ cA) :=
    GeometricallyIntegral.comp_of_isOpenImmersion jA cA
  let : GeometricallyConnected (jA ≫ cA) :=
    GeometricallyIrreducible.geometricallyConnected (jA ≫ cA)
  let : GeometricallyConnected (jB ≫ cB) :=
    GeometricallyIrreducible.geometricallyConnected (jB ≫ cB)
  let yB := (fiberObjEquivHom xT B).symm (Over.homMk zB hzB)
  have hyB : MulAction.stabilizer π₁ᵉᵗ(xT) yB =
      (threeStepCoverPreimage πT₀ HT).toSubgroup :=
    liftedFiberPoint_stabilizer_eq_of_groupEquiv xT B zB hzB
      (threeStepCoverPreimage πT₀ HT).toSubgroup eB₀
      (fun g => (heB₀ g).trans (pointedFundamentalGroupHom_apply B.hom zB xT hzB g))
  obtain ⟨_sA, _hsA, βA, _hβAmk, hβA, hHAnormal, hHAfirst, eA, heA⟩ :=
    exists_native_threeStep_cover_repointing k κ fS xS A yA H hfirst hyA
  obtain ⟨_sB, _hsB, βB, _hβBmk, hβB, _hHBnormal, _hHBfirst, eB, heB⟩ :=
    exists_native_threeStep_cover_repointing k κ (jT ≫ M.toBase) xT B yB HT hfirstT hyB
  let xA := A.left.genericExtensionMorphism (SeparableClosure A.left.functionField)
  let xB := B.left.genericExtensionMorphism (SeparableClosure B.left.functionField)
  let πS := arithmeticFundamentalGroupHom k κ fS (xA ≫ A.hom)
  let πT := arithmeticFundamentalGroupHom k κ (jT ≫ M.toBase) (xB ≫ B.hom)
  let en := βA.trans (e₀.trans βB.symm)
  let Hn := ProCGroups.FiniteStepSolvableQuotients.preimageOpenSubgroup
    (ContinuousMonoidHom.toContinuousMonoidHom βA) H
  let : Hn.toSubgroup.Normal := hHAnormal
  obtain ⟨hen, _, htransport⟩ := paired_threeStep_repointing_cover_transport
    πS₀ πT₀ πS πT βA βB hβA hβB e₀ he₀ H
  obtain ⟨eBn, heBn⟩ := htransport (fundamentalGroupHom B.hom xB) eB heB
  obtain ⟨θ, _hθ, _⟩ := exists_unique_fullConstantAlgEquiv_of_threeStep_cover_inclusions
    k E E₂ κ fS (jT ≫ M.toBase) (jA ≫ cA) (jB ≫ cB) A.hom B.hom
    hA.symm hobB.symm xA xB en hen Hn eA eBn heA heBn
  let τ : Spec (.of E₂) ≅ Spec (.of E) := Scheme.Spec.mapIso θ.toRingEquiv.toCommRingCatIso.op
  let cBE : qB.normalization ⟶ Spec (.of E) := cB ≫ τ.hom
  have hτ : τ.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k E)) =
      Spec.map (CommRingCat.ofHom (algebraMap k E₂)) := by
    change Spec.map (CommRingCat.ofHom θ.toRingHom) ≫ _ = _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    exact θ.commutes z
  have hBE : (jB ≫ cBE) ≫ Spec.map (CommRingCat.ofHom (algebraMap k E)) = cB₀ := by
    change (jB ≫ cB ≫ τ.hom) ≫ _ = _
    rw [Category.assoc, Category.assoc, hτ]
    exact (Category.assoc _ _ _).symm.trans hobB
  let : IsProper cBE := inferInstance
  let : SmoothOfRelativeDimension 1 cBE := smoothOfRelativeDimension_comp 1 0 cB τ.hom
  have : MorphismProperty.RespectsIso (@GeometricallyIntegral : MorphismProperty Scheme) := by
    rw [GeometricallyIntegral.eq_geometrically, geometrically_eq_universally]
    exact MorphismProperty.universally_respectsIso _
  let : GeometricallyIntegral cBE :=
    (MorphismProperty.cancel_right_of_respectsIso @GeometricallyIntegral cB τ.hom).2 hgB
  let : GeometricallyIntegral (jB ≫ cBE) :=
    GeometricallyIntegral.comp_of_isOpenImmersion jB cBE
  let : GeometricallyConnected (jB ≫ cBE) :=
    GeometricallyIrreducible.geometricallyConnected (jB ≫ cBE)
  let r : Gal(κ/E) →* Gal(κ/k) := AlgEquiv.restrictScalarsHom k
  have hr : Function.Injective r := AlgEquiv.restrictScalars_injective k
  have hπA (z : π₁ᵉᵗ(xA)) : πS (fundamentalGroupHom A.hom xA z) =
      r (arithmeticFundamentalGroupHom E κ (jA ≫ cA) xA z) :=
    (arithmeticFundamentalGroupHom_fieldExtension_of_finite_base
      k E κ fS (jA ≫ cA) A.hom hA.symm xA z).symm
  have hπB (z : π₁ᵉᵗ(xB)) : πT (fundamentalGroupHom B.hom xB z) =
      r (arithmeticFundamentalGroupHom E κ (jB ≫ cBE) xB z) :=
    (arithmeticFundamentalGroupHom_fieldExtension_of_finite_base
      k E κ (jT ≫ M.toBase) (jB ≫ cBE) B.hom hBE.symm xB z).symm
  have : Surjective A.hom := IsFiniteEtale.surjective (show A.left ⟶ S from A.hom)
  have : Surjective B.hom := IsFiniteEtale.surjective (show B.left ⟶ T from B.hom)
  let sourceCoverIso : A ≅ FiniteEtale.mk (show A.left ⟶ S from A.hom) :=
    MorphismProperty.Over.isoMk (Iso.refl A.left) (Category.id_comp A.hom)
  let targetCoverIso : B ≅ FiniteEtale.mk (show B.left ⟶ T from B.hom) :=
    MorphismProperty.Over.isoMk (Iso.refl B.left) (Category.id_comp B.hom)
  have := isGalois_of_iso sourceCoverIso
  have := isGalois_of_iso targetCoverIso
  obtain ⟨I, _, _⟩ := exists_baseIso_of_original_threeStep_cover_inclusions (S := S) (T := T)
    E κ cA cBE jA jB (show A.left ⟶ S from A.hom) (show B.left ⟶ T from B.hom)
    πS πT r hr hπA hπB en hen Hn hHAfirst eA eBn heA heBn hthree
  exact ⟨I⟩

/-- The marked geometric three-step arithmetic quotient determines an
all-affine hyperbolic curve over a finite field up to scheme isomorphism.
For at least three geometric boundary points the identity cover suffices;
otherwise a prime-to-characteristic proper abelian growth cover is
constructed, descended and normally dominated. No cover, shared constants,
deck-equivariance or target hyperbolicity is assumed. The resulting scheme
isomorphism is not asserted to realize the entire given truncated group map. -/
theorem finiteField_threeStep_affine_scheme_isomorphism
    (k κ F : Type) [Field k] [Finite k] [Field κ] [IsAlgClosed κ]
    [Algebra k κ] [IsSepClosure k κ] [Field F] [Algebra k F]
    {C : Scheme} [IsIntegral C] (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (M : CurveModel k F) (U : C.Opens) (V : M.C.Opens)
    [IsAffine U] [IsAffine V]
    {ΩS ΩT : Type} [Field ΩS] [Field ΩT] [IsSepClosed ΩS] [IsSepClosed ΩT]
    (xS : Spec (.of ΩS) ⟶ U) (xT : Spec (.of ΩT) ⟶ V)
    (hhyper : 0 < 2 * (geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c U.ι) : ℤ)) :
    let πS := arithmeticFundamentalGroupHom k κ (U.ι ≫ c) xS
    let πT := arithmeticFundamentalGroupHom k κ (V.ι ≫ M.toBase) xT
    ∀ (e : ArithmeticThreeStepQuotient πS.toMonoidHom.ker ≃ₜ*
        ArithmeticThreeStepQuotient πT.toMonoidHom.ker),
      (∀ z, arithmeticThreeStepProjection πT (e z) =
        arithmeticThreeStepProjection πS z) → Nonempty ((U : Scheme) ≅ V) := by
  intro πS πT e he
  classical
  have : Nonempty U := ⟨xS (IsLocalRing.closedPoint ΩS)⟩
  have : Nonempty V := ⟨xT (IsLocalRing.closedPoint ΩT)⟩
  have : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
  have : IsIntegral V := isIntegral_of_isOpenImmersion V.ι
  have : SmoothOfRelativeDimension 1 (U.ι ≫ c) :=
    smoothOfRelativeDimension_comp 0 1 U.ι c
  have : SmoothOfRelativeDimension 1 (V.ι ≫ M.toBase) :=
    smoothOfRelativeDimension_comp 0 1 V.ι M.toBase
  have : Smooth (U.ι ≫ c) := SmoothOfRelativeDimension.smooth 1 (U.ι ≫ c)
  have : Smooth (V.ι ≫ M.toBase) :=
    SmoothOfRelativeDimension.smooth 1 (V.ι ≫ M.toBase)
  have : IsNormalIntegral U := Smooth.isNormalIntegral_of_isIntegral (U.ι ≫ c)
  have : IsNormalIntegral V := Smooth.isNormalIntegral_of_isIntegral (V.ι ≫ M.toBase)
  have : IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  by_cases hthree : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c U.ι)
  · have : IsFiniteEtale (𝟙 (U : Scheme)) := {}
    let A : FiniteEtale U := FiniteEtale.mk (𝟙 (U : Scheme))
    have : ConnectedSpace A.left := inferInstanceAs (ConnectedSpace U)
    have : IsConnected A := isConnected_of_connectedSpace_left A
    let y : (fiber xS).obj A :=
      (fiberObjEquivHom xS A).symm (Over.homMk xS (Category.comp_id xS))
    have hpoint (z : (fiber xS).obj A) : z = y := by
      apply (fiberObjEquivHom xS A).injective
      rw [Equiv.apply_symm_apply]
      apply Over.OverMorphism.ext
      change (fiberObjEquivHom xS A z).left = xS
      have hz := (fiberObjEquivHom xS A z).w
      change (fiberObjEquivHom xS A z).left ≫ 𝟙 (U : Scheme) = xS at hz
      exact (Category.comp_id _).symm.trans hz
    have hstab : MulAction.stabilizer π₁ᵉᵗ(xS) y = ⊤ := by
      apply (Subgroup.eq_top_iff' _).mpr
      intro g
      exact hpoint (g • y)
    have hnormal : (MulAction.stabilizer π₁ᵉᵗ(xS) y).Normal := by
      rw [hstab]
      infer_instance
    have : CategoryTheory.PreGaloisCategory.IsGalois A :=
      isGalois_of_stabilizer_normal (fiber xS) A y hnormal
    have : IsOpenImmersion (show A.left ⟶ C from U.ι) :=
      inferInstanceAs (IsOpenImmersion U.ι)
    have hA : (U.ι ≫ c) ≫ Spec.map (CommRingCat.ofHom (algebraMap k k)) =
        A.hom ≫ (U.ι ≫ c) := by
      change (U.ι ≫ c) ≫ Spec.map (CommRingCat.ofHom (algebraMap k k)) =
        (𝟙 (U : Scheme)) ≫ (U.ι ≫ c)
      simp only [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id,
        Category.comp_id, Category.id_comp]
    let H : OpenSubgroup (ArithmeticThreeStepQuotient πS.toMonoidHom.ker) := ⊤
    have : H.toSubgroup.Normal := by
      change (⊤ : Subgroup (ArithmeticThreeStepQuotient πS.toMonoidHom.ker)).Normal
      infer_instance
    have hfirst : arithmeticFirstKernel (arithmeticThreeStepProjection πS).toMonoidHom.ker ≤
        H.toSubgroup := le_top
    have hy : MulAction.stabilizer π₁ᵉᵗ(xS) y = (threeStepCoverPreimage πS H).toSubgroup := by
      apply Subgroup.ext
      intro g
      change g • y = y ↔ True
      exact ⟨fun _ => trivial, fun _ => hpoint (g • y)⟩
    exact exists_schemeIso_of_threeStep_and_source_cover k k κ F M
      (U.ι ≫ c) V.ι A c U.ι hA xS xT e he H hfirst y hy hthree
  · let b := Spec.algebraMap k κ
    let Cκ := Limits.pullback b c
    let cκ := Limits.pullback.fst b c
    let pr := Limits.pullback.snd b c
    have : IsIntegral Cκ :=
      GeometricallyIntegral.geometrically_isIntegral (f := c) b pr cκ
        (CategoryTheory.IsPullback.of_hasPullback b c).flip
    let : Algebra κ Cκ.functionField := (baseToFunctionField cκ).toAlgebra
    let Mκ := CurveModel.ofSmoothProperCurve cκ
    let W := pr ⁻¹ᵁ U
    have hU : (U : Set C).Nonempty := by
      obtain ⟨u⟩ := ‹Nonempty U›
      exact ⟨u.val, u.property⟩
    have hW : (W : Set Cκ).Nonempty := by
      obtain ⟨u, hu⟩ := hU
      obtain ⟨w, hw⟩ := pr.surjective u
      refine ⟨w, ?_⟩
      change pr w ∈ U
      rw [hw]
      exact hu
    have : Nonempty W := hW.to_subtype
    have : IsIntegral W := isIntegral_of_isOpenImmersion W.ι
    have : IsAffineHom b := by
      dsimp only [b]
      infer_instance
    have : IsAffineHom pr :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
        (self := isAffineHom_isStableUnderBaseChange)
        (IsPullback.of_hasPullback b c) (inferInstance : IsAffineHom b)
    have : IsAffine W :=
      (show IsAffineOpen U from (inferInstance : IsAffine (U : Scheme))).preimage pr
    have : IsOpenImmersion (show (W : Scheme) ⟶ Mκ.C from W.ι) :=
      inferInstanceAs (IsOpenImmersion W.ι)
    let jκ := coefficientModelMap b c U.ι
    have hrange : Set.range jκ = Set.range W.ι := by
      let sq := coefficientBaseChange_isPullback b c U.ι
      have hv : sq.isoPullback.hom ≫ Limits.pullback.fst pr U.ι = jκ :=
        sq.isoPullback_hom_fst
      rw [← hv]
      change Set.range ((Limits.pullback.fst pr U.ι) ∘ sq.isoPullback.hom) = _
      have hsurj : Function.Surjective sq.isoPullback.hom :=
        sq.isoPullback.hom.homeomorph.surjective
      rw [Set.range_comp, Set.range_eq_univ.mpr hsurj,
        Set.image_univ, Scheme.Pullback.range_fst, Scheme.Opens.range_ι,
        Scheme.Opens.range_ι]
      rfl
    have hplaces : Mκ.openBoundaryPlaces jκ = Mκ.openBoundaryPlaces W.ι := by
      ext w
      change (Mκ.placeEquiv.symm w).val ∉ Set.range jκ ↔
        (Mκ.placeEquiv.symm w).val ∉ Set.range W.ι
      rw [hrange]
    have hr : Nat.card (GeometricBoundaryPoint k κ c U.ι) =
        Nat.card (Mκ.openBoundaryPlaces W.ι) := by
      rw [← hplaces]
      exact Nat.card_congr (geometricBoundaryPointEquiv_baseChangeBoundaryPlaces k κ c U.ι)
    have hg : geometricGenus k c = genusFF κ Cκ.functionField :=
      geometricGenus_eq_genusFF_coefficientPullback k κ c
    have hsmall : Nat.card (Mκ.openBoundaryPlaces W.ι) ≤ 2 := by omega
    have hhyperκ : 0 < 2 * (genusFF κ Cκ.functionField : ℤ) - 2 +
        (Nat.card (Mκ.openBoundaryPlaces W.ι) : ℤ) := by
      simpa only [hg, hr] using hhyper
    have hbound : (Mκ.openBoundaryPlaces W.ι).Nonempty := by
      obtain ⟨w⟩ := (Nat.card_pos_iff.mp
        (GeometricFundamentalGroup.openBoundary_card_pos_of_isAffine Mκ W.ι)).1
      exact ⟨w.val, w.property⟩
    let Ω := SeparableClosure (W : Scheme).functionField
    let y := (W : Scheme).genericExtensionMorphism Ω
    let xi := y ≫ W.ι
    let z := y ≫ (pr ∣_ U)
    have hz : xi ≫ pr = z ≫ U.ι := by
      change (y ≫ W.ι) ≫ pr = (y ≫ (pr ∣_ U)) ≫ U.ι
      rw [Category.assoc, Category.assoc, morphismRestrict_ι]
    obtain ⟨s⟩ := nonempty_fiber_iso z xS
    let πz := arithmeticFundamentalGroupHom k κ (U.ι ≫ c) z
    have hs (g : π₁ᵉᵗ(z)) : πS (continuousConjAut s g) = πz g :=
      arithmeticFundamentalGroupHom_fiberIso_of_finite_base k κ (U.ι ≫ c) z xS s g
    let β := arithmeticThreeStepCongr πz πS (continuousConjAut s) hs
    let ez := β.trans e
    have hez (g : ArithmeticThreeStepQuotient πz.toMonoidHom.ker) :
        arithmeticThreeStepProjection πT (ez g) = arithmeticThreeStepProjection πz g :=
      (he (β g)).trans
        (arithmeticThreeStepCongr_over_base πz πS (continuousConjAut s) hs g)
    obtain ⟨B, hB, hBI, hP, yP, H, hH, hfirst, hE, cE, σ,
      hbase, hp, hsm, hgeom, _hgeneric, _hopenSmooth, _hopenGeom, hboundary⟩ :=
      exists_normal_open_cover_three_boundary_of_small_boundary
        k κ c U hU xi z hz hbound hsmall hhyperκ
    have : CategoryTheory.PreGaloisCategory.IsGalois B := hB
    have : IsIntegral B.left := hBI
    let P := (FiniteEtale.pullback U.ι).obj B
    have : CategoryTheory.PreGaloisCategory.IsGalois P := hP
    let cB : B.left ⟶ Spec (.of k) := B.hom ≫ c
    let : Algebra k B.left.functionField := (baseToFunctionField cB).toAlgebra
    let E := algebraicClosure k B.left.functionField
    have : Finite E := hE
    let : Algebra E κ := σ.toRingHom.toAlgebra
    have : IsScalarTower k E κ := IsScalarTower.of_algHom σ
    have : IsSepClosure E κ :=
      ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
    have : IsProper cE := hp
    have : SmoothOfRelativeDimension 1 cE := hsm
    have : GeometricallyIntegral cE := hgeom
    let jP : P.left ⟶ B.left := Limits.pullback.fst B.hom U.ι
    have : IsOpenImmersion jP :=
      inferInstanceAs (IsOpenImmersion (Limits.pullback.fst B.hom U.ι))
    have hPbase : (jP ≫ cE) ≫ Spec.map (CommRingCat.ofHom (algebraMap k E)) =
        P.hom ≫ (U.ι ≫ c) := by
      have hjP : jP ≫ B.hom = P.hom ≫ U.ι := Limits.pullback.condition
      rw [Category.assoc, hbase, ← Category.assoc, hjP, Category.assoc]
    exact exists_schemeIso_of_threeStep_and_source_cover k E κ F M
      (U.ι ≫ c) V.ι P cE jP hPbase z xT ez hez H.toOpenSubgroup
        hfirst yP hH.symm hboundary

/-- A model-free weak three-step reconstruction theorem for the actual
smooth geometrically integral affine schemes over a finite field.
Both proper models and their open immersions are constructed from the
original function fields. Hyperbolicity is intrinsic finite geometric H¹,
equivalently the usual 2g−2+r>0 condition on every compactification. -/
theorem finiteField_threeStep_smoothAffine_scheme_isomorphism
    (k κ : Type) [Field k] [Finite k] [Field κ] [IsAlgClosed κ]
    [Algebra k κ] [IsSepClosure k κ]
    {X Y : Scheme} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
    [SmoothOfRelativeDimension 1 g] [GeometricallyIntegral g]
    {ΩX ΩY : Type} [Field ΩX] [Field ΩY] [IsSepClosed ΩX] [IsSepClosed ΩY]
    (x : Spec (.of ΩX) ⟶ X) (y : Spec (.of ΩY) ⟶ Y)
    (hhyper : GeometricallyHyperbolicAffine k κ f) :
    let πX := arithmeticFundamentalGroupHom k κ f x
    let πY := arithmeticFundamentalGroupHom k κ g y
    ∀ (e : ArithmeticThreeStepQuotient πX.toMonoidHom.ker ≃ₜ*
        ArithmeticThreeStepQuotient πY.toMonoidHom.ker),
      (∀ z, arithmeticThreeStepProjection πY (e z) = arithmeticThreeStepProjection πX z) →
        Nonempty (X ≅ Y) := by
  intro πX πY e he
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton g
  let : Algebra k X.functionField := (baseToFunctionField f).toAlgebra
  let : Algebra k Y.functionField := (baseToFunctionField g).toAlgebra
  obtain ⟨M, j, hj, hjBase, hM⟩ := exists_geometricallyIntegral_curveModel_openImmersion k f
  obtain ⟨N, l, hl, hlBase, hN⟩ := exists_geometricallyIntegral_curveModel_openImmersion k g
  have : IsOpenImmersion j := hj
  have : IsOpenImmersion l := hl
  have : GeometricallyIntegral M.toBase := hM
  have : GeometricallyIntegral N.toBase := hN
  let U := j.opensRange
  let V := l.opensRange
  let I := j.isoOpensRange
  let J := l.isoOpensRange
  have : IsAffine U := IsAffine.of_isIso I.inv
  have : IsAffine V := IsAffine.of_isIso J.inv
  have : Nonempty U := ⟨I.hom (x (IsLocalRing.closedPoint ΩX))⟩
  have : Nonempty V := ⟨J.hom (y (IsLocalRing.closedPoint ΩY))⟩
  have : GeometricallyIntegral (U.ι ≫ M.toBase) :=
    GeometricallyIntegral.comp_of_isOpenImmersion U.ι M.toBase
  have : GeometricallyIntegral (V.ι ≫ N.toBase) :=
    GeometricallyIntegral.comp_of_isOpenImmersion V.ι N.toBase
  have : GeometricallyConnected (U.ι ≫ M.toBase) :=
    GeometricallyIrreducible.geometricallyConnected (U.ι ≫ M.toBase)
  have : GeometricallyConnected (V.ι ≫ N.toBase) :=
    GeometricallyIrreducible.geometricallyConnected (V.ι ≫ N.toBase)
  have hI : I.hom ≫ (U.ι ≫ M.toBase) = f := by
    rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι, hjBase]
  have hJ : J.hom ≫ (V.ι ≫ N.toBase) = g := by
    rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι, hlBase]
  obtain ⟨aX, _haXreal, haX⟩ := ArithmeticIsomorphisms.exists_arithmetic_groupEquiv_of_schemeIso
    k κ f (U.ι ≫ M.toBase) I hI x (x ≫ I.hom)
  obtain ⟨aY, _haYreal, haY⟩ := ArithmeticIsomorphisms.exists_arithmetic_groupEquiv_of_schemeIso
    k κ g (V.ι ≫ N.toBase) J hJ y (y ≫ J.hom)
  let πU := arithmeticFundamentalGroupHom k κ (U.ι ≫ M.toBase) (x ≫ I.hom)
  let πV := arithmeticFundamentalGroupHom k κ (V.ι ≫ N.toBase) (y ≫ J.hom)
  let βX := arithmeticThreeStepCongr πX πU aX haX
  let βY := arithmeticThreeStepCongr πY πV aY haY
  let eUV := βX.symm.trans (e.trans βY)
  have heUV (z : ArithmeticThreeStepQuotient πU.toMonoidHom.ker) :
      arithmeticThreeStepProjection πV (eUV z) = arithmeticThreeStepProjection πU z := by
    change arithmeticThreeStepProjection πV (βY (e (βX.symm z))) = _
    rw [arithmeticThreeStepCongr_over_base πY πV aY haY, he]
    have h := arithmeticThreeStepCongr_over_base πX πU aX haX (βX.symm z)
    rw [ContinuousMulEquiv.apply_symm_apply] at h
    exact h.symm
  have hh : 0 < 2 * (geometricGenus k M.toBase : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ M.toBase j) : ℤ) :=
    (geometricallyHyperbolicAffine_iff k κ M.toBase j).mp (hjBase.symm ▸ hhyper)
  have hU : 0 < 2 * (geometricGenus k M.toBase : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ M.toBase U.ι) : ℤ) := by
    have hRange : Set.range U.ι = Set.range j := by
      rw [Scheme.Opens.range_ι]
      change (j.opensRange : Set M.C) = _
      exact Scheme.Hom.coe_opensRange j
    simpa only [GeometricBoundaryPoint, hRange] using hh
  obtain ⟨B⟩ := finiteField_threeStep_affine_scheme_isomorphism k κ Y.functionField
    M.toBase N U V (x ≫ I.hom) (y ≫ J.hom) hU eUV heUV
  exact ⟨I ≪≫ B ≪≫ J.symm⟩

end AnabelianGeometry.FiniteField
