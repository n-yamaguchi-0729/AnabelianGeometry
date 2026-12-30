/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenus
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Models.Construction.GenericSourceFieldPresentation
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverHyperbolicity
public import Nyll.AnabelianGeometry.FiniteField.GenusZeroConstantModel
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Integral
public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberIso
public import Nyll.EtaleFundamentalGroups.GaloisCategories.Functoriality
public import Nyll.EtaleFundamentalGroups.GaloisCategories.GaloisObjectQuotient
public import Nyll.EtaleFundamentalGroups.GaloisCovers.CompactificationBoundary
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFieldExtensionConjugacy
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldIsomorphismSource
public import Nyll.EtaleFundamentalGroups.GeometricFiber.Functoriality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCover
public import Nyll.EtaleFundamentalGroups.Purity.PuncturedSpectrumConnectedRestriction
public import Nyll.ProCGroups.Abelian.ArithmeticFirstQuotient
public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.SchemeTheory.FunctionFields.GeometricIntegrality
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.AnabelianGeometry.GrothendieckConjecture.Full.FiniteField.AffineCurves.FullNativeDeckSquare
public import Nyll.AnabelianGeometry.FiniteField.Inertia.CofinalBoundaryCovers
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ThreeStepCoverConstants
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FullGroupCoverTransport
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FullConstantCompactification
public import Nyll.EtaleFundamentalGroups.GaloisCovers.IsomorphismTransport
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ReconstructionPoint
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Reconstructing full-group covering diagrams at the original points

The original marked full group isomorphism constructs the target of an
actual Galois cover with sufficient boundary and identifies their full
constants. Reconstruction retains the first realization for fixed-base
rigidity and actual intertwining points for finite-quotient compactness.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

private theorem rebase_full_arithmetic_marking
    (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
    {S T : Scheme} (fS : S ⟶ Spec (.of k)) (fT : T ⟶ Spec (.of k))
    {Ω₁ Ω₂ Ω₃ Ω₄ : Type} [Field Ω₁] [Field Ω₂] [Field Ω₃] [Field Ω₄]
    [IsSepClosed Ω₁] [IsSepClosed Ω₂] [IsSepClosed Ω₃] [IsSepClosed Ω₄]
    (s₀ : Spec (.of Ω₁) ⟶ S) (s : Spec (.of Ω₂) ⟶ S)
    (t₀ : Spec (.of Ω₃) ⟶ T) (t : Spec (.of Ω₄) ⟶ T)
    (sA : fiber s₀ ≅ fiber s) (sB : fiber t₀ ≅ fiber t)
    (e : π₁ᵉᵗ(s) ≃ₜ* π₁ᵉᵗ(t))
    (he : ∀ z, arithmeticFundamentalGroupHom k κ fT t (e z) =
      arithmeticFundamentalGroupHom k κ fS s z)
    (g : π₁ᵉᵗ(s₀)) :
    arithmeticFundamentalGroupHom k κ fT t₀
        (((continuousConjAut sA).trans (e.trans (continuousConjAut sB).symm)) g) =
      arithmeticFundamentalGroupHom k κ fS s₀ g := by
  let βA := continuousConjAut sA
  let βB := continuousConjAut sB
  let shifted := βB.symm (e (βA g))
  calc
    _ = arithmeticFundamentalGroupHom k κ fT t (βB shifted) :=
      (arithmeticFundamentalGroupHom_fiberIso_of_finite_base k κ fT t₀ t sB shifted).symm
    _ = arithmeticFundamentalGroupHom k κ fT t (e (βA g)) :=
      congrArg (arithmeticFundamentalGroupHom k κ fT t) (βB.apply_symm_apply _)
    _ = arithmeticFundamentalGroupHom k κ fS s (βA g) := he _
    _ = _ := arithmeticFundamentalGroupHom_fiberIso_of_finite_base k κ fS s₀ s sA g

private def embedAlgebraicConstants (k E κ : Type) [Field k] [Field E] [Field κ]
    [Algebra k E] [Algebra k κ] [Algebra.IsAlgebraic k E] [IsAlgClosed κ] [IsSepClosure k κ] :
    { a : Algebra E κ // let _ := a; IsScalarTower k E κ ∧ IsSepClosure E κ } := by
  let σ : E →ₐ[k] κ := IsAlgClosed.lift
  let a := σ.toRingHom.toAlgebra
  refine ⟨a, ?_⟩
  let : Algebra E κ := a
  have tower : IsScalarTower k E κ := IsScalarTower.of_algHom σ
  exact ⟨tower, IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩

private theorem exists_target_full_constant_structure
    (k κ F : Type) [Field k] [Finite k] [Field κ] [IsAlgClosed κ]
    [Algebra k κ] [IsSepClosure k κ] [Field F] [Algebra k F] (M : CurveModel k F)
    {T : Scheme} [IsIntegral T] [IsNormalIntegral T] [IsLocallyNoetherian T]
    (jT : T ⟶ M.C) [IsOpenImmersion jT] [QuasiCompact jT] [QuasiSeparated jT]
    (B : FiniteEtale T) [IsGalois B] :
    let _ : IsIntegral B.left := isIntegral_left_of_isConnected_finiteEtale B
    let cB₀ : B.left ⟶ Spec (.of k) := B.hom ≫ jT ≫ M.toBase
    let _ : Algebra k B.left.functionField := (baseToFunctionField cB₀).toAlgebra
    let E := algebraicClosure k B.left.functionField
    let qB := connectedCoverGenericComposite B ≫ jT
    let jB := connectedCoverCompactificationInclusion jT B
    Finite E ∧ ∃ (constantAlgebra : Algebra E κ) (cB : qB.normalization ⟶ Spec (.of E)),
      let _ : Algebra E κ := constantAlgebra
      IsScalarTower k E κ ∧ IsSepClosure E κ ∧ IsProper cB ∧
      SmoothOfRelativeDimension 1 cB ∧ GeometricallyIntegral cB ∧
      GeometricallyIntegral (jB ≫ cB) ∧
      (jB ≫ cB) ≫ Spec.map (CommRingCat.ofHom (algebraMap k E)) = cB₀ ∧
      IsIntegral qB.normalization ∧ IsNormalIntegral qB.normalization := by
  intro integral base baseAlgebra E qB jB
  have structureExists := connectedCoverCompactification_exists_fullConstants_structure M jT B
  obtain ⟨cB, _, proper, smooth, geometric, _, openGeometric, overBase, _⟩ := structureExists.2
  have : Algebra.IsAlgebraic k E := algebraicClosure.isAlgebraic k B.left.functionField
  let constants := embedAlgebraicConstants k E κ
  have : GeometricallyIntegral cB := geometric
  have : IsIntegral qB.normalization := GeometricallyIntegral.isIntegral_of_subsingleton cB
  have : SmoothOfRelativeDimension 1 cB := smooth
  have : Smooth cB := SmoothOfRelativeDimension.smooth 1 cB
  have : IsNormalIntegral qB.normalization := Smooth.isNormalIntegral_of_isIntegral cB
  exact ⟨structureExists.1, constants.val, cB, constants.property.1, constants.property.2, proper,
    smooth, geometric, openGeometric, overBase, inferInstance, inferInstance⟩

/-- The original-point cover, first-quotient realization, and finite-level pointings. -/
def fullCoverReconstructionAtPoints
    (k κ : Type) [Field k] [Finite k] [Field κ] [IsAlgClosed κ]
    [Algebra k κ] [IsSepClosure k κ]
    {S T : Scheme} [hS : IsIntegral S] [IsNormalIntegral S] [hT : IsIntegral T]
    [IsNormalIntegral T] (fT : T ⟶ Spec (.of k)) (A : FiniteEtale S)
    [@PreGaloisCategory.IsGalois (FiniteEtale S) _ (@FiniteEtale.galoisCategory S
      (@IrreducibleSpace.connectedSpace S _ (@irreducibleSpace_of_isIntegral S hS))) A]
    {ΩS ΩT : Type} [Field ΩS] [Field ΩT] [IsSepClosed ΩS] [IsSepClosed ΩT]
    (s : Spec (.of ΩS) ⟶ S) (t : Spec (.of ΩT) ⟶ T)
    (e : π₁ᵉᵗ(s) ≃ₜ* π₁ᵉᵗ(t)) : Prop :=
    let _ : ConnectedSpace S :=
      @IrreducibleSpace.connectedSpace S _ (@irreducibleSpace_of_isIntegral S hS)
    let _ : ConnectedSpace T :=
      @IrreducibleSpace.connectedSpace T _ (@irreducibleSpace_of_isIntegral T hT)
    let _ : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
    let xA := A.left.genericExtensionMorphism (SeparableClosure A.left.functionField)
    ∃ (B : FiniteEtale T) (_ : IsGalois B),
      let _ : IsIntegral B.left := isIntegral_left_of_isConnected_finiteEtale B
      let xB := B.left.genericExtensionMorphism (SeparableClosure B.left.functionField)
      ∃ (sA : fiber (xA ≫ A.hom) ≅ fiber s) (sB : fiber (xB ≫ B.hom) ≅ fiber t)
        (r : π₁ᵉᵗ(xA) ≃ₜ* π₁ᵉᵗ(xB)) (f : A.left ≅ B.left)
        (tf : pullback f.hom ⋙ fiber xA ≅ fiber xB),
        (∀ z, autHomOfCompIso (pullback B.hom) (pullbackFiberIso B.hom xB ≪≫ sB) (r z) =
          e (autHomOfCompIso (pullback A.hom) (pullbackFiberIso A.hom xA ≪≫ sA) z)) ∧
        ∃ I : S ≅ T, A.hom ≫ I.hom = f.hom ≫ B.hom ∧
          ∃ d : ArithmeticFirstQuotient
            ((arithmeticFundamentalGroupHom k κ fT t).comp
              (autHomOfCompIso (pullback B.hom) (pullbackFiberIso B.hom xB ≪≫ sB))).toMonoidHom.ker,
            (∀ z, arithmeticFirstMk
                ((arithmeticFundamentalGroupHom k κ fT t).comp
                  (autHomOfCompIso (pullback B.hom)
                    (pullbackFiberIso B.hom xB ≪≫ sB))).toMonoidHom.ker
                (autHomOfCompIso (pullback f.hom) tf z) =
              d * arithmeticFirstMk
                ((arithmeticFundamentalGroupHom k κ fT t).comp
                  (autHomOfCompIso (pullback B.hom)
                    (pullbackFiberIso B.hom xB ≪≫ sB))).toMonoidHom.ker
                (r z) * d⁻¹) ∧
            ∀ tI : pullback I.hom ⋙ fiber s ≅ fiber t,
              ∃ y : (fiber t).obj B, ∀ g : π₁ᵉᵗ(s),
                autHomOfCompIso (pullback I.hom) tI g • y = (fiber t).map
                  ((galoisObjectQuotientMonoidHom (fiber t) π₁ᵉᵗ(t) B
                    (sB.hom.app B (liftedFiberPoint B xB)) (e g)).unop.asIso.hom) y

/-- Construct both the native first realization for fixed-base comparison
and actual finite-level pointings from an original marked full group map.
The target cover and its common full constants are constructed internally. -/
theorem exists_full_cover_reconstruction_over_original_points
    (k E κ F : Type) [Field k] [Finite k] [Field E] [Finite E]
    [Field κ] [IsAlgClosed κ] [Algebra k κ] [IsSepClosure k κ]
    [Algebra k E] [Algebra E κ] [IsScalarTower k E κ] [IsSepClosure E κ]
    [Field F] [Algebra k F] (M : CurveModel k F)
    {S T C : Scheme} [IsIntegral S] [IsNormalIntegral S] [IsAffine S]
    [IsIntegral T] [IsNormalIntegral T] [IsAffine T] [IsLocallyNoetherian T]
    [IsIntegral C]
    (fS : S ⟶ Spec (.of k)) (jT : T ⟶ M.C)
    [IsOpenImmersion jT] [QuasiCompact jT] [QuasiSeparated jT]
    (A : FiniteEtale S) [IsGalois A]
    (cA : C ⟶ Spec (.of E)) [IsProper cA] [SmoothOfRelativeDimension 1 cA]
    [GeometricallyIntegral cA] (jA : A.left ⟶ C) [IsOpenImmersion jA]
    (hA : (jA ≫ cA) ≫ Spec.map (CommRingCat.ofHom (algebraMap k E)) = A.hom ≫ fS)
    {ΩS ΩT : Type} [Field ΩS] [Field ΩT] [IsSepClosed ΩS] [IsSepClosed ΩT]
    (s : Spec (.of ΩS) ⟶ S) (t : Spec (.of ΩT) ⟶ T)
    (e : π₁ᵉᵗ(s) ≃ₜ* π₁ᵉᵗ(t))
    (he : ∀ z, arithmeticFundamentalGroupHom k κ (jT ≫ M.toBase) t (e z) =
      arithmeticFundamentalGroupHom k κ fS s z)
    (hthree : 3 ≤ Nat.card (GeometricBoundaryPoint E κ cA jA)) :
    fullCoverReconstructionAtPoints k κ (jT ≫ M.toBase) A s t e := by
  let : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
  let xA := A.left.genericExtensionMorphism (SeparableClosure A.left.functionField)
  have : IsNormalIntegral A.left := isNormalIntegral_left_of_isConnected_finiteEtale A
  have : IsFiniteEtale A.hom := A.prop
  obtain ⟨sA⟩ := nonempty_fiber_iso (X := S) (xA ≫ A.hom) s
  let βA := continuousConjAut sA
  obtain ⟨B, hGB, hn⟩ := exists_galoisCover_fullEquiv_at_any_point A xA t (βA.trans e)
  let : IsGalois B := hGB
  let hIB : IsIntegral B.left := isIntegral_left_of_isConnected_finiteEtale B
  let xB := B.left.genericExtensionMorphism (SeparableClosure B.left.functionField)
  have : IsNormalIntegral B.left := isNormalIntegral_left_of_isConnected_finiteEtale B
  have : IsFiniteEtale B.hom := B.prop
  obtain ⟨sB, r, hr, _, _⟩ := hn (SeparableClosure B.left.functionField) xB
  let βB := continuousConjAut sB
  let en := βA.trans (e.trans βB.symm)
  have hrfixed (z : π₁ᵉᵗ(xA)) :
      autHomOfCompIso (pullback B.hom) (pullbackFiberIso B.hom xB ≪≫ sB) (r z) =
        e (autHomOfCompIso (pullback A.hom) (pullbackFiberIso A.hom xA ≪≫ sA) z) := by
    simp only [autHomOfCompIso_apply, Iso.trans_conjAut]
    change βB (fundamentalGroupHom B.hom xB (r z)) =
      e (βA (fundamentalGroupHom A.hom xA z))
    rw [hr]
    exact βB.apply_symm_apply _
  let πS := arithmeticFundamentalGroupHom k κ fS (xA ≫ A.hom)
  let πT := arithmeticFundamentalGroupHom k κ (jT ≫ M.toBase) (xB ≫ B.hom)
  have hen (g : π₁ᵉᵗ(xA ≫ A.hom)) : πT (en g) = πS g :=
    rebase_full_arithmetic_marking k κ fS (jT ≫ M.toBase)
      (xA ≫ A.hom) s (xB ≫ B.hom) t sA sB e he g
  let cB₀ : B.left ⟶ Spec (.of k) := B.hom ≫ jT ≫ M.toBase
  let : Algebra k B.left.functionField := (baseToFunctionField cB₀).toAlgebra
  let E₂ := algebraicClosure k B.left.functionField
  let qB := connectedCoverGenericComposite B ≫ jT
  let jB := connectedCoverCompactificationInclusion jT B
  have targetConstants := exists_target_full_constant_structure k κ F M jT B
  let : Finite E₂ := targetConstants.1
  obtain ⟨targetAlgebra, cB, tower, closure, hpB, hsB, hgB, hogB, hobB, integral, normal⟩ :=
    targetConstants.2
  let : Algebra E₂ κ := targetAlgebra
  have : IsScalarTower k E₂ κ := tower
  have : IsSepClosure E₂ κ := closure
  have : Smooth cA := SmoothOfRelativeDimension.smooth 1 cA
  have : IsNormalIntegral C := Smooth.isNormalIntegral_of_isIntegral cA
  have : GeometricallyIntegral (jA ≫ cA) := GeometricallyIntegral.comp_of_isOpenImmersion jA cA
  have : GeometricallyConnected (jA ≫ cA) :=
    GeometricallyIrreducible.geometricallyConnected (jA ≫ cA)
  have : GeometricallyConnected (jB ≫ cB) :=
    GeometricallyIrreducible.geometricallyConnected (jB ≫ cB)
  obtain ⟨θ, _, _⟩ := exists_unique_fullConstantAlgEquiv_of_full_cover_square
    k E E₂ κ fS (jT ≫ M.toBase) (jA ≫ cA) (jB ≫ cB)
    A.hom B.hom hA.symm hobB.symm xA xB en hen r hr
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
  have : IsProper cBE := inferInstance
  have : SmoothOfRelativeDimension 1 cBE := smoothOfRelativeDimension_comp 1 0 cB τ.hom
  have : MorphismProperty.RespectsIso (@GeometricallyIntegral : MorphismProperty Scheme) := by
    rw [GeometricallyIntegral.eq_geometrically, geometrically_eq_universally]
    exact MorphismProperty.universally_respectsIso _
  have : GeometricallyIntegral cBE :=
    (MorphismProperty.cancel_right_of_respectsIso @GeometricallyIntegral cB τ.hom).2 hgB
  have : GeometricallyIntegral (jB ≫ cBE) := GeometricallyIntegral.comp_of_isOpenImmersion jB cBE
  have : GeometricallyConnected (jB ≫ cBE) :=
    GeometricallyIrreducible.geometricallyConnected (jB ≫ cBE)
  let πA := arithmeticFundamentalGroupHom E κ (jA ≫ cA) xA
  let πB := arithmeticFundamentalGroupHom E κ (jB ≫ cBE) xB
  have hmark (z : π₁ᵉᵗ(xA)) : πB (r z) = πA z :=
    arithmeticFundamentalGroupHom_fullConstant_cover_marked k E κ fS (jT ≫ M.toBase)
      (jA ≫ cA) (jB ≫ cBE) A.hom B.hom hA.symm hBE.symm xA xB en hen r hr z
  have : Surjective A.hom := IsFiniteEtale.surjective (show A.left ⟶ S from A.hom)
  have : Surjective B.hom := IsFiniteEtale.surjective (show B.left ⟶ T from B.hom)
  let sourceCoverIso : A ≅ FiniteEtale.mk (show A.left ⟶ S from A.hom) :=
    MorphismProperty.Over.isoMk (Iso.refl A.left) (Category.id_comp A.hom)
  let targetCoverIso : B ≅ FiniteEtale.mk (show B.left ⟶ T from B.hom) :=
    MorphismProperty.Over.isoMk (Iso.refl B.left) (Category.id_comp B.hom)
  have := isGalois_of_iso sourceCoverIso
  have := isGalois_of_iso targetCoverIso
  have nativeReconstruction :=
    exists_descended_full_cover_reconstruction_with_pointing (S := S) (T := T)
      E κ cA cBE jA jB (show A.left ⟶ S from A.hom) (show B.left ⟶ T from B.hom)
  have reconstructed := nativeReconstruction en r hr hmark hthree
  obtain ⟨Φ, fbar, f, hsource, a, ha, R, hRnative, hf, b, hreal, I, hI, _⟩ := reconstructed
  let tf := schemeIsoFieldSourceFiberIso Φ a ha
    (A.left.fromSpecStalk (genericPoint A.left))
    (B.left.fromSpecStalk (genericPoint B.left)) f hsource
  obtain ⟨d, hd⟩ := exists_cover_first_realization_over_original_base
    (k := E) (κ := κ) (c₁ := cA) (c₂ := cBE) (j₁ := jA) (j₂ := jB)
    (v₂ := B.hom) (f := f) (Φ := Φ) (hsource := hsource) (a := a) (ha := ha)
    (R := R) (hRnative := hRnative) (r := r) (b := b) (hrealization := hreal)
    k (jT ≫ M.toBase) hBE.symm t sB
  delta fullCoverReconstructionAtPoints
  refine ⟨B, hGB, sA, sB, r, f, tf, hrfixed, I, hI, d, hd, ?_⟩
  intro tI
  apply exists_intertwiningPoint_of_native_scheme_deck_square
    s t A B xA xB sA sB e I.hom tI f.hom hI
  have : CompactSpace πA.toMonoidHom.ker :=
    (ProCGroups.ContinuousMonoidHom.isClosed_ker πA).isClosedEmbedding_subtypeVal.compactSpace
  have : CompactSpace πB.toMonoidHom.ker :=
    (ProCGroups.ContinuousMonoidHom.isClosed_ker πB).isClosedEmbedding_subtypeVal.compactSpace
  have hker : πA.toMonoidHom.ker.map r.toMonoidHom = πB.toMonoidHom.ker := by
    apply Subgroup.ext
    intro z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (hmark w).trans hw
    · intro hz
      refine ⟨r.symm z, ?_, r.apply_symm_apply z⟩
      change πA (r.symm z) = 1
      rw [← hmark, r.apply_symm_apply]
      exact hz
  let q := arithmeticCongr Set.univ πA.toMonoidHom.ker πB.toMonoidHom.ker r hker
  have hq (z) : arithmeticProjection Set.univ πB (q z) = arithmeticProjection Set.univ πA z :=
    arithmeticCongr_over_base Set.univ πA πB r hker hmark z
  have hhyperA : 0 < 2 * (SmoothProperCurve.geometricGenus E cA : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint E κ cA jA) : ℤ) := by omega
  have hhyperB := (hyperbolic_iff_of_marked_mixed E κ cA cBE jA jB xA xB
    Set.univ q hq).mp hhyperA
  let : Fintype E := Fintype.ofFinite E
  have : SmoothOfRelativeDimension 1 (jA ≫ cA) := smoothOfRelativeDimension_comp 0 1 jA cA
  have : IsDominant (A.left.fromSpecStalk (genericPoint A.left)) := fullDeckGenericDominant A.left
  let : Algebra E A.left.functionField := (baseToFunctionField (jA ≫ cA)).toAlgebra
  let data := CurveModel.genericFieldSourceRatFuncAlgebra (jA ≫ cA)
    (A.left.fromSpecStalk (genericPoint A.left)) (fromSpecStalk_genericPoint_comp_base (jA ≫ cA))
  let : Algebra (RatFunc E) A.left.functionField := data.val
  have : IsScalarTower E (RatFunc E) A.left.functionField := data.property.1
  have : FunctionField E A.left.functionField := data.property.2.1
  intro g
  let s₀ : Spec (.of (SeparableClosure A.left.functionField)) ⟶ S := xA ≫ A.hom
  let t₀ : Spec (.of (SeparableClosure B.left.functionField)) ⟶ T := xB ≫ B.hom
  exact schemeIso_open_deck_square_of_original_full_representatives (S := S) (T := T)
    E κ cA cBE jA jB (show A.left ⟶ S from A.hom) (show B.left ⟶ T from B.hom)
    f fbar hf Φ hsource a ha R hRnative hhyperB en r hr b hreal
    _ _ g
    (galoisObjectQuotientMonoidHom_evaluation (fiber s₀) π₁ᵉᵗ(s₀)
      A (liftedFiberPoint A xA) g)
    (galoisObjectQuotientMonoidHom_evaluation (fiber t₀) π₁ᵉᵗ(t₀)
      B (liftedFiberPoint B xB) (en g))

/-- Actual reconstructed covering diagrams are cofinal over every pointed
Galois cover of an affine hyperbolic curve. The source domination, its full
constants and sufficient boundary are constructed before target transport. -/
theorem exists_cofinal_full_cover_reconstruction
    (k κ F : Type) [Field k] [Finite k] [Field κ] [IsAlgClosed κ]
    [Algebra k κ] [IsSepClosure k κ] [Field F] [Algebra k F]
    {C : Scheme} [IsIntegral C] (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (U : C.Opens) [IsIntegral U] [IsNormalIntegral U] [IsAffine U]
    (M : CurveModel k F) {T : Scheme}
    [IsIntegral T] [IsNormalIntegral T] [IsAffine T] [IsLocallyNoetherian T]
    (jT : T ⟶ M.C) [IsOpenImmersion jT] [QuasiCompact jT] [QuasiSeparated jT]
    {ΩS ΩT : Type} [Field ΩS] [Field ΩT] [IsSepClosed ΩS] [IsSepClosed ΩT]
    (s : Spec (.of ΩS) ⟶ U) (t : Spec (.of ΩT) ⟶ T)
    (e : π₁ᵉᵗ(s) ≃ₜ* π₁ᵉᵗ(t))
    (he : ∀ z, arithmeticFundamentalGroupHom k κ (jT ≫ M.toBase) t (e z) =
      arithmeticFundamentalGroupHom k κ (U.ι ≫ c) s z)
    (hhyper : 0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c U.ι) : ℤ))
    (A : FiniteEtale U) [IsGalois A] (a : (fiber s).obj A) :
    ∃ (D : FiniteEtale U) (_ : IsGalois D) (z : (fiber s).obj D) (d : D ⟶ A),
      (fiber s).map d z = a ∧
      fullCoverReconstructionAtPoints k κ (jT ≫ M.toBase) D s t e := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  obtain ⟨D, hGD, z, d, hd, hID, hgeom⟩ :=
    exists_pointed_galois_cover_three_boundary_domination k κ c U s A a hhyper
  let : IsGalois D := hGD
  let : IsIntegral D.left := hID
  let cD : D.left ⟶ Spec (.of k) := D.hom ≫ U.ι ≫ c
  let : Algebra k D.left.functionField := (baseToFunctionField cD).toAlgebra
  let E := algebraicClosure k D.left.functionField
  let qD := connectedCoverGenericComposite D ≫ U.ι
  let jD := connectedCoverCompactificationInclusion U.ι D
  obtain ⟨hE, cE, σ, _hbase, hp, hs, hg, _hos, _hog, hob, _hgen, hthree⟩ := hgeom
  let : Finite E := hE
  let : Algebra E κ := σ.toRingHom.toAlgebra
  have : IsScalarTower k E κ := IsScalarTower.of_algHom σ
  have : IsSepClosure E κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  have : IsProper cE := hp
  have : SmoothOfRelativeDimension 1 cE := hs
  have : GeometricallyIntegral cE := hg
  have : IsIntegral qD.normalization := GeometricallyIntegral.isIntegral_of_subsingleton cE
  refine ⟨D, hGD, z, d, hd, ?_⟩
  exact exists_full_cover_reconstruction_over_original_points k E κ F M
    (U.ι ≫ c) jT D cE jD hob s t e he hthree

end AnabelianGeometry.FiniteField
