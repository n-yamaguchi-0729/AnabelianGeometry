/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.Absolute.FullSemilinear
public import Nyll.AnabelianGeometry.GrothendieckConjecture.Full.NumberField.AffineCurves.NumberFieldFullAffineIsom

/-! # Absolute étale Isom for affine hyperbolic curves over number fields -/

public section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicCurve EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.WeightFiltration
open AnabelianGeometry.FiniteField

namespace AnabelianGeometry.Absolute

/-- Geometric points of the two affine opens for which relative Isom is bijective. -/
theorem exists_geometricPoints_bijective_relativeAffineIsom
    (k : Type) [Field k] [NumberField k] {C D : Scheme} [IsIntegral C] [IsIntegral D]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (U : C.Opens) (V : D.Opens) [IsAffine U] [IsAffine V]
    (hU : (U : Set C).Nonempty) (hV : (V : Set D).Nonempty)
    [GeometricallyConnected (V.ι ≫ d)]
    (hHyper : 0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k (AlgebraicClosure k) c U.ι) : ℤ)) :
    ∃ (Ω Λ : Type) (_ : Field Ω) (_ : Field Λ) (_ : IsSepClosed Ω) (_ : IsSepClosed Λ)
      (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ V),
      Function.Bijective (fun I : Over.mk (U.ι ≫ c) ≅ Over.mk (V.ι ≫ d) ↦
        geometricOuterOfSchemeIso k (U.ι ≫ c) (V.ι ≫ d) x y ((Over.forget _).mapIso I)
          I.hom.w) := by
  let K := AlgebraicClosure k
  have : Nonempty U := hU.to_subtype
  have : Nonempty V := hV.to_subtype
  have : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
  have : IsIntegral V := isIntegral_of_isOpenImmersion V.ι
  let f := U.ι ≫ c
  let g := V.ι ≫ d
  let b := Spec.algebraMap k K
  let X := (pullback b f : Scheme)
  let Y := (pullback b g : Scheme)
  have hX : IsIntegral X := originalGeometricOpen_isIntegral k K c U.ι
  have hY : IsIntegral Y := originalGeometricOpen_isIntegral k K d V.ι
  let Ω := SeparableClosure (U : Scheme).functionField
  let Λ := SeparableClosure (V : Scheme).functionField
  have : IrreducibleSpace X := @irreducibleSpace_of_isIntegral X hX
  have : IrreducibleSpace Y := @irreducibleSpace_of_isIntegral Y hY
  let _ : Algebra X.functionField Ω := (tameGenericMarking k K f).fieldAlgebra
  let _ : Algebra Y.functionField Λ := (tameGenericMarking k K g).fieldAlgebra
  let x := X.genericExtensionMorphism Ω ≫ pullback.snd b f
  let y := Y.genericExtensionMorphism Λ ≫ pullback.snd b g
  exact ⟨Ω, Λ, inferInstance, inferInstance, inferInstance, inferInstance, x, y,
    (numberFieldEtaleAffineCurveIsomEquiv k c d U V hU hV hHyper).bijective⟩

variable (k l : Type) [Field k] [Field l] [NumberField k] [NumberField l]
    {C D : Scheme} [IsIntegral C] [IsIntegral D]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of l))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (U : C.Opens) (V : D.Opens) [IsAffine U] [IsAffine V]
    (hU : (U : Set C).Nonempty) (hV : (V : Set D).Nonempty)
    (hHyper : 0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k (AlgebraicClosure k) c U.ι) : ℤ))
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ V)

/-- **Absolute affine Isom over number fields.** The ordinary full outer
isomorphisms of the étale fundamental groups are precisely the semilinear
curve isomorphisms, including the contravariant map of ground fields.
The geometric points can be chosen independently. -/
@[expose]
noncomputable def numberFieldAffineFullIsomEquiv :
    SemilinearIso (U.ι ≫ c) (V.ι ≫ d) ≃ FullOuterEquiv π₁ᵉᵗ(x) π₁ᵉᵗ(y) := by
  have : Nonempty U := hU.to_subtype
  have : Nonempty V := hV.to_subtype
  have : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
  have : IsIntegral V := isIntegral_of_isOpenImmersion V.ι
  let f := U.ι ≫ c
  let g := V.ι ≫ d
  have : GeometricallyIntegral f := GeometricallyIntegral.comp_of_isOpenImmersion U.ι c
  have : GeometricallyIntegral g := GeometricallyIntegral.comp_of_isOpenImmersion V.ι d
  have : GeometricallyConnected f := GeometricallyIrreducible.geometricallyConnected f
  have : GeometricallyConnected g := GeometricallyIrreducible.geometricallyConnected g
  have : SmoothOfRelativeDimension 1 f := smoothOfRelativeDimension_comp 0 1 U.ι c
  have : SmoothOfRelativeDimension 1 g := smoothOfRelativeDimension_comp 0 1 V.ι d
  refine Equiv.ofBijective _ (fullSemilinear_bijective f g x y ?_)
  intro r
  let d' := changeField r d
  let g' := V.ι ≫ d'
  have : GeometricallyIntegral g' := GeometricallyIntegral.comp_of_isOpenImmersion V.ι d'
  have hg' : GeometricallyConnected g' := GeometricallyIrreducible.geometricallyConnected g'
  obtain ⟨Ω', Λ', hΩ, hΛ, sΩ, sΛ, x', y', h⟩ :=
    exists_geometricPoints_bijective_relativeAffineIsom k c d' U V hU hV hHyper
  exact ⟨g', hg', Ω', Λ', hΩ, hΛ, sΩ, sΛ, x', y', changeField_comp r d V.ι, h⟩

/-- The forward bijection is the ordinary pullback map on full outer classes. -/
@[simp]
theorem numberFieldAffineFullIsomEquiv_apply [ConnectedSpace U] [ConnectedSpace V]
    (i : SemilinearIso (U.ι ≫ c) (V.ι ≫ d)) :
    numberFieldAffineFullIsomEquiv k l c d U V hU hV hHyper x y i =
      FullOuterEquiv.ofSchemeIso x y i.val.2 := rfl

include hU hV hHyper in
/-- A continuous isomorphism with no arithmetic marking determines one
field isomorphism and one scheme isomorphism over it. A suitable path
realizes the given group isomorphism itself. -/
theorem numberFieldAffineFullReconstruction (e : π₁ᵉᵗ(x) ≃ₜ* π₁ᵉᵗ(y)) :
    ∃! i : SemilinearIso (U.ι ≫ c) (V.ι ≫ d),
      ∃ t : fiber (x ≫ i.val.2.hom) ≅ fiber y,
        ∀ a, e a = continuousConjAut t (fundamentalGroupHom i.val.2.hom x a) := by
  have : Nonempty U := hU.to_subtype
  have : Nonempty V := hV.to_subtype
  have : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
  have : IsIntegral V := isIntegral_of_isOpenImmersion V.ι
  let F := numberFieldAffineFullIsomEquiv k l c d U V hU hV hHyper x y
  have h (i : SemilinearIso (U.ι ≫ c) (V.ι ≫ d)) :
      F i = FullOuterEquiv.mk e ↔
        ∃ t : fiber (x ≫ i.val.2.hom) ≅ fiber y,
          ∀ a, e a = continuousConjAut t (fundamentalGroupHom i.val.2.hom x a) :=
    FullOuterEquiv.ofSchemeIso_eq_mk_iff_exists_path x y i.val.2 e
  refine ⟨F.symm (FullOuterEquiv.mk e), (h _).mp (F.apply_symm_apply _), fun i hi ↦ ?_⟩
  exact F.injective (((h i).mpr hi).trans (F.apply_symm_apply _).symm)

end AnabelianGeometry.Absolute
