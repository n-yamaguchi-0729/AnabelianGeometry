/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverHyperbolicity
public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryPlaceCardinality
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.FiniteEtaleHyperbolicity
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FullConstantGeometricCover
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # Hyperbolicity of an arithmetic cover over its full constant field -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups
open AnabelianGeometry.FiniteField AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- Compute the two logarithmic Euler characteristics over a common
algebraically closed field. No assumption on either boundary is needed. -/
theorem hyperbolic_of_finiteEtale_over_fullConstants
    (k E K : Type) [Field k] [Field E] [Field K] [CharZero K] [IsAlgClosed K]
    [Algebra k E] [Algebra k K] [Algebra E K] [IsScalarTower k E K]
    [IsFiniteEtale (Spec.algebraMap k E)]
    {C D X Y : Scheme} [IsIntegral C] [IsIntegral D] [IsIntegral X] [IsIntegral Y]
    [CompactSpace X] [QuasiSeparatedSpace X]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of E))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
    (v : Y ⟶ X) [IsFiniteEtale v] (h : v ≫ j ≫ c = (i ≫ d) ≫ Spec.algebraMap k E)
    (hX : 0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k K c j) : ℤ)) :
    0 < 2 * (SmoothProperCurve.geometricGenus E d : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint E K d i) : ℤ) := by
  let b := Spec.algebraMap k K
  let a := Spec.algebraMap E K
  let f := j ≫ c
  let g := i ≫ d
  let U := (pullback b f : Scheme)
  let V := (pullback a g : Scheme)
  let C' := (pullback b c : Scheme)
  let D' := (pullback a d : Scheme)
  let c' := pullback.fst b c
  let d' := pullback.fst a d
  let : GeometricallyIntegral f := GeometricallyIntegral.comp_of_isOpenImmersion j c
  let : GeometricallyIntegral g := GeometricallyIntegral.comp_of_isOpenImmersion i d
  let : IsIntegral U := GeometricallyIntegral.geometrically_isIntegral (f := f)
    b (pullback.snd b f) (pullback.fst b f) (IsPullback.of_hasPullback b f).flip
  let : IsIntegral V := GeometricallyIntegral.geometrically_isIntegral (f := g)
    a (pullback.snd a g) (pullback.fst a g) (IsPullback.of_hasPullback a g).flip
  let : IsIntegral C' := GeometricallyIntegral.geometrically_isIntegral (f := c)
    b (pullback.snd b c) c' (IsPullback.of_hasPullback b c).flip
  let : IsIntegral D' := GeometricallyIntegral.geometrically_isIntegral (f := d)
    a (pullback.snd a d) d' (IsPullback.of_hasPullback a d).flip
  let : Algebra K C'.functionField := (baseToFunctionField c').toAlgebra
  let : Algebra K D'.functionField := (baseToFunctionField d').toAlgebra
  let M := CurveModel.ofSmoothProperCurve c'
  let N := CurveModel.ofSmoothProperCurve d'
  let j' : U ⟶ M.C := coefficientModelMap b c j
  let i' : V ⟶ N.C := coefficientModelMap a d i
  let : IsOpenImmersion j' := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (coefficientBaseChange_isPullback b c j).flip inferInstance
  let : IsOpenImmersion i' := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (coefficientBaseChange_isPullback a d i).flip inferInstance
  let : SmoothOfRelativeDimension 1 f := smoothOfRelativeDimension_comp 0 1 j c
  let : Smooth (pullback.fst b f) := MorphismProperty.of_isPullback (P := @Smooth)
    (IsPullback.of_hasPullback b f).flip (SmoothOfRelativeDimension.smooth 1 f)
  let : IsNormalIntegral U := Smooth.isNormalIntegral_of_isIntegral (pullback.fst b f)
  let : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst b f)
  let : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace (pullback.snd b f)
  let : IsLocallyNoetherian C' := LocallyOfFiniteType.isLocallyNoetherian c'
  let : QuasiSeparatedSpace M.C := inferInstanceAs (QuasiSeparatedSpace C')
  let : QuasiCompact j' := quasiCompact_of_compactSpace j'
  let : QuasiSeparated j' := QuasiSeparated.of_quasiSeparatedSpace j'
  obtain ⟨w, hw, hwK, -⟩ :=
    FiniteEtale.exists_geometric_finiteEtale_over_fullConstants k E K f g v h
  let : IsFiniteEtale w := hw
  have hj : j' ≫ M.toBase = pullback.fst b f := pullback.lift_fst _ _ _
  have hi : i' ≫ N.toBase = pullback.fst a g := pullback.lift_fst _ _ _
  have hc : Nat.card (GeometricBoundaryPoint k K c j) = Nat.card (M.openBoundaryPlaces j') :=
    Nat.card_congr (geometricBoundaryPointEquiv_baseChangeBoundaryPlaces k K c j)
  have hd : Nat.card (GeometricBoundaryPoint E K d i) = Nat.card (N.openBoundaryPlaces i') :=
    Nat.card_congr (geometricBoundaryPointEquiv_baseChangeBoundaryPlaces E K d i)
  rw [hc, geometricGenus_eq_genusFF_coefficientPullback k K c] at hX
  rw [hd, geometricGenus_eq_genusFF_coefficientPullback E K d]
  exact hyperbolic_of_finiteEtale_model M N j' i' w (by rw [hj, hi]; exact hwK) hX

end AnabelianGeometry.ArithmeticIsomorphisms
