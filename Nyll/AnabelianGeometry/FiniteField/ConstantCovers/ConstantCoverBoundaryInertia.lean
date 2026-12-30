/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverAbelianizedInertia
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverNormalizationPoints
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverNormalizationRationality
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverInteriorSections
public import Nyll.AnabelianGeometry.FiniteField.Frobenius.GeometricFrobeniusCosetPresentation
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverRationalPointOrbits
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-!
# Full boundary inertia through the actual constant cover

An original rational boundary point remains rational at the transported
normalization point on every finite constant cover. Its selected full
inertia maps to the original selected full inertia, because inertia is
independent of the first-cover lift over a rational center.

Conversely, when every original closed boundary point is rational, every
rational boundary point of the actual constant cover maps to one of the
original full inertia subgroups. The original index is supplied by the
inverse of the actual first-cover point equivalence. This identifies the
finite original inertia family without requiring a bijection between the
rational boundary point sets or comparing separately chosen lifts.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField.ArithmeticSection

attribute [local instance] genericCompositeQuasiCompact genericCompositeQuasiSeparated

variable (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {C U : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : C ⟶ Spec (.of k)) [IsProper c] [GeometricallyConnected c]
  (j : U ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  (E : IntermediateField k κ) [Finite E] [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  (G : OpenSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (a : G ≃ₜ* Gal(κ/E))
  (ha : ∀ (σ : G) (x : κ), a σ x = (σ : Gal(κ/k)) x)

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
local notation "W" => CategoryTheory.Functor.obj (pullback (j ≫ c))
  (originalConstantFieldCover k E)
local notation "fE" => Limits.pullback.fst
  (CategoryTheory.Comma.hom (CategoryTheory.MorphismProperty.Comma.toComma
    (originalConstantFieldCover k E))) (j ≫ c)
local notation "cE" => constantBaseChangeCompactificationStructure k E c
local notation "jE" => constantBaseChangeOpen k E c j

omit [IsAlgClosed κ] [IsIntegral C] [IsNormalIntegral C] [IsProper c]
  [GeometricallyConnected c] [Finite E] in
private theorem constantCover_point_inertia_map
    (x : FirstCoverNormalizationPoint j Ω π) :
    let _ : CategoryTheory.PreGaloisCategory.IsConnected W :=
      constantCover_isConnected k E (j ≫ c)
    let _ : IsIntegral (W).left := isIntegral_left_of_isConnected_finiteEtale W
    let _ : IsNormalIntegral (W).left := isNormalIntegral_left_of_isConnected_finiteEtale W
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    let _ : MulAction (ArithmeticFirstQuotient πE.toMonoidHom.ker)
        (FirstCoverNormalizationPoint (U := (W).left) jE Ω πE) :=
      firstCoverNormalizationPointAction (U := (W).left) jE Ω πE
    let φ := constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
    let ι := (arithmeticPreimage (arithmeticFirstProjection π) G).toSubgroup.subtype.comp
      φ.toMonoidHom
    let xE : FirstCoverNormalizationPoint (U := (W).left) jE Ω πE :=
      constantCoverFirstNormalizationPointEquiv k κ Ω c j E G hfix a ha x
    ((MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker) xE) ⊓
        (arithmeticFirstProjection πE).toMonoidHom.ker).map ι =
      (MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker) x) ⊓
        (arithmeticFirstProjection π).toMonoidHom.ker := by
  intro instConnected instIntegral instNormal instFL instLΩ towerFLΩ instSep πE actionE
    φ ι xE
  obtain ⟨z, rfl⟩ := Quotient.exists_rep x
  have hpoint := constantCoverFirstNormalizationPointEquiv_mk k κ Ω c j E G hfix a ha z
  have hmap := constantCoverFirst_inertia_map k κ Ω c j E G hfix a ha z
  exact (congrArg
    (fun y : FirstCoverNormalizationPoint (U := (W).left) jE Ω πE =>
      ((MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker) y) ⊓
        (arithmeticFirstProjection πE).toMonoidHom.ker).map ι) hpoint).trans hmap

/-- Every original rational boundary inertia is the image of the selected
full inertia at an actual rational boundary point on the constant cover.
The inclusion is the original arithmetic covering-group inclusion. -/
theorem exists_constantCover_boundaryPoint_inertia_map
    (P : RationalBoundaryPointOfOpen k c j) :
    let _ : CategoryTheory.PreGaloisCategory.IsConnected W :=
      constantCover_isConnected k E (j ≫ c)
    let _ : IsIntegral (W).left := isIntegral_left_of_isConnected_finiteEtale W
    let _ : IsNormalIntegral (W).left := isNormalIntegral_left_of_isConnected_finiteEtale W
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    let _ : MulAction (ArithmeticFirstQuotient πE.toMonoidHom.ker)
        (FirstCoverNormalizationPoint (U := (W).left) jE Ω πE) :=
      firstCoverNormalizationPointAction (U := (W).left) jE Ω πE
    let φ := constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
    let ι := (arithmeticPreimage (arithmeticFirstProjection π) G).toSubgroup.subtype.comp
      φ.toMonoidHom
    ∃ PE : RationalBoundaryPointOfOpen E cE jE,
      ((MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker)
          (firstCoverNormalizationPointMk (U := (W).left) jE Ω πE
            (rationalNormalizationLift E Ω cE jE PE.val))) ⊓
          (arithmeticFirstProjection πE).toMonoidHom.ker).map ι =
        rationalFirstCoverInertia k κ Ω c j P.val := by
  let : Fintype k := Fintype.ofFinite k
  let : Fintype E := Fintype.ofFinite E
  intro instConnected instIntegral instNormal instFL instLΩ towerFLΩ instSep πE actionE
    φ ι
  let z := rationalNormalizationLift k Ω c j P.val
  let x := rationalFirstCoverPoint k κ Ω c j P.val
  let eX : FirstCoverNormalizationPoint j Ω π ≃
      FirstCoverNormalizationPoint (U := (W).left) jE Ω πE :=
    constantCoverFirstNormalizationPointEquiv k κ Ω c j E G hfix a ha
  have hclosed : IsClosed {(U.genericExtensionMorphism Ω ≫ j).fromNormalization z} :=
    rationalFirstCoverPoint_closed k κ Ω c j P.val
  have hG : G.toSubgroup ≤
      (MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
        (firstCoverNormalizationPointMk j Ω π z)).map
          (arithmeticFirstProjection π).toMonoidHom := by
    intro γ _
    obtain ⟨d, hd⟩ := rationalFirstCoverPoint_arithmetic_lifts k κ Ω c j P.val γ
    exact ⟨d.val, d.property, hd⟩
  obtain ⟨PE, hPE⟩ := exists_constantCover_rationalPoint_of_normalization_arithmetic_image
    k κ Ω c j E G hfix a ha z hclosed hG
  have hpoint : eX x = firstCoverNormalizationPointMk (U := (W).left) jE Ω πE
      ((constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom z) :=
    constantCoverFirstNormalizationPointEquiv_mk k κ Ω c j E G hfix a ha z
  have hxE : firstCoverNormalizationBase (U := (W).left) jE Ω πE (eX x) =
      PE.val (IsLocalRing.closedPoint E) :=
    (congrArg (firstCoverNormalizationBase (U := (W).left) jE Ω πE) hpoint).trans
      ((firstCoverNormalizationBase_mk (U := (W).left) jE Ω πE _).trans hPE.symm)
  have hboundary : PE.val (IsLocalRing.closedPoint E) ∉ Set.range jE := by
    intro h
    have hE : firstCoverNormalizationBase (U := (W).left) jE Ω πE (eX x) ∈
        Set.range jE :=
      (congrArg (fun q : constantBaseChangeCompactification k E c => q ∈ Set.range jE)
        hxE).mpr h
    have hx := (constantCoverFirstNormalizationPointEquiv_interior_iff
      k κ Ω c j E G hfix a ha x).mpr hE
    exact P.property ((congrArg (fun q : C => q ∈ Set.range j)
      (rationalFirstCoverPoint_base k κ Ω c j P.val)).mp hx)
  have hIE :
      (MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker)
        (firstCoverNormalizationPointMk (U := (W).left) jE Ω πE
          (rationalNormalizationLift E Ω cE jE PE))) ⊓
          (arithmeticFirstProjection πE).toMonoidHom.ker =
      (MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker) (eX x)) ⊓
        (arithmeticFirstProjection πE).toMonoidHom.ker := by
    let inertiaAt (f : (W).left ⟶ Spec (.of E)) : Prop :=
      let πf := arithmeticFundamentalGroupHom E κ f ((W).left.genericExtensionMorphism Ω)
      let _ : MulAction (ArithmeticFirstQuotient πf.toMonoidHom.ker)
          (FirstCoverNormalizationPoint (U := (W).left) jE Ω πf) :=
        firstCoverNormalizationPointAction (U := (W).left) jE Ω πf
      ∀ y y' : FirstCoverNormalizationPoint (U := (W).left) jE Ω πf,
        firstCoverNormalizationBase (U := (W).left) jE Ω πf y =
            PE.val (IsLocalRing.closedPoint E) →
        firstCoverNormalizationBase (U := (W).left) jE Ω πf y' =
            PE.val (IsLocalRing.closedPoint E) →
        MulAction.stabilizer (ArithmeticFirstQuotient πf.toMonoidHom.ker) y ⊓
            (arithmeticFirstProjection πf).toMonoidHom.ker =
          MulAction.stabilizer (ArithmeticFirstQuotient πf.toMonoidHom.ker) y' ⊓
            (arithmeticFirstProjection πf).toMonoidHom.ker
    have htyped : inertiaAt (jE ≫ cE) :=
      firstCoverRationalPoint_inertia_eq E κ Ω cE jE PE
    have hstructure : jE ≫ cE = fE := constantBaseChangeOpen_structure k E c j
    have hactual : inertiaAt fE := (congrArg inertiaAt hstructure).mp htyped
    exact hactual
      (firstCoverNormalizationPointMk (U := (W).left) jE Ω πE
        (rationalNormalizationLift E Ω cE jE PE))
      (eX x)
      ((firstCoverNormalizationBase_mk (U := (W).left) jE Ω πE _).trans
        (rationalNormalizationLift_base E Ω cE jE PE)) hxE
  refine ⟨⟨PE, hboundary⟩, ?_⟩
  exact (congrArg
    (fun H : Subgroup (ArithmeticFirstQuotient πE.toMonoidHom.ker) => H.map ι) hIE).trans
      (constantCover_point_inertia_map k κ Ω c j E G hfix a ha x)

/-- Once every original closed boundary point is rational, the full inertia
at every rational boundary point of the constant cover maps to one of that
same finite original family. The inverse original point equivalence supplies
the index, and geometric-kernel conjugation removes the choice of lift. -/
theorem exists_original_boundaryPoint_inertia_map
    (hAll : ∀ x : C, IsClosed ({x} : Set C) → x ∉ Set.range j →
      ∃ P : NeronModelInfra.SchemeHomOver (𝟙 (Spec (.of k))) c,
        P.val (IsLocalRing.closedPoint k) = x)
    (PE : RationalBoundaryPointOfOpen E cE jE) :
    let _ : CategoryTheory.PreGaloisCategory.IsConnected W :=
      constantCover_isConnected k E (j ≫ c)
    let _ : IsIntegral (W).left := isIntegral_left_of_isConnected_finiteEtale W
    let _ : IsNormalIntegral (W).left := isNormalIntegral_left_of_isConnected_finiteEtale W
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    let _ : MulAction (ArithmeticFirstQuotient πE.toMonoidHom.ker)
        (FirstCoverNormalizationPoint (U := (W).left) jE Ω πE) :=
      firstCoverNormalizationPointAction (U := (W).left) jE Ω πE
    let φ := constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
    let ι := (arithmeticPreimage (arithmeticFirstProjection π) G).toSubgroup.subtype.comp
      φ.toMonoidHom
    ∃ P : RationalBoundaryPointOfOpen k c j,
      ((MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker)
          (firstCoverNormalizationPointMk (U := (W).left) jE Ω πE
            (rationalNormalizationLift E Ω cE jE PE.val))) ⊓
          (arithmeticFirstProjection πE).toMonoidHom.ker).map ι =
        rationalFirstCoverInertia k κ Ω c j P.val := by
  let : Fintype k := Fintype.ofFinite k
  let : Fintype E := Fintype.ofFinite E
  intro instConnected instIntegral instNormal instFL instLΩ towerFLΩ instSep πE actionE
    φ ι
  let y := firstCoverNormalizationPointMk (U := (W).left) jE Ω πE
    (rationalNormalizationLift E Ω cE jE PE.val)
  let eX : FirstCoverNormalizationPoint j Ω π ≃
      FirstCoverNormalizationPoint (U := (W).left) jE Ω πE :=
    constantCoverFirstNormalizationPointEquiv k κ Ω c j E G hfix a ha
  let x := eX.symm y
  have hxy : eX x = y := eX.apply_symm_apply y
  have hy : firstCoverNormalizationBase (U := (W).left) jE Ω πE y =
      PE.val.val (IsLocalRing.closedPoint E) := rationalNormalizationLift_base E Ω cE jE PE.val
  have hyclosed : IsClosed ({firstCoverNormalizationBase (U := (W).left) jE Ω πE y} :
      Set (constantBaseChangeCompactification k E c)) := by
    rw [hy]
    exact rationalPoint_center_isClosed E cE PE.val
  have hxclosed : IsClosed ({firstCoverNormalizationBase j Ω π x} : Set C) := by
    have hclosedE : IsClosed
        ({firstCoverNormalizationBase (U := (W).left) jE Ω πE (eX x)} :
          Set (constantBaseChangeCompactification k E c)) :=
      (congrArg (fun q : FirstCoverNormalizationPoint (U := (W).left) jE Ω πE =>
        IsClosed ({firstCoverNormalizationBase (U := (W).left) jE Ω πE q} :
          Set (constantBaseChangeCompactification k E c))) hxy).mpr hyclosed
    exact (constantCoverFirstNormalizationPointEquiv_closed_iff
      k κ Ω c j E G hfix a ha x).mpr hclosedE
  have hxboundary : firstCoverNormalizationBase j Ω π x ∉ Set.range j := by
    intro h
    have hE := (constantCoverFirstNormalizationPointEquiv_interior_iff
      k κ Ω c j E G hfix a ha x).mp h
    have hyInterior : firstCoverNormalizationBase (U := (W).left) jE Ω πE y ∈
        Set.range jE :=
      (congrArg (fun q : FirstCoverNormalizationPoint (U := (W).left) jE Ω πE =>
        firstCoverNormalizationBase (U := (W).left) jE Ω πE q ∈ Set.range jE) hxy).mp hE
    exact PE.property ((congrArg
      (fun q : constantBaseChangeCompactification k E c => q ∈ Set.range jE) hy).mp
        hyInterior)
  obtain ⟨P, hP⟩ := hAll (firstCoverNormalizationBase j Ω π x) hxclosed hxboundary
  have hPboundary : P.val (IsLocalRing.closedPoint k) ∉ Set.range j := by
    rw [hP]
    exact hxboundary
  have hI : rationalFirstCoverInertia k κ Ω c j P =
      (MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker) x) ⊓
        (arithmeticFirstProjection π).toMonoidHom.ker :=
    firstCoverRationalPoint_inertia_eq k κ Ω c j P
      (rationalFirstCoverPoint k κ Ω c j P) x
      (rationalFirstCoverPoint_base k κ Ω c j P) hP.symm
  have hmap := constantCover_point_inertia_map k κ Ω c j E G hfix a ha x
  have htransport := congrArg
    (fun q : FirstCoverNormalizationPoint (U := (W).left) jE Ω πE =>
      ((MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker) q) ⊓
        (arithmeticFirstProjection πE).toMonoidHom.ker).map ι) hxy
  exact ⟨⟨P, hPboundary⟩, htransport.symm.trans (hmap.trans hI.symm)⟩

end AnabelianGeometry.FiniteField.ArithmeticSection
