/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverNormalizationPoints
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverInteriorSections
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverHyperbolicity
public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionRestrictionTransport
public import Nyll.AnabelianGeometry.FiniteField.PointSections.FirstCoverSeparatedness
public import Nyll.GaloisCohomology.Topology.FiniteFieldAbelian
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Decomposition descent from the actual finite constant cover

The same first-cover point equivalence identifies the covering decomposition
group with the intersection of the original group and the arithmetic
preimage of the chosen constant subgroup. Separatedness on the actual
hyperbolic constant cover therefore separates the original closed points
even after this restriction. Since the arithmetic Galois group is abelian,
the normalizer of that intersection in the original first quotient is
exactly the original decomposition group.

Consequently preservation of covering decomposition groups by the native
restriction of a given marked first map descends to preservation of the
original decomposition groups. All original closed points are retained,
including boundary points and arbitrary residue degrees.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField

open ArithmeticSection

private local instance geometricallyIntegralConnected
    {K : Type u} [Field K] {X : Scheme.{u}}
    (c : X ⟶ Spec (.of K)) [GeometricallyIntegral c] : GeometricallyConnected c := by
  constructor
  intro L instL v Z fst snd h
  have : IsIntegral Z := GeometricallyIntegral.geometrically_isIntegral v fst snd h
  infer_instance

section NativeStabilizer

variable (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {C U : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : C ⟶ Spec (.of k)) [GeometricallyConnected c]
  (j : U ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  (G : OpenSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (a : G ≃ₜ* Gal(κ/E))
  (ha : ∀ (σ : G) (t : κ), a σ t = (σ : Gal(κ/k)) t)

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
local notation "W" =>
  (CategoryTheory.Functor.obj (pullback (j ≫ c))) (originalConstantFieldCover k E)
local notation "fE" => Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j ≫ c)
local notation "jE" => constantBaseChangeOpen k E c j

omit [IsIntegral C] [IsNormalIntegral C] [GeometricallyConnected c] in
/-- The literal covering stabilizer maps onto the intersection of the
original stabilizer with the original arithmetic constant preimage. -/
theorem constantCoverFirstNormalizationPointEquiv_stabilizer_image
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
    let φ := constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
    let H := arithmeticPreimage (arithmeticFirstProjection π) G
    let ι := H.toSubgroup.subtype.comp φ.toMonoidHom
    let actionE := firstCoverNormalizationPointAction (U := (W).left) jE Ω πE
    (@MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker)
        (FirstCoverNormalizationPoint (U := (W).left) jE Ω πE) inferInstance actionE
        (constantCoverFirstNormalizationPointEquiv k κ Ω c j E G hfix a ha x)).map ι =
      MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker) x ⊓ H.toSubgroup := by
  intro instConnected instIntegral instNormal instFL instLΩ towerFLΩ instSep πE φ H ι actionE
  have hrange : ι.range = H.toSubgroup := by
    ext δ
    constructor
    · rintro ⟨γ, rfl⟩
      exact (φ γ).property
    · intro hδ
      exact ⟨φ.symm ⟨δ, hδ⟩, congrArg Subtype.val (φ.apply_symm_apply ⟨δ, hδ⟩)⟩
  obtain ⟨z, rfl⟩ := Quotient.exists_rep x
  let D := MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
    (firstCoverNormalizationPointMk j Ω π z)
  let stabilizerE : FirstCoverNormalizationPoint (U := (W).left) jE Ω πE →
      Subgroup (ArithmeticFirstQuotient πE.toMonoidHom.ker) :=
    @MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker)
      (FirstCoverNormalizationPoint (U := (W).left) jE Ω πE) inferInstance actionE
  have hpoint := constantCoverFirstNormalizationPointEquiv_mk k κ Ω c j E G hfix a ha z
  have hstab : stabilizerE
      (firstCoverNormalizationPointMk (U := (W).left) jE Ω πE
        ((constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom z)) = D.comap ι :=
    constantCoverFirstNormalizationPoint_stabilizer k κ Ω c j E G hfix a ha z
  have hmap : (D.comap ι).map ι = H.toSubgroup ⊓ D :=
    (Subgroup.map_comap_eq ι D).trans
      (congrArg (fun R : Subgroup (ArithmeticFirstQuotient (π).toMonoidHom.ker) => R ⊓ D)
        hrange)
  exact (congrArg
    (fun w : FirstCoverNormalizationPoint (U := (W).left) jE Ω πE =>
      (stabilizerE w).map ι) hpoint).trans
        ((congrArg (fun R : Subgroup (ArithmeticFirstQuotient πE.toMonoidHom.ker) =>
          R.map ι) hstab).trans (hmap.trans (inf_comm _ _)))

end NativeStabilizer

section RestrictedSeparation

variable (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {C U : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C]
  [IsAffine U] [IsIntegral U] [IsNormalIntegral U]
  (c : C ⟶ Spec (.of k))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (j : U ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (E : IntermediateField k κ) [Finite E] [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  (G : OpenSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (a : G ≃ₜ* Gal(κ/E))
  (ha : ∀ (σ : G) (t : κ), a σ t = (σ : Gal(κ/k)) t)
  (hhyperbolic : 0 < 2 * (geometricGenus k c : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c j) : ℤ))

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
local notation "P" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π))
local notation "H" => arithmeticPreimage (arithmeticFirstProjection π) G

include hfix ha hhyperbolic in
/-- Restricting the original decomposition groups to any actual finite
constant preimage still separates all original closed first-cover points. -/
theorem firstCoverNormalizationPoint_eq_of_constantRestriction_stabilizer_eq
    (x y : FirstCoverNormalizationPoint j Ω π)
    (hx : IsClosed ({firstCoverNormalizationBase j Ω π x} : Set C))
    (hy : IsClosed ({firstCoverNormalizationBase j Ω π y} : Set C))
    (hD : MulAction.stabilizer P x ⊓ (H).toSubgroup =
      MulAction.stabilizer P y ⊓ (H).toSubgroup) : x = y := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  have : IsLocallyNoetherian U := isLocallyNoetherian_of_isOpenImmersion j
  let W := (pullback (j ≫ c)).obj (originalConstantFieldCover k E)
  have : CategoryTheory.PreGaloisCategory.IsConnected W := constantCover_isConnected k E (j ≫ c)
  have : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  have : IsNormalIntegral W.left := isNormalIntegral_left_of_isConnected_finiteEtale W
  let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
  let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
  let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
  let := constantCover_isSepClosure k κ Ω (j ≫ c) E
  let cE := constantBaseChangeCompactificationStructure k E c
  let jE := constantBaseChangeOpen k E c j
  let fE := Limits.pullback.fst (originalConstantFieldCover k E).hom (j ≫ c)
  let πE := arithmeticFundamentalGroupHom E κ fE (W.left.genericExtensionMorphism Ω)
  let actionE : MulAction (ArithmeticFirstQuotient πE.toMonoidHom.ker)
      (FirstCoverNormalizationPoint (U := W.left) jE Ω πE) :=
    firstCoverNormalizationPointAction (U := W.left) jE Ω πE
  let φ := constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
  let ι := (H).toSubgroup.subtype.comp φ.toMonoidHom
  let eX := constantCoverFirstNormalizationPointEquiv k κ Ω c j E G hfix a ha
  have hinj : Function.Injective ι := by
    intro δ ε h
    exact φ.injective (Subtype.ext h)
  have hDcover :
      @MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker)
          (FirstCoverNormalizationPoint (U := W.left) jE Ω πE) inferInstance actionE (eX x) =
        @MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker)
          (FirstCoverNormalizationPoint (U := W.left) jE Ω πE) inferInstance actionE (eX y) := by
    apply Subgroup.map_injective hinj
    exact (constantCoverFirstNormalizationPointEquiv_stabilizer_image
      k κ Ω c j E G hfix a ha x).trans
        (hD.trans (constantCoverFirstNormalizationPointEquiv_stabilizer_image
          k κ Ω c j E G hfix a ha y).symm)
  have : IsAffineHom (show W.left ⟶ U from W.hom) :=
    (show IsFiniteEtale W.hom from W.2).toIsFinite.toIsAffineHom
  have : IsAffine W.left := isAffine_of_isAffineHom (X := W.left) (Y := U) W.hom
  have : SmoothOfRelativeDimension 1 cE := inferInstanceAs
    (SmoothOfRelativeDimension 1 (Limits.pullback.fst (originalConstantFieldCover k E).hom c))
  have : GeometricallyIntegral cE := inferInstanceAs
    (GeometricallyIntegral (Limits.pullback.fst (originalConstantFieldCover k E).hom c))
  have : GeometricallyConnected (jE ≫ cE) := by
    rw [constantBaseChangeOpen_structure]
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      («P» := (show MorphismProperty Scheme from @GeometricallyConnected))
      (IsPullback.of_hasPullback (originalConstantFieldCover k E).hom (j ≫ c)).flip
      (inferInstance : GeometricallyConnected (j ≫ c))
  have hhyperE := (constantCover_hyperbolic_iff k E κ c j).mpr hhyperbolic
  have hxE := (constantCoverFirstNormalizationPointEquiv_closed_iff
    k κ Ω c j E G hfix a ha x).mp hx
  have hyE := (constantCoverFirstNormalizationPointEquiv_closed_iff
    k κ Ω c j E G hfix a ha y).mp hy
  have hsep := firstCoverNormalizationPoint_eq_of_stabilizer_eq E κ Ω cE jE hhyperE
  let separatedAt (q : W.left ⟶ Spec (.of E)) : Prop :=
    let πq := arithmeticFundamentalGroupHom E κ q (W.left.genericExtensionMorphism Ω)
    let _ : MulAction (ArithmeticFirstQuotient πq.toMonoidHom.ker)
        (FirstCoverNormalizationPoint (U := W.left) jE Ω πq) :=
      firstCoverNormalizationPointAction (U := W.left) jE Ω πq
    ∀ u v : FirstCoverNormalizationPoint (U := W.left) jE Ω πq,
      IsClosed ({firstCoverNormalizationBase jE Ω πq u} :
        Set (constantBaseChangeCompactification k E c)) →
      IsClosed ({firstCoverNormalizationBase jE Ω πq v} :
        Set (constantBaseChangeCompactification k E c)) →
      MulAction.stabilizer (ArithmeticFirstQuotient πq.toMonoidHom.ker) u =
        MulAction.stabilizer (ArithmeticFirstQuotient πq.toMonoidHom.ker) v → u = v
  have htyped : separatedAt (jE ≫ cE) := hsep
  have hbase : jE ≫ cE = fE := constantBaseChangeOpen_structure k E c j
  have hsepE : separatedAt fE := (congrArg separatedAt hbase).mp htyped
  exact eX.injective (hsepE (eX x) (eX y) hxE hyE hDcover)

include hfix ha hhyperbolic in
/-- The original full decomposition group is the normalizer, in the
original first quotient, of its restriction to any finite constant cover. -/
theorem firstCoverNormalizationPoint_normalizer_constantRestriction
    (x : FirstCoverNormalizationPoint j Ω π)
    (hx : IsClosed ({firstCoverNormalizationBase j Ω π x} : Set C)) :
    Subgroup.normalizer (MulAction.stabilizer P x ⊓ (H).toSubgroup : Subgroup P) =
      MulAction.stabilizer P x := by
  let D := MulAction.stabilizer P x
  have : (H).toSubgroup.Normal := by
    constructor
    intro δ hδ γ
    change arithmeticFirstProjection π (γ * δ * γ⁻¹) ∈ G
    rw [map_mul, map_mul, map_inv,
      GaloisCohomology.galois_conjugation_eq_of_finite_base k κ]
    exact hδ
  apply le_antisymm
  · intro γ hγ
    change γ • x = x
    have hxγ : IsClosed ({firstCoverNormalizationBase j Ω π (γ • x)} : Set C) := by
      rw [firstCoverNormalizationBase_smul]
      exact hx
    apply firstCoverNormalizationPoint_eq_of_constantRestriction_stabilizer_eq
      k κ Ω c j E G hfix a ha hhyperbolic (γ • x) x hxγ hx
    have hconj := Subgroup.mem_normalizer_iff_map_conj_eq.mp hγ
    rw [Subgroup.map_inf _ _ _ (MulAut.conj γ).injective,
      Subgroup.Normal.map_conj_eq (H).toSubgroup γ] at hconj
    rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj]
    exact hconj
  · intro γ hγ
    exact Subgroup.inf_normalizer_le_normalizer_inf
      ⟨D.le_normalizer hγ,
        Subgroup.le_normalizer_of_normal («H» := (H).toSubgroup) (K := D) hγ⟩

end RestrictedSeparation

section MarkedDescent

variable (k κ Ω₁ Ω₂ : Type u) [Field k] [Finite k] [Field κ] [Field Ω₁] [Field Ω₂]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {C₁ C₂ U₁ U₂ : Scheme.{u}}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral C₂] [IsNormalIntegral C₂]
  [IsAffine U₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]
  [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁] [IsSepClosed Ω₁]
  [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂] [IsSepClosed Ω₂]
  (E : IntermediateField k κ) [Finite E] [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  (G : OpenSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (a : G ≃ₜ* Gal(κ/E))
  (ha : ∀ (σ : G) (t : κ), a σ t = (σ : Gal(κ/k)) t)
  (hhyperbolic₁ : 0 < 2 * (geometricGenus k c₁ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
  (hhyperbolic₂ : 0 < 2 * (geometricGenus k c₂ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))

local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
  (U₁.genericExtensionMorphism Ω₁)
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
  (U₂.genericExtensionMorphism Ω₂)
local notation "P₁" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁))
local notation "P₂" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₂))

include hhyperbolic₁ hhyperbolic₂ in
/-- Preservation of the actual covering decomposition groups by the native
restriction of the same marked first map descends to the original closed
points. The restricted map and both point comparisons are constructed here;
the sole local premise is preservation on that actual constant cover. -/
theorem firstCover_decomposition_map_eq_of_constantCover
    (e : P₁ ≃ₜ* P₂)
    (he : ∀ δ, arithmeticFirstProjection π₂ (e δ) = arithmeticFirstProjection π₁ δ)
    (x : FirstCoverNormalizationPoint j₁ Ω₁ π₁)
    (y : FirstCoverNormalizationPoint j₂ Ω₂ π₂)
    (hx : IsClosed ({firstCoverNormalizationBase j₁ Ω₁ π₁ x} : Set C₁))
    (hy : IsClosed ({firstCoverNormalizationBase j₂ Ω₂ π₂ y} : Set C₂)) :
    let _noethC₁ : IsLocallyNoetherian C₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
    let _noethC₂ : IsLocallyNoetherian C₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
    let _noeth₁ : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
    let _noeth₂ : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
    let W₁ := (pullback (j₁ ≫ c₁)).obj (originalConstantFieldCover k E)
    let W₂ := (pullback (j₂ ≫ c₂)).obj (originalConstantFieldCover k E)
    let _ : CategoryTheory.PreGaloisCategory.IsConnected W₁ :=
      constantCover_isConnected k E (j₁ ≫ c₁)
    let _ : CategoryTheory.PreGaloisCategory.IsConnected W₂ :=
      constantCover_isConnected k E (j₂ ≫ c₂)
    let _ : IsIntegral W₁.left := isIntegral_left_of_isConnected_finiteEtale W₁
    let _ : IsIntegral W₂.left := isIntegral_left_of_isConnected_finiteEtale W₂
    let _ : IsNormalIntegral W₁.left := isNormalIntegral_left_of_isConnected_finiteEtale W₁
    let _ : IsNormalIntegral W₂.left := isNormalIntegral_left_of_isConnected_finiteEtale W₂
    let _algF₁ : Algebra U₁.functionField W₁.left.functionField :=
      finiteEtaleFunctionFieldAlgebra W₁
    let _algF₂ : Algebra U₂.functionField W₂.left.functionField :=
      finiteEtaleFunctionFieldAlgebra W₂
    let _algΩ₁ := constantCoverGenericFieldAlgebra k κ Ω₁ (j₁ ≫ c₁) E
    let _algΩ₂ := constantCoverGenericFieldAlgebra k κ Ω₂ (j₂ ≫ c₂) E
    let _tower₁ := constantCover_genericField_isScalarTower k κ Ω₁ (j₁ ≫ c₁) E
    let _tower₂ := constantCover_genericField_isScalarTower k κ Ω₂ (j₂ ≫ c₂) E
    let _sep₁ := constantCover_isSepClosure k κ Ω₁ (j₁ ≫ c₁) E
    let _sep₂ := constantCover_isSepClosure k κ Ω₂ (j₂ ≫ c₂) E
    let jE₁ := constantBaseChangeOpen k E c₁ j₁
    let jE₂ := constantBaseChangeOpen k E c₂ j₂
    let fE₁ := Limits.pullback.fst (originalConstantFieldCover k E).hom (j₁ ≫ c₁)
    let fE₂ := Limits.pullback.fst (originalConstantFieldCover k E).hom (j₂ ≫ c₂)
    let πE₁ := arithmeticFundamentalGroupHom E κ fE₁ (W₁.left.genericExtensionMorphism Ω₁)
    let πE₂ := arithmeticFundamentalGroupHom E κ fE₂ (W₂.left.genericExtensionMorphism Ω₂)
    let actionE₁ := firstCoverNormalizationPointAction (U := W₁.left) jE₁ Ω₁ πE₁
    let actionE₂ := firstCoverNormalizationPointAction (U := W₂.left) jE₂ Ω₂ πE₂
    let φ₁ := constantCoverGenericFirstQuotientEquiv k κ Ω₁ (j₁ ≫ c₁) E G hfix a ha
    let φ₂ := constantCoverGenericFirstQuotientEquiv k κ Ω₂ (j₂ ≫ c₂) E G hfix a ha
    let eE := φ₁.trans ((arithmeticPreimageEquiv e he G).trans φ₂.symm)
    let xE := constantCoverFirstNormalizationPointEquiv k κ Ω₁ c₁ j₁ E G hfix a ha x
    let yE := constantCoverFirstNormalizationPointEquiv k κ Ω₂ c₂ j₂ E G hfix a ha y
    (@MulAction.stabilizer (ArithmeticFirstQuotient πE₁.toMonoidHom.ker)
      (FirstCoverNormalizationPoint (U := W₁.left) jE₁ Ω₁ πE₁)
      inferInstance actionE₁ xE).map eE.toMonoidHom =
        @MulAction.stabilizer (ArithmeticFirstQuotient πE₂.toMonoidHom.ker)
          (FirstCoverNormalizationPoint (U := W₂.left) jE₂ Ω₂ πE₂)
          inferInstance actionE₂ yE →
      (MulAction.stabilizer P₁ x).map e.toMonoidHom = MulAction.stabilizer P₂ y := by
  intro _noethC₁ _noethC₂ _noeth₁ _noeth₂ W₁ W₂ connected₁ connected₂ integral₁ integral₂
    normal₁ normal₂ _algF₁ _algF₂ _algΩ₁ _algΩ₂ _tower₁ _tower₂ _sep₁ _sep₂
    jE₁ jE₂ fE₁ fE₂ πE₁ πE₂ actionE₁ actionE₂ φ₁ φ₂ eE xE yE hDE
  let H₁ := arithmeticPreimage (arithmeticFirstProjection π₁) G
  let H₂ := arithmeticPreimage (arithmeticFirstProjection π₂) G
  let ι₁ := H₁.toSubgroup.subtype.comp φ₁.toMonoidHom
  let ι₂ := H₂.toSubgroup.subtype.comp φ₂.toMonoidHom
  let D₁ := MulAction.stabilizer P₁ x
  let D₂ := MulAction.stabilizer P₂ y
  let DE₁ := @MulAction.stabilizer (ArithmeticFirstQuotient πE₁.toMonoidHom.ker)
    (FirstCoverNormalizationPoint (U := W₁.left) jE₁ Ω₁ πE₁) inferInstance actionE₁ xE
  let DE₂ := @MulAction.stabilizer (ArithmeticFirstQuotient πE₂.toMonoidHom.ker)
    (FirstCoverNormalizationPoint (U := W₂.left) jE₂ Ω₂ πE₂) inferInstance actionE₂ yE
  have hcomp : ι₂.comp eE.toMonoidHom = e.toMonoidHom.comp ι₁ := by
    ext δ
    change (φ₂ (φ₂.symm (arithmeticPreimageEquiv e he G (φ₁ δ))) : P₂) =
      e (φ₁ δ : P₁)
    rw [φ₂.apply_symm_apply]
    rfl
  have hD₁ : DE₁.map ι₁ = D₁ ⊓ H₁.toSubgroup :=
    constantCoverFirstNormalizationPointEquiv_stabilizer_image
      k κ Ω₁ c₁ j₁ E G hfix a ha x
  have hD₂ : DE₂.map ι₂ = D₂ ⊓ H₂.toSubgroup :=
    constantCoverFirstNormalizationPointEquiv_stabilizer_image
      k κ Ω₂ c₂ j₂ E G hfix a ha y
  have hrestricted : (D₁ ⊓ H₁.toSubgroup).map e.toMonoidHom = D₂ ⊓ H₂.toSubgroup := by
    calc
      (D₁ ⊓ H₁.toSubgroup).map e.toMonoidHom = (DE₁.map ι₁).map e.toMonoidHom :=
        congrArg (fun D : Subgroup P₁ => D.map e.toMonoidHom) hD₁.symm
      _ = DE₁.map (e.toMonoidHom.comp ι₁) := Subgroup.map_map DE₁ e.toMonoidHom ι₁
      _ = DE₁.map (ι₂.comp eE.toMonoidHom) :=
        congrArg (fun f : ArithmeticFirstQuotient πE₁.toMonoidHom.ker →* P₂ =>
          DE₁.map f) hcomp.symm
      _ = (DE₁.map eE.toMonoidHom).map ι₂ :=
        (Subgroup.map_map DE₁ ι₂ eE.toMonoidHom).symm
      _ = DE₂.map ι₂ :=
        congrArg (fun D : Subgroup (ArithmeticFirstQuotient πE₂.toMonoidHom.ker) =>
          D.map ι₂) hDE
      _ = D₂ ⊓ H₂.toSubgroup := hD₂
  have hn₁ := firstCoverNormalizationPoint_normalizer_constantRestriction
    k κ Ω₁ c₁ j₁ E G hfix a ha hhyperbolic₁ x hx
  have hn₂ := firstCoverNormalizationPoint_normalizer_constantRestriction
    k κ Ω₂ c₂ j₂ E G hfix a ha hhyperbolic₂ y hy
  calc
    D₁.map e.toMonoidHom = (Subgroup.normalizer (D₁ ⊓ H₁.toSubgroup : Subgroup P₁)).map
        e.toMonoidHom := congrArg (fun D => D.map e.toMonoidHom) hn₁.symm
    _ = Subgroup.normalizer ((D₁ ⊓ H₁.toSubgroup).map e.toMonoidHom : Subgroup P₂) :=
      Subgroup.map_equiv_normalizer_eq (D₁ ⊓ H₁.toSubgroup) e.toMulEquiv
    _ = Subgroup.normalizer (D₂ ⊓ H₂.toSubgroup : Subgroup P₂) := by rw [hrestricted]
    _ = D₂ := hn₂

end MarkedDescent

end AnabelianGeometry.FiniteField
