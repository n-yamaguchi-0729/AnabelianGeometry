/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverInteriorSections
public import Nyll.AnabelianGeometry.FiniteField.GenusZeroConstantModel
public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryPlaceCardinality
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.GeometricMixedAbelianization
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveH1Cardinality
public import Mathlib.Data.Nat.Prime.Infinite
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusIso
public import Nyll.AlgebraicCurves.Geometry.AlgEquivFunctionFieldIso
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusFFEqAlgEquiv
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback

/-!
# Hyperbolicity of the original finite constant cover

The specified algebraically closed constant field identifies the geometric
points of the original curve with those of its actual finite constant cover.
The original open is pulled back exactly, so this bijection restricts to the
actual geometric boundary. The genus comparison uses the actual iterated
pullback function fields over that same constant closure. Consequently the
hyperbolic inequality is unchanged, without assuming rational boundary points
or choosing an auxiliary curve model.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve NeronModelInfra

namespace AnabelianGeometry.FiniteField

section ConstantCover

variable (k E κ : Type u) [Field k] [Field E] [Field κ]
  [Algebra k E] [Algebra k κ] [Algebra E κ] [IsScalarTower k E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X U : Scheme.{u}} (c : X ⟶ Spec (.of k)) (j : U ⟶ X)

local notation "b" => (Spec.map (CommRingCat.ofHom (algebraMap k E)))
local notation "a" => Spec.algebraMap E κ
local notation "d" => Spec.algebraMap k κ
local notation "cE" => constantBaseChangeCompactificationStructure k E c
local notation "jE" => constantBaseChangeOpen k E c j
local notation "bX" => Limits.pullback.snd
  (CategoryTheory.Comma.hom (CategoryTheory.MorphismProperty.Comma.toComma
    (originalConstantFieldCover k E))) c

omit [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))] in
/-- The spectrum maps of the original constant-field tower compose literally. -/
theorem constantCoverSpectrum_tower : a ≫ b = d := by
  change Spec.map (CommRingCat.ofHom (algebraMap E κ)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k E)) =
    Spec.map (CommRingCat.ofHom (algebraMap k κ))
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (IsScalarTower.algebraMap_eq k E κ).symm

/-- Original geometric points lift uniquely through the literal finite
constant pullback, retaining the prescribed embedding in `κ`. -/
def constantCoverValuedPointEquiv :
    SchemeHomOver d c ≃ SchemeHomOver a cE where
  toFun p :=
    ⟨Limits.pullback.lift (f := (originalConstantFieldCover k E).hom) (g := c) a p.val
      ((constantCoverSpectrum_tower k E κ).trans p.property.symm),
      Limits.pullback.lift_fst _ _ _⟩
  invFun p := ⟨p.val ≫ bX, by
    have hcomp := Category.assoc p.val bX c
    have hsquare := congrArg
      (fun t : constantBaseChangeCompactification k E c ⟶ Spec (.of k) => p.val ≫ t)
      (Limits.pullback.condition (f := (originalConstantFieldCover k E).hom) (g := c)).symm
    have hbase := congrArg
      (fun t : Spec (.of κ) ⟶ Spec (.of E) => t ≫ (originalConstantFieldCover k E).hom)
      p.property
    exact hcomp.trans (hsquare.trans
      ((Category.assoc p.val cE (originalConstantFieldCover k E).hom).symm.trans
        (hbase.trans (constantCoverSpectrum_tower k E κ))))⟩
  left_inv p := Subtype.ext (Limits.pullback.lift_snd
    (f := (originalConstantFieldCover k E).hom) (g := c) a p.val
    ((constantCoverSpectrum_tower k E κ).trans p.property.symm))
  right_inv p := Subtype.ext
    (Limits.pullback.hom_ext (f := (originalConstantFieldCover k E).hom) (g := c)
      ((Limits.pullback.lift_fst _ _ _).trans p.property.symm)
      (Limits.pullback.lift_snd _ _ _))

/-- The actual geometric-point lift has its original point as projection. -/
theorem constantCoverValuedPointEquiv_projection (p : SchemeHomOver d c) :
    (constantCoverValuedPointEquiv k E κ c p).val ≫ bX = p.val :=
  Limits.pullback.lift_snd (f := (originalConstantFieldCover k E).hom) (g := c) a p.val
    ((constantCoverSpectrum_tower k E κ).trans p.property.symm)

/-- Interior incidence is preserved by the original geometric-point lift. -/
theorem constantCoverValuedPointEquiv_mem_open_iff [IsOpenImmersion j]
    (p : SchemeHomOver d c) :
    (constantCoverValuedPointEquiv k E κ c p).val (IsLocalRing.closedPoint κ) ∈
        Set.range jE ↔ p.val (IsLocalRing.closedPoint κ) ∈ Set.range j := by
  rw [range_constantBaseChangeOpen]
  change ((constantCoverValuedPointEquiv k E κ c p).val ≫ bX)
      (IsLocalRing.closedPoint κ) ∈ Set.range j ↔ _
  rw [constantCoverValuedPointEquiv_projection]

/-- The geometric boundary of the actual constant cover is the same
original boundary with the same geometric residue embeddings. -/
def geometricBoundaryPointConstantCoverEquiv [IsOpenImmersion j] :
    GeometricBoundaryPoint k κ c j ≃ GeometricBoundaryPoint E κ cE jE := by
  let e := constantCoverValuedPointEquiv k E κ c
  refine
    { toFun := fun p => ⟨e p.val, fun h => p.property
        ((constantCoverValuedPointEquiv_mem_open_iff k E κ c j p.val).mp h)⟩
      invFun := fun p => ⟨e.symm p.val, ?_⟩
      left_inv := fun p => Subtype.ext (e.symm_apply_apply p.val)
      right_inv := fun p => Subtype.ext (e.apply_symm_apply p.val) }
  intro h
  apply p.property
  have hmem := (constantCoverValuedPointEquiv_mem_open_iff
    k E κ c j (e.symm p.val)).mpr h
  change (e (e.symm p.val)).val (IsLocalRing.closedPoint κ) ∈ Set.range jE at hmem
  rw [e.apply_symm_apply] at hmem
  exact hmem

/-- In particular, nonrational boundary points contribute the same number
of geometric points before and after this actual constant extension. -/
theorem geometricBoundaryPoint_card_constantCover [IsOpenImmersion j] :
    Nat.card (GeometricBoundaryPoint E κ cE jE) =
      Nat.card (GeometricBoundaryPoint k κ c j) :=
  Nat.card_congr (geometricBoundaryPointConstantCoverEquiv k E κ c j).symm

/-- The actual constant-cover structure map is geometrically integral by base change. -/
local instance constantCoverHyperbolicity_geometricallyIntegral [GeometricallyIntegral c] :
    GeometricallyIntegral (constantBaseChangeCompactificationStructure k E c) :=
  inferInstanceAs (GeometricallyIntegral (Limits.pullback.fst b c))

variable [IsIntegral X] [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] [IsAlgClosed κ]

include κ in
/-- The actual constant-cover genus is computed in the same prescribed
closure as the original genus, using the iterated-pullback isomorphism. -/
theorem constantCover_geometricGenus_eq :
    SmoothProperCurve.geometricGenus E cE = SmoothProperCurve.geometricGenus k c := by
  let cstd := baseChange k c E
  let eC := Limits.pullbackSymmetry b c
  have hCE : SmoothProperCurve.geometricGenus E cE = SmoothProperCurve.geometricGenus E cstd :=
    geometricGenus_eq_of_iso E cE cstd eC
      (Limits.pullbackSymmetry_hom_comp_snd b c)
  let e : Limits.pullback cstd (specMap E κ) ≅ Limits.pullback c (specMap k κ) :=
    Limits.pullbackLeftPullbackSndIso c (specMap k E) (specMap E κ) ≪≫
      Limits.pullback.congrHom rfl (constantCoverSpectrum_tower k E κ)
  have he : e.hom ≫ baseChange k c κ = baseChange E cstd κ := by
    simp only [e, cstd, Iso.trans_hom, Category.assoc, SmoothProperCurve.baseChange,
      Limits.pullback.congrHom_hom, Limits.pullback.map, Limits.pullback.lift_snd,
      Category.comp_id, Limits.pullbackLeftPullbackSndIso_hom_snd]
  let := (baseToFunctionField (baseChange E cstd κ)).toAlgebra
  let := (baseToFunctionField (baseChange k c κ)).toAlgebra
  obtain ⟨φ⟩ := nonempty_algEquiv_functionField_of_iso
    (baseChange E cstd κ) (baseChange k c κ) e he
  exact hCE.trans ((geometricGenus_eq_genusFF_baseChange E cstd κ).trans
    ((genusFF_eq_of_algEquiv φ).trans (geometricGenus_eq_genusFF_baseChange k c κ).symm))

/-- The hyperbolic inequality for the original affine curve remains the
same inequality on the actual finite constant cover. -/
theorem constantCover_hyperbolic_iff [IsOpenImmersion j] :
    (0 < 2 * (SmoothProperCurve.geometricGenus E cE : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint E κ cE jE) : ℤ)) ↔
    (0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c j) : ℤ)) := by
  rw [constantCover_geometricGenus_eq k E κ c,
    geometricBoundaryPoint_card_constantCover k E κ c j]

end ConstantCover

section ConstantFieldIdentification

variable (K₁ K₂ L : Type u) [Field K₁] [Field K₂] [Field L]
  [Algebra K₁ L] [Algebra K₂ L]
  (θ : K₁ ≃+* K₂)
  (hθ : ∀ z, algebraMap K₂ L (θ z) = algebraMap K₁ L z)

include hθ in
/-- Identifying the constant fields through their given embeddings commutes on spectra. -/
theorem constantCoverSpecMap_comp_fieldIdentification :
    Spec.algebraMap K₂ L ≫ Spec.map (CommRingCat.ofHom θ.toRingHom) =
      Spec.algebraMap K₁ L := by
  rw [Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
  congr 1
  ext z
  exact hθ z

include hθ in
/-- Identifying the full constant fields through their original closure
embeddings preserves each actual boundary morphism and its image on the curve. -/
def geometricBoundaryPoint_fieldIdentificationEquiv
    {C V : Scheme.{u}} (d : C ⟶ Spec (.of K₂)) (i : V ⟶ C) :
    GeometricBoundaryPoint K₁ L
        (d ≫ Spec.map (CommRingCat.ofHom θ.toRingHom)) i ≃
      GeometricBoundaryPoint K₂ L d i := by
  let β : Spec (.of K₂) ≅ Spec (.of K₁) := Scheme.Spec.mapIso θ.toCommRingCatIso.op
  have hβ : Spec.algebraMap K₂ L ≫ β.hom = Spec.algebraMap K₁ L :=
    constantCoverSpecMap_comp_fieldIdentification K₁ K₂ L θ hθ
  refine
    { toFun := fun p => ⟨⟨p.val.val, ?_⟩, p.property⟩
      invFun := fun p => ⟨⟨p.val.val, ?_⟩, p.property⟩
      left_inv := fun p => Subtype.ext (Subtype.ext rfl)
      right_inv := fun p => Subtype.ext (Subtype.ext rfl) }
  · apply (cancel_mono β.hom).1
    rw [Category.assoc]
    exact p.val.property.trans hβ.symm
  · change p.val.val ≫ d ≫ β.hom = Spec.algebraMap K₁ L
    rw [← Category.assoc, p.val.property, hβ]

/-- Reidentifying the base field preserves geometric integrality of the actual structure map. -/
local instance constantCoverFieldIdentification_geometricallyIntegral
    {C : Scheme.{u}} (d : C ⟶ Spec (.of K₂)) [GeometricallyIntegral d] :
    GeometricallyIntegral (d ≫ Spec.map (CommRingCat.ofHom θ.toRingHom)) := by
  let β : Spec (.of K₂) ≅ Spec (.of K₁) := Scheme.Spec.mapIso θ.toCommRingCatIso.op
  have : MorphismProperty.RespectsIso
      (@GeometricallyIntegral : MorphismProperty Scheme) := by
    rw [GeometricallyIntegral.eq_geometrically, geometrically_eq_universally]
    exact MorphismProperty.universally_respectsIso _
  exact (MorphismProperty.cancel_right_of_respectsIso
    (@GeometricallyIntegral : MorphismProperty Scheme) d β.hom).mpr inferInstance

include hθ in
/-- Reidentifying a curve's constants inside the same algebraic closure
preserves its geometric genus. The comparison uses the two literal pullbacks
of the unchanged proper scheme. -/
theorem geometricGenus_fieldIdentification [IsAlgClosed L]
    {C : Scheme.{u}} [IsIntegral C] (d : C ⟶ Spec (.of K₂))
    [IsProper d] [SmoothOfRelativeDimension 1 d] [GeometricallyIntegral d] :
    SmoothProperCurve.geometricGenus K₁ (d ≫ Spec.map (CommRingCat.ofHom θ.toRingHom)) =
      SmoothProperCurve.geometricGenus K₂ d := by
  let β : Spec (.of K₂) ≅ Spec (.of K₁) := Scheme.Spec.mapIso θ.toCommRingCatIso.op
  let d₁ := d ≫ β.hom
  let b₁ := Spec.algebraMap K₁ L
  let b₂ := Spec.algebraMap K₂ L
  have hβ : b₂ ≫ β.hom = b₁ := constantCoverSpecMap_comp_fieldIdentification K₁ K₂ L θ hθ
  let : IsProper d₁ := inferInstance
  let : SmoothOfRelativeDimension 1 d₁ := smoothOfRelativeDimension_comp 1 0 d β.hom
  have : GeometricallyIntegral d₁ :=
    inferInstanceAs (GeometricallyIntegral (d ≫ Spec.map (CommRingCat.ofHom θ.toRingHom)))
  let I : Limits.pullback d₁ b₁ ≅ Limits.pullback d b₂ :=
    { hom := Limits.pullback.lift (Limits.pullback.fst d₁ b₁)
        (Limits.pullback.snd d₁ b₁) (by
          apply (cancel_mono β.hom).1
          rw [Category.assoc, Category.assoc, hβ]
          exact Limits.pullback.condition)
      inv := Limits.pullback.lift (Limits.pullback.fst d b₂)
        (Limits.pullback.snd d b₂) (by
          change Limits.pullback.fst d b₂ ≫ d ≫ β.hom = _
          rw [← Category.assoc, Limits.pullback.condition, Category.assoc, hβ])
      hom_inv_id := by
        apply Limits.pullback.hom_ext
        · simp only [Category.assoc, Limits.pullback.lift_fst,
            Category.id_comp]
        · simp only [Category.assoc, Limits.pullback.lift_snd,
            Category.id_comp]
      inv_hom_id := by
        apply Limits.pullback.hom_ext
        · simp only [Category.assoc, Limits.pullback.lift_fst,
            Category.id_comp]
        · simp only [Category.assoc, Limits.pullback.lift_snd,
            Category.id_comp] }
  let : Algebra L (Limits.pullback d₁ (specMap K₁ L)).functionField :=
    (baseToFunctionField (baseChange K₁ d₁ L)).toAlgebra
  let : Algebra L (Limits.pullback d (specMap K₂ L)).functionField :=
    (baseToFunctionField (baseChange K₂ d L)).toAlgebra
  obtain ⟨φ⟩ := nonempty_algEquiv_functionField_of_iso
    (baseChange K₁ d₁ L) (baseChange K₂ d L) I (Limits.pullback.lift_snd _ _ _)
  exact (geometricGenus_eq_genusFF_baseChange K₁ d₁ L).trans
    ((genusFF_eq_of_algEquiv φ).trans (geometricGenus_eq_genusFF_baseChange K₂ d L).symm)

include hθ in
/-- Hyperbolicity is unchanged when both full constant fields are identified
inside their prescribed closure; the open and proper schemes themselves stay fixed. -/
theorem hyperbolic_fieldIdentification_iff [IsAlgClosed L]
    {C V : Scheme.{u}} [IsIntegral C] (d : C ⟶ Spec (.of K₂))
    [IsProper d] [SmoothOfRelativeDimension 1 d] [GeometricallyIntegral d]
    (i : V ⟶ C) :
    (0 < 2 * (SmoothProperCurve.geometricGenus K₁
        (d ≫ Spec.map (CommRingCat.ofHom θ.toRingHom)) : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint K₁ L
        (d ≫ Spec.map (CommRingCat.ofHom θ.toRingHom)) i) : ℤ)) ↔
    (0 < 2 * (SmoothProperCurve.geometricGenus K₂ d : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint K₂ L d i) : ℤ)) := by
  rw [geometricGenus_fieldIdentification K₁ K₂ L θ hθ d,
    Nat.card_congr (geometricBoundaryPoint_fieldIdentificationEquiv K₁ K₂ L θ hθ d i)]

end ConstantFieldIdentification

section MarkedMixedHyperbolicity

/-- The geometric genus is the function-field genus of the literal
coefficient-first geometric pullback, with its original structure map. -/
theorem geometricGenus_eq_genusFF_coefficientPullback
    (K L : Type u) [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    {C : Scheme.{u}} [IsIntegral C] (d : C ⟶ Spec (.of K))
    [IsProper d] [SmoothOfRelativeDimension 1 d] [GeometricallyIntegral d] :
    let Y := Limits.pullback (Spec.algebraMap K L) d
    let dL := Limits.pullback.fst (Spec.algebraMap K L) d
    let _ : IsIntegral Y :=
      GeometricallyIntegral.geometrically_isIntegral (f := d) (Spec.algebraMap K L)
        (Limits.pullback.snd (Spec.algebraMap K L) d) dL
        (CategoryTheory.IsPullback.of_hasPullback (Spec.algebraMap K L) d).flip
    let _ : Algebra L Y.functionField := (baseToFunctionField dL).toAlgebra
    SmoothProperCurve.geometricGenus K d = genusFF L Y.functionField := by
  intro Y dL hI alg
  let J := Limits.pullbackSymmetry (Spec.algebraMap K L) d
  let : Algebra L (Limits.pullback d (specMap K L)).functionField :=
    (baseToFunctionField (baseChange K d L)).toAlgebra
  obtain ⟨φ⟩ := nonempty_algEquiv_functionField_of_iso dL (baseChange K d L) J
    (Limits.pullbackSymmetry_hom_comp_snd (Spec.algebraMap K L) d)
  exact (geometricGenus_eq_genusFF_baseChange K d L).trans (genusFF_eq_of_algEquiv φ).symm

/-- Marked mixed quotients detect hyperbolicity of the original affine
curves in every characteristic. The actual geometric abelianizations and
one invertible finite-coefficient H¹ group recover the exponent 2g+r-1;
no boundary transport, numerical equality or full-group lift is assumed. -/
theorem hyperbolic_iff_of_marked_mixed
    (K L : Type u) [Field K] [Field L] [Algebra K L] [IsAlgClosed L] [IsSepClosure K L]
    {C₁ C₂ V₁ V₂ : Scheme.{u}} [IsIntegral C₁] [IsIntegral C₂]
    [IsIntegral V₁] [IsAffine V₁] [IsIntegral V₂] [IsAffine V₂]
    (d₁ : C₁ ⟶ Spec (.of K)) (d₂ : C₂ ⟶ Spec (.of K))
    [IsProper d₁] [SmoothOfRelativeDimension 1 d₁] [GeometricallyIntegral d₁]
    [IsProper d₂] [SmoothOfRelativeDimension 1 d₂] [GeometricallyIntegral d₂]
    (i₁ : V₁ ⟶ C₁) (i₂ : V₂ ⟶ C₂) [IsOpenImmersion i₁] [IsOpenImmersion i₂]
    [GeometricallyConnected (i₁ ≫ d₁)] [GeometricallyConnected (i₂ ≫ d₂)]
    {Ω₁ Ω₂ : Type u} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    (x₁ : Spec (.of Ω₁) ⟶ V₁) (x₂ : Spec (.of Ω₂) ⟶ V₂)
    (sigma : Set ℕ)
    (e : ProCGroups.Abelian.MixedAbelianProSigma.ArithmeticQuotient sigma
        (arithmeticFundamentalGroupHom K L (i₁ ≫ d₁) x₁).toMonoidHom.ker ≃ₜ*
      ProCGroups.Abelian.MixedAbelianProSigma.ArithmeticQuotient sigma
        (arithmeticFundamentalGroupHom K L (i₂ ≫ d₂) x₂).toMonoidHom.ker)
    (he : ∀ z, ProCGroups.Abelian.MixedAbelianProSigma.arithmeticProjection sigma
        (arithmeticFundamentalGroupHom K L (i₂ ≫ d₂) x₂) (e z) =
      ProCGroups.Abelian.MixedAbelianProSigma.arithmeticProjection sigma
        (arithmeticFundamentalGroupHom K L (i₁ ≫ d₁) x₁) z) :
    (0 < 2 * (SmoothProperCurve.geometricGenus K d₁ : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint K L d₁ i₁) : ℤ)) ↔
    (0 < 2 * (SmoothProperCurve.geometricGenus K d₂ : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint K L d₂ i₂) : ℤ)) := by
  let b := Spec.algebraMap K L
  let Y₁ := Limits.pullback b d₁
  let Y₂ := Limits.pullback b d₂
  let W₁ := Limits.pullback b (i₁ ≫ d₁)
  let W₂ := Limits.pullback b (i₂ ≫ d₂)
  let c₁ := Limits.pullback.fst b d₁
  let c₂ := Limits.pullback.fst b d₂
  let : IsIntegral Y₁ :=
    GeometricallyIntegral.geometrically_isIntegral (f := d₁) b
      (Limits.pullback.snd b d₁) c₁ (CategoryTheory.IsPullback.of_hasPullback b d₁).flip
  let : IsIntegral Y₂ :=
    GeometricallyIntegral.geometrically_isIntegral (f := d₂) b
      (Limits.pullback.snd b d₂) c₂ (CategoryTheory.IsPullback.of_hasPullback b d₂).flip
  have : Surjective (i₁ ≫ d₁) :=
    ⟨fun y => ⟨Nonempty.some inferInstance, Subsingleton.elim _ y⟩⟩
  let : GeometricallyIntegral (i₁ ≫ d₁) :=
    GeometricallyIntegral.comp_of_isOpenImmersion i₁ d₁
  have : Surjective (i₂ ≫ d₂) :=
    ⟨fun y => ⟨Nonempty.some inferInstance, Subsingleton.elim _ y⟩⟩
  let : GeometricallyIntegral (i₂ ≫ d₂) :=
    GeometricallyIntegral.comp_of_isOpenImmersion i₂ d₂
  let : IsIntegral W₁ :=
    GeometricallyIntegral.geometrically_isIntegral (f := i₁ ≫ d₁) b
      (Limits.pullback.snd b (i₁ ≫ d₁)) (Limits.pullback.fst b (i₁ ≫ d₁))
      (CategoryTheory.IsPullback.of_hasPullback b (i₁ ≫ d₁)).flip
  let : IsIntegral W₂ :=
    GeometricallyIntegral.geometrically_isIntegral (f := i₂ ≫ d₂) b
      (Limits.pullback.snd b (i₂ ≫ d₂)) (Limits.pullback.fst b (i₂ ≫ d₂))
      (CategoryTheory.IsPullback.of_hasPullback b (i₂ ≫ d₂)).flip
  let : Algebra L Y₁.functionField := (baseToFunctionField c₁).toAlgebra
  let : Algebra L Y₂.functionField := (baseToFunctionField c₂).toAlgebra
  let M₁ := CurveModel.ofSmoothProperCurve c₁
  let M₂ := CurveModel.ofSmoothProperCurve c₂
  let j₁ : W₁ ⟶ M₁.C := EtaleFundamentalGroups.coefficientModelMap b d₁ i₁
  let j₂ : W₂ ⟶ M₂.C := EtaleFundamentalGroups.coefficientModelMap b d₂ i₂
  have : IsOpenImmersion j₁ := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) (EtaleFundamentalGroups.coefficientBaseChange_isPullback b d₁ i₁).flip
    inferInstance
  have : IsOpenImmersion j₂ := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) (EtaleFundamentalGroups.coefficientBaseChange_isPullback b d₂ i₂).flip
    inferInstance
  let Ωg₁ := SeparableClosure W₁.functionField
  let Ωg₂ := SeparableClosure W₂.functionField
  let : IsSepClosed Ωg₁ := IsSepClosure.sep_closed W₁.functionField
  let : IsSepClosed Ωg₂ := IsSepClosure.sep_closed W₂.functionField
  let y₁ := W₁.genericExtensionMorphism Ωg₁
  let y₂ := W₂.genericExtensionMorphism Ωg₂
  let eAb := ArithmeticIsomorphisms.geometricAbelianizationEquivOfMarkedMixed
    K L (i₁ ≫ d₁) (i₂ ≫ d₂) x₁ x₂ y₁ y₂ sigma e he
  obtain ⟨l, hbound, hprime⟩ := Nat.exists_infinite_primes (ringChar L + 1)
  let n : ℕ+ := ⟨l, hprime.pos⟩
  have hn : IsUnit ((n : ℕ) : L) := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hdvd := (CharP.cast_eq_zero_iff L (ringChar L) l).mp hz
    rcases (Nat.dvd_prime hprime).mp hdvd with hone | heq
    · exact CharP.ringChar_ne_one (R := L) hone
    · exact (Nat.not_succ_le_self l) (heq ▸ hbound)
  have h := GeometricFundamentalGroup.hyperbolic_iff_of_affine_abelianization_equiv
    M₁ M₂ j₁ j₂ y₁ y₂ eAb n hn hprime.two_le
  have hg₁ : SmoothProperCurve.geometricGenus K d₁ = genusFF L Y₁.functionField :=
    geometricGenus_eq_genusFF_coefficientPullback K L d₁
  have hg₂ : SmoothProperCurve.geometricGenus K d₂ = genusFF L Y₂.functionField :=
    geometricGenus_eq_genusFF_coefficientPullback K L d₂
  have hr₁ : Nat.card (GeometricBoundaryPoint K L d₁ i₁) =
      Nat.card (M₁.openBoundaryPlaces j₁) :=
    Nat.card_congr (geometricBoundaryPointEquiv_baseChangeBoundaryPlaces K L d₁ i₁)
  have hr₂ : Nat.card (GeometricBoundaryPoint K L d₂ i₂) =
      Nat.card (M₂.openBoundaryPlaces j₂) :=
    Nat.card_congr (geometricBoundaryPointEquiv_baseChangeBoundaryPlaces K L d₂ i₂)
  rw [hg₁, hg₂, hr₁, hr₂]
  exact h

end MarkedMixedHyperbolicity

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

/-- A cohomological predicate for the specified field extension `κ/k`: one invertible finite
H¹ group of the base change has more elements than its coefficient group. The definition itself
requires neither an algebraically closed extension nor a smooth affine curve. Under `IsAlgClosed κ`
and the smooth, proper, geometrically integral compactification and affine-open hypotheses of
`geometricallyHyperbolicAffine_iff`, it is equivalent to geometric hyperbolicity `2g−2+r>0`. -/
def GeometricallyHyperbolicAffine
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) : Prop :=
  ∃ n : ℕ+, 2 ≤ (n : ℕ) ∧ IsUnit ((n : ℕ) : κ) ∧
    (n : ℕ) < Nat.card (Sheaf.H.{u}
      ((constantSheaf (Limits.pullback (Spec.algebraMap k κ) f).smallEtaleTopology
        AddCommGrpCat.{u}).obj (AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) κ)))) 1)

/-- The intrinsic finite-H¹ criterion is equivalent to the usual genus and
boundary inequality on any actual smooth proper compactification. Thus the
criterion does not depend on a selected compactification or coefficient order. -/
theorem geometricallyHyperbolicAffine_iff
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
    {C X : Scheme.{u}} [IsIntegral C] [IsIntegral X] [IsAffine X]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (j : X ⟶ C) [IsOpenImmersion j] :
    GeometricallyHyperbolicAffine k κ (j ≫ c) ↔
      0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
        (Nat.card (GeometricBoundaryPoint k κ c j) : ℤ) := by
  let b := Spec.algebraMap k κ
  let Cκ := Limits.pullback b c
  let Xκ := Limits.pullback b (j ≫ c)
  let cκ := Limits.pullback.fst b c
  have : IsIntegral Cκ :=
    GeometricallyIntegral.geometrically_isIntegral (f := c) b
      (Limits.pullback.snd b c) cκ (CategoryTheory.IsPullback.of_hasPullback b c).flip
  have : Surjective (j ≫ c) :=
    ⟨fun y => ⟨Nonempty.some inferInstance, Subsingleton.elim _ y⟩⟩
  have : GeometricallyIntegral (j ≫ c) := GeometricallyIntegral.comp_of_isOpenImmersion j c
  have : IsIntegral Xκ :=
    GeometricallyIntegral.geometrically_isIntegral (f := j ≫ c) b
      (Limits.pullback.snd b (j ≫ c)) (Limits.pullback.fst b (j ≫ c))
      (CategoryTheory.IsPullback.of_hasPullback b (j ≫ c)).flip
  let : Algebra κ Cκ.functionField := (baseToFunctionField cκ).toAlgebra
  let Mκ := CurveModel.ofSmoothProperCurve cκ
  let jκ : Xκ ⟶ Mκ.C := EtaleFundamentalGroups.coefficientModelMap b c j
  have : IsOpenImmersion jκ := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) (EtaleFundamentalGroups.coefficientBaseChange_isPullback b c j).flip
    inferInstance
  let Ω := SeparableClosure Xκ.functionField
  have : IsSepClosed Ω := IsSepClosure.sep_closed Xκ.functionField
  let x := Xκ.genericExtensionMorphism Ω
  have hboundary : 0 < Nat.card (Mκ.openBoundaryPlaces jκ) :=
    GeometricFundamentalGroup.openBoundary_card_pos_of_isAffine Mκ jκ
  have hg : SmoothProperCurve.geometricGenus k c = genusFF κ Cκ.functionField :=
    geometricGenus_eq_genusFF_coefficientPullback k κ c
  have hr : Nat.card (GeometricBoundaryPoint k κ c j) = Nat.card (Mκ.openBoundaryPlaces jκ) :=
    Nat.card_congr (geometricBoundaryPointEquiv_baseChangeBoundaryPlaces k κ c j)
  let d := 2 * genusFF κ Cκ.functionField + (Nat.card (Mκ.openBoundaryPlaces jκ) - 1)
  have hd : 1 < d ↔ 0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c j) : ℤ) := by
    rw [hg, hr]
    dsimp only [d]
    omega
  have hcard (n : ℕ+) (hn : IsUnit ((n : ℕ) : κ)) :
      Nat.card (Sheaf.H.{u}
        ((constantSheaf Xκ.smallEtaleTopology AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) κ)))) 1) = (n : ℕ) ^ d :=
    GeometricFundamentalGroup.natCard_finiteH1_eq_pow_genus_boundary_of_isUnit Mκ jκ n hn x
  have hpow (n : ℕ+) (hn : 2 ≤ (n : ℕ)) : (n : ℕ) < (n : ℕ) ^ d ↔ 1 < d := by
    simpa only [pow_one] using
      (Nat.pow_lt_pow_iff_right (show 1 < (n : ℕ) by omega) :
        (n : ℕ) ^ 1 < (n : ℕ) ^ d ↔ 1 < d)
  constructor
  · rintro ⟨n, hn, hunit, hH⟩
    rw [hcard n hunit] at hH
    exact hd.mp ((hpow n hn).mp hH)
  · intro hhyper
    obtain ⟨l, hbound, hprime⟩ := Nat.exists_infinite_primes (ringChar κ + 1)
    let n : ℕ+ := ⟨l, hprime.pos⟩
    have hunit : IsUnit ((n : ℕ) : κ) := by
      apply isUnit_iff_ne_zero.mpr
      intro hz
      have hdiv := (CharP.cast_eq_zero_iff κ (ringChar κ) l).mp hz
      rcases (Nat.dvd_prime hprime).mp hdiv with hone | heq
      · exact CharP.ringChar_ne_one (R := κ) hone
      · exact (Nat.not_succ_le_self l) (heq ▸ hbound)
    refine ⟨n, hprime.two_le, hunit, ?_⟩
    rw [hcard n hunit]
    exact (hpow n hprime.two_le).mpr (hd.mpr hhyper)

end AnabelianGeometry.FiniteField
