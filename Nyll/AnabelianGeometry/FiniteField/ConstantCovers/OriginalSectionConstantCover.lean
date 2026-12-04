/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionTransport
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverGeometricity
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.OpenConstantFieldCriterion
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPointDecomposition

/-!
# Original geometric sections and their actual finite constant covers

The affine-prime definition of geometricity is equivalent to fixedness of
one actual normalization point under representatives through the original
generic Galois map. This identifies geometricity before and after restriction
to the actual finite constant cover, retaining the original section image.
-/

@[expose] public section

universe uGeom uField₁ uField₂

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale TopologicalSpace
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open NeronModelInfra SchemeTheory

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe v w

/-- Changing the arithmetic quotient by its given marked isomorphism retains
the same normalization point and the image of its original decomposition group. -/
theorem isGeometric_transport_iff
    {X U : Scheme.{uGeom}} [IsIntegral X] [IsIntegral U]
    (j : U ⟶ X) [IsOpenImmersion j]
    (Ω : Type uGeom) [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    {P Q Γ : Type*} [Group P] [Group Q] [Group Γ]
    [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace Γ]
    {π : P →ₜ* Γ} {π' : Q →ₜ* Γ} {G : OpenSubgroup Γ}
    (e : P ≃ₜ* Q) (he : ∀ x, π' (e x) = π x)
    (s : ArithmeticSection π G)
    (ρ : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ* P) :
    (s.transport e he).IsGeometric j Ω
        ((ContinuousMonoidHom.toContinuousMonoidHom e).comp ρ) ↔
      s.IsGeometric j Ω ρ := by
  unfold IsGeometric
  apply exists_congr
  intro z
  apply and_congr_right
  intro _hz
  apply exists_congr
  intro V
  apply exists_congr
  intro hV
  apply exists_congr
  intro hne
  let : Nonempty V := hne
  let : Algebra Γ(X, V) U.functionField :=
    j.functionFieldAlgebraOfIsOpenImmersionAffine V
  have : IsFractionRing Γ(X, V) U.functionField :=
    j.functionField_isFractionRing_of_isOpenImmersionAffine V hV
  let : Algebra X.functionField Ω :=
    ((algebraMap U.functionField Ω).comp
      j.functionFieldRingEquivOfIsOpenImmersion.toRingHom).toAlgebra
  let := X.affineExtensionAlgebra V Ω
  have : IsScalarTower Γ(X, V) U.functionField Ω :=
    j.functionField_isScalarTower_of_isOpenImmersionAffine V Ω
  apply exists_congr
  intro R
  apply and_congr_right
  intro _hR
  apply and_congr_right
  intro _hRz
  constructor
  · intro hs x hx
    obtain ⟨g, rfl⟩ := hx
    obtain ⟨d, hd⟩ := hs ⟨g, rfl⟩
    exact ⟨d, e.injective hd⟩
  · intro hs x hx
    obtain ⟨g, rfl⟩ := hx
    obtain ⟨d, hd⟩ := hs ⟨g, rfl⟩
    exact ⟨d, congrArg e hd⟩

section GeometricPoint

variable {X U : Scheme.{uGeom}} [IsIntegral X] [IsIntegral U]
  (j : U ⟶ X) [IsOpenImmersion j]
  (Ω : Type uGeom) [Field Ω] [Algebra U.functionField Ω]
  [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  {P : Type v} {Γ : Type w} [Group P] [Group Γ]
  [TopologicalSpace P] [TopologicalSpace Γ]
  {π : P →ₜ* Γ} {G : OpenSubgroup Γ} (s : ArithmeticSection π G)
  (ρ : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ* P)

/-- The original affine decomposition predicate is equivalent to a single
actual closed normalization point fixed by representatives of the section
through the original field-source Galois map. -/
theorem isGeometric_iff_exists_fixed_normalizationPoint :
    s.IsGeometric j Ω ρ ↔
      ∃ z : (U.genericExtensionMorphism Ω ≫ j).normalization,
        IsClosed {(U.genericExtensionMorphism Ω ≫ j).fromNormalization z} ∧
        ∀ g : P, g ∈ s.hom.toMonoidHom.range →
          ∃ σ : Gal(Ω/U.functionField),
            ρ (fieldSourceAbsoluteGaloisHom U.functionField Ω
              (U.fromSpecStalk (genericPoint U)) σ) = g ∧
            openGenericNormalizationEndomorphism j Ω σ z = z := by
  constructor
  · rintro ⟨z, hclosed, V, hV, hne, Q, -, hQ, hs⟩
    let : Nonempty V := hne
    let : Algebra Γ(X, V) U.functionField :=
      j.functionFieldAlgebraOfIsOpenImmersionAffine V
    have : IsFractionRing Γ(X, V) U.functionField :=
      j.functionField_isFractionRing_of_isOpenImmersionAffine V hV
    let : Algebra X.functionField Ω :=
      ((algebraMap U.functionField Ω).comp
        j.functionFieldRingEquivOfIsOpenImmersion.toRingHom).toAlgebra
    let := X.affineExtensionAlgebra V Ω
    have : IsScalarTower Γ(X, V) U.functionField Ω :=
      j.functionField_isScalarTower_of_isOpenImmersionAffine V Ω
    refine ⟨z, hclosed, ?_⟩
    intro g hg
    obtain ⟨d, hd⟩ := hs hg
    refine ⟨d.val, hd, ?_⟩
    have hf := (openGenericNormalizationChart_fixed_iff_decomposition j Ω V hV Q d.val).mpr
      ⟨d, rfl⟩
    exact Eq.mp (congrArg (fun z' =>
      openGenericNormalizationEndomorphism j Ω d.val z' = z') hQ) hf
  · rintro ⟨z, hclosed, hs⟩
    obtain ⟨V, hV, hzV, -⟩ := exists_isAffineOpen_mem_and_subset
      (X := X) (U := ⊤)
      (x := (U.genericExtensionMorphism Ω ≫ j).fromNormalization z) (by trivial)
    let : Nonempty V := ⟨⟨(U.genericExtensionMorphism Ω ≫ j).fromNormalization z, hzV⟩⟩
    let : Algebra Γ(X, V) U.functionField :=
      j.functionFieldAlgebraOfIsOpenImmersionAffine V
    have : IsFractionRing Γ(X, V) U.functionField :=
      j.functionField_isFractionRing_of_isOpenImmersionAffine V hV
    let : Algebra X.functionField Ω :=
      ((algebraMap U.functionField Ω).comp
        j.functionFieldRingEquivOfIsOpenImmersion.toRingHom).toAlgebra
    let := X.affineExtensionAlgebra V Ω
    have : IsScalarTower Γ(X, V) U.functionField Ω :=
      j.functionField_isScalarTower_of_isOpenImmersionAffine V Ω
    obtain ⟨Q, hQ, -, hQmax⟩ :=
      exists_openGenericNormalizationChart_maximalPoint j Ω V hV z hzV hclosed
    refine ⟨z, hclosed, V, hV, inferInstance, Q, hQmax, hQ, ?_⟩
    intro g hg
    obtain ⟨σ, hσ, hf⟩ := hs g hg
    have hfQ : openGenericNormalizationEndomorphism j Ω σ
        (openGenericNormalizationChart j Ω V hV Q) =
      openGenericNormalizationChart j Ω V hV Q :=
      Eq.mp (congrArg (fun z' =>
        openGenericNormalizationEndomorphism j Ω σ z' = z') hQ.symm) hf
    obtain ⟨d, hd⟩ :=
      (openGenericNormalizationChart_fixed_iff_decomposition j Ω V hV Q σ).mp hfQ
    exact ⟨d, (congrArg (fun τ => ρ (fieldSourceAbsoluteGaloisHom U.functionField Ω
      (U.fromSpecStalk (genericPoint U)) τ)) hd).trans hσ⟩

end GeometricPoint

section ConstantCover

private local instance connectedLeftIntegral
    {U : Scheme.{uGeom}} [IsIntegral U] [IsNormalIntegral U]
    (W : FiniteEtale U) [IsConnected W] : IsIntegral W.left :=
  isIntegral_left_of_isConnected_finiteEtale W

variable (k κ Ω : Type uGeom) [Field k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {X U : Scheme.{uGeom}} [IsIntegral X] [IsNormalIntegral X]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : X ⟶ Spec (.of k)) [GeometricallyConnected c]
  (j : U ⟶ X) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  (E : IntermediateField k κ)
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {P : Type v} [Group P] [TopologicalSpace P]
  {π : P →ₜ* Gal(κ/k)} {G : OpenSubgroup Gal(κ/k)}
  (s : ArithmeticSection π G)
  (ρ : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ* P)
  (hπ : ∀ γ, π (ρ γ) = arithmeticFundamentalGroupHom k κ (j ≫ c)
    (U.genericExtensionMorphism Ω) γ)
  (hfix : E.fixingSubgroup = G.toSubgroup)
  (e : G ≃ₜ* Gal(κ/E))

omit [IsIntegral X] [IsNormalIntegral X] [GeometricallyConnected c] [IsOpenImmersion j] in
include hπ hfix in
private theorem constantCover_genericGalois_lift_of_section_value
    (g : G) (σ : Gal(Ω/U.functionField))
    (hσ : ρ (fieldSourceAbsoluteGaloisHom U.functionField Ω
      (U.fromSpecStalk (genericPoint U)) σ) = s.hom g) :
    let W := (pullback (j ≫ c)).obj (originalConstantFieldCover k E)
    let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    ∃ τ : Gal(Ω/W.left.functionField), τ.restrictScalars U.functionField = σ := by
  have hγ : ρ (absoluteGenericGaloisToFundamentalGroup U Ω σ) = s.hom g :=
    (congrArg ρ (DFunLike.congr_fun
      (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom U Ω) σ)).trans hσ
  have hlabel : arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
      (absoluteGenericGaloisToFundamentalGroup U Ω σ) = g.val :=
    (hπ _).symm.trans ((congrArg π hγ).trans (s.over g))
  have hg : g.val ∈ E.fixingSubgroup :=
    Eq.mp (congrArg (fun H : Subgroup Gal(κ/k) => g.val ∈ H) hfix.symm) g.property
  apply constantCover_genericGalois_lift_of_arithmetic_mem k κ Ω c j E σ
  exact Eq.mp (congrArg (fun a => a ∈ E.fixingSubgroup) hlabel.symm) hg

include hπ hfix in
/-- Restriction to the actual finite constant cover preserves geometricity of
the original section. The hypothesis on `ρE` is precisely its original pointed
inclusion square; no decomposition or geometricity comparison is assumed. -/
theorem isGeometric_iff_constantCover :
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    ∀ ρE : π₁ᵉᵗ(((pullback (j ≫ c)).obj
        (originalConstantFieldCover k E)).left.genericExtensionMorphism Ω) →ₜ*
          arithmeticPreimage π G,
      (∀ γ, (ρE γ : P) = ρ (pointedFundamentalGroupHom
        ((pullback (j ≫ c)).obj (originalConstantFieldCover k E)).hom
        (((pullback (j ≫ c)).obj
          (originalConstantFieldCover k E)).left.genericExtensionMorphism Ω)
        (U.genericExtensionMorphism Ω)
        (constantCover_genericPoint_comp k κ Ω (j ≫ c) E) γ)) →
      (s.IsGeometric j Ω ρ ↔
        (s.reparametrizedSection e).IsGeometric (constantBaseChangeOpen k E c j) Ω ρE) := by
  intro instLΩ instSep ρE hinclude
  let W := (pullback (j ≫ c)).obj (originalConstantFieldCover k E)
  let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
  have : IsScalarTower U.functionField W.left.functionField Ω :=
    constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
  let f := U.genericExtensionMorphism Ω ≫ j
  let jE := constantBaseChangeOpen k E c j
  let p := W.left.genericExtensionMorphism Ω ≫ jE
  let a := ((pullback c).obj (originalConstantFieldCover k E)).hom
  have hfactor : p ≫ a = f :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun m => W.left.genericExtensionMorphism Ω ≫ m)
        (constantBaseChangeOpen_original k E c j)).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (fun m => m ≫ j) (constantCover_genericPoint_comp k κ Ω (j ≫ c) E))))
  let eN := finiteTargetNormalizationIso f p a hfactor
  have hclosed (z : f.normalization) :
      IsClosed {f.fromNormalization z} ↔ IsClosed {p.fromNormalization (eN.hom z)} :=
    finiteTargetNormalizationIso_closed_base_iff f p a hfactor z
  have hfixed (τ : Gal(Ω/W.left.functionField)) (z : f.normalization) :
      openGenericNormalizationEndomorphism j Ω (τ.restrictScalars U.functionField) z = z ↔
        openGenericNormalizationEndomorphism jE Ω τ (eN.hom z) = eN.hom z :=
    finiteTargetNormalizationIso_fixed_iff f p a hfactor
      (Spec.map (CommRingCat.ofHom τ.toRingHom))
      ((Category.assoc _ _ _).symm.trans
        (congrArg (fun m => m ≫ jE) (genericExtensionMorphism_specMap_algEquiv W.left Ω τ))) z
  have hquot (τ : Gal(Ω/W.left.functionField)) :
      (ρE (fieldSourceAbsoluteGaloisHom W.left.functionField Ω
        (W.left.fromSpecStalk (genericPoint W.left)) τ) : P) =
        ρ (fieldSourceAbsoluteGaloisHom U.functionField Ω
          (U.fromSpecStalk (genericPoint U)) (τ.restrictScalars U.functionField)) :=
    (hinclude _).trans ((congrArg ρ
      (pointedFundamentalGroupHom_fieldSource_eq_absoluteGenericGalois
        (U := U) (V := W.left) W.left.functionField Ω
        W.hom (W.left.fromSpecStalk (genericPoint W.left))
        (constantCover_genericPoint_comp k κ Ω (j ≫ c) E) τ)).trans
      (congrArg ρ (DFunLike.congr_fun
        (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom U Ω)
        (τ.restrictScalars U.functionField))))
  rw [isGeometric_iff_exists_fixed_normalizationPoint,
    isGeometric_iff_exists_fixed_normalizationPoint]
  constructor
  · rintro ⟨z, hz, hs⟩
    refine ⟨eN.hom z, (hclosed z).mp hz, ?_⟩
    rintro _ ⟨g, rfl⟩
    obtain ⟨σ, hσ, hσz⟩ := hs (s.hom (e.symm g.val)) ⟨e.symm g.val, rfl⟩
    obtain ⟨τ, hτ⟩ := constantCover_genericGalois_lift_of_section_value
      k κ Ω c j E s ρ hπ hfix (e.symm g.val) σ hσ
    subst σ
    refine ⟨τ, ?_, (hfixed τ z).mp hσz⟩
    apply Subtype.ext
    exact (hquot τ).trans hσ
  · rintro ⟨zE, hzE, hs⟩
    let z := eN.inv zE
    have hez : eN.hom z = zE := congrArg (fun m => m zE) eN.inv_hom_id
    have hz : IsClosed {p.fromNormalization (eN.hom z)} :=
      Eq.mp (congrArg (fun z' => IsClosed {p.fromNormalization z'}) hez.symm) hzE
    refine ⟨z, (hclosed z).mpr hz, ?_⟩
    rintro _ ⟨g, rfl⟩
    let gE : (⊤ : OpenSubgroup Gal(κ/E)) := ⟨e g, by trivial⟩
    obtain ⟨τ, hτ, hτz⟩ := hs ((s.reparametrizedSection e).hom gE) ⟨gE, rfl⟩
    have hf : openGenericNormalizationEndomorphism jE Ω τ (eN.hom z) = eN.hom z :=
      Eq.mp (congrArg (fun z' =>
        openGenericNormalizationEndomorphism jE Ω τ z' = z') hez.symm) hτz
    refine ⟨τ.restrictScalars U.functionField, ?_, (hfixed τ z).mpr hf⟩
    have heval : ((s.reparametrizedSection e).hom gE : P) = s.hom g :=
      congrArg s.hom (e.symm_apply_apply g)
    exact (hquot τ).symm.trans ((congrArg (fun x : arithmeticPreimage π G => (x : P)) hτ).trans
      heval)

end ConstantCover

end AnabelianGeometry.FiniteField.ArithmeticSection
