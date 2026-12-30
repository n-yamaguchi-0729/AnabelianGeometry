/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.AffineArithmeticFixedPoints
public import Nyll.AnabelianGeometry.FiniteField.DecompositionLiftSeparation
public import Nyll.EtaleFundamentalGroups.Cohomology.OpenCurveArithmeticFilling
public import Nyll.EtaleFundamentalGroups.Inertia.NormalLocalArithmeticDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.NormalLocalArithmeticInertiaKernel
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationActionComparison
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceStalk
public import Nyll.SchemeTheory.LocalGeometry.RationalPointStalk
public import Nyll.AlgebraicCurves.Models.Construction.OfSmoothProperCurve
public import Nyll.AlgebraicCurves.Models.Construction.CurveIsIntegral
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeFunctionField
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Fixed vanishing for an original open point filling

The geometric curve model and the geometric compactification map are
constructed from the original smooth proper curve and its actual base
change. The all-prime affine fixed theorem therefore applies to the
literal arithmetic first quotient of the filled original open curve.

The original filling comparison then proves fixed vanishing modulo the
full inertia of the same local normalization prime. Its rational residue
map supplies a Frobenius element in the original decomposition image,
which identifies the geometric normalizer with the full inertia
intersection. No model, quotient comparison or fixed-vanishing premise
is supplied by the caller.
-/

@[expose] public section
universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AlgebraicGeometry.SmoothProperCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Cohomology EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian SchemeTheory NeronModelInfra
open scoped IsMulCommutative

namespace AnabelianGeometry.FiniteField

attribute [local instance] normalizationInertiaImageAction

variable {k κ : Type u} [Field k] [Fintype k] [Field κ] [Algebra k κ]
  [IsSepClosure k κ] [IsAlgClosure k κ] [IsAlgClosed κ]
  {C X : Scheme.{u}} (c : C ⟶ Spec (.of k))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (i : X ⟶ C) [IsOpenImmersion i]
  [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  [CompactSpace X] [QuasiSeparatedSpace X]
  [QuasiCompact (i ≫ c)] [QuasiSeparated (i ≫ c)]
  [IsSeparated (i ≫ c)] [SmoothOfRelativeDimension 1 (i ≫ c)]

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k κ))
local notation "Y" => (Limits.pullback b (i ≫ c) : Scheme)

variable
  [IsAffine (Limits.pullback (specMap k κ) (i ≫ c) : Scheme.{u})]
  [IsIntegral (Limits.pullback (specMap k κ) (i ≫ c) : Scheme.{u})]
  [IsNormalIntegral (Limits.pullback (specMap k κ) (i ≫ c) : Scheme.{u})]
  [CompactSpace (Limits.pullback (specMap k κ) (i ≫ c) : Scheme.{u})]
  (p : ℕ) [Fact p.Prime] [CharP κ p]
  (K Ω : Type u) [Field K] [Field Ω]
  [Algebra k K] [Algebra k Ω] [Algebra K Ω] [Algebra κ Ω]
  [IsScalarTower k K Ω] [IsScalarTower k κ Ω]
  [IsSepClosure K Ω] [IsSepClosed Ω]

include p

omit [IsLocallyNoetherian X] [IsSeparated (i ≫ c)]
  [SmoothOfRelativeDimension 1 (i ≫ c)] in
/-- The all-prime affine fixed theorem on the original filled open curve.
Its geometric model, geometric open immersion and both projection
identities are constructed from the original compactification. -/
theorem originalAffineArithmeticFirstKernel_frobenius_fixed_eq_one
    (g : Spec (.of K) ⟶ X) [IsDominant g] [IsPreimmersion g]
    (hgbase : g ≫ (i ≫ c) = ξ k K) (n : ℕ) (hn : n ≠ 0) :
    let π := arithmeticFundamentalGroupHom k κ (i ≫ c) (ξ K Ω ≫ g)
    ∀ (δ : ArithmeticFirstQuotient π.toMonoidHom.ker),
      arithmeticFirstProjection π δ = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n →
    ∀ a : (arithmeticFirstProjection π).toMonoidHom.ker,
      MulAut.conjNormal δ a = a → a = 1 := by
  let Z := pullback c (specMap k κ)
  let cκ := baseChange k c κ
  have : IsIntegral Z := isIntegral_pullback_Spec_field b
  let F := Z.functionField
  let : Algebra κ F := (baseToFunctionField cκ).toAlgebra
  have : IsCurveOver κ F :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one cκ
      (RingEquiv.refl _) (fun _ => rfl)
  have : Algebra.EssFiniteType κ F := essFiniteType_functionField cκ
  let M : CurveModel κ F := CurveModel.ofSmoothProperCurve cκ
  let eC : M.C ≅ pullback c (specMap k κ) := Iso.refl Z
  have heC : eC.hom ≫ pullback.snd c (specMap k κ) = M.toBase := Category.id_comp _
  let fκ : Y ⟶ Z := pullback.lift
    (pullback.snd b (i ≫ c) ≫ i) (pullback.fst b (i ≫ c))
    ((Category.assoc _ _ _).trans pullback.condition.symm)
  have hfst : fκ ≫ pullback.fst c b = pullback.snd b (i ≫ c) ≫ i :=
    pullback.lift_fst _ _ _
  have hsnd : fκ ≫ pullback.snd c b = pullback.fst b (i ≫ c) :=
    pullback.lift_snd _ _ _
  have hpull : IsPullback (fκ ≫ pullback.snd c b)
      (pullback.snd b (i ≫ c)) b (i ≫ c) := by
    rw [hsnd]
    exact IsPullback.of_hasPullback b (i ≫ c)
  have hsmall : IsPullback fκ (pullback.snd b (i ≫ c)) (pullback.fst c b) i :=
    hpull.of_right hfst (IsPullback.of_hasPullback c b).flip
  have : IsOpenImmersion fκ := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := (show MorphismProperty Scheme.{u} from IsOpenImmersion)) hsmall.flip
    (inferInstance : IsOpenImmersion i)
  let jκ : Y ⟶ M.C := fκ
  have : IsOpenImmersion jκ := inferInstanceAs (IsOpenImmersion fκ)
  have hjκ : DenseRange jκ :=
    jκ.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace jκ
  have hproj : jκ ≫ eC.hom ≫ pullback.fst c (specMap k κ) =
      pullback.snd b (i ≫ c) ≫ i := by
    change fκ ≫ (𝟙 Z) ≫ pullback.fst c b = _
    rw [Category.id_comp]
    exact hfst
  have hbase : jκ ≫ M.toBase = pullback.fst b (i ≫ c) := hsnd
  have hpoint : (ξ K Ω ≫ g) ≫ (i ≫ c) = ξ k Ω := by
    rw [Category.assoc, hgbase]
    exact fieldGeometricPoint_comp k K Ω
  let x : Spec (.of Ω) ⟶ Y := pullback.lift (ξ κ Ω) (ξ K Ω ≫ g)
    ((fieldGeometricPoint_comp k κ Ω).trans hpoint.symm)
  have hxX : x ≫ pullback.snd b (i ≫ c) = ξ K Ω ≫ g := pullback.lift_snd _ _ _
  have hxκ : x ≫ pullback.fst b (i ≫ c) = ξ κ Ω := pullback.lift_fst _ _ _
  let fixedAt (y : Spec (.of Ω) ⟶ X) : Prop :=
    let πy := arithmeticFundamentalGroupHom k κ (i ≫ c) y
    ∀ δ₁ : ArithmeticFirstQuotient πy.toMonoidHom.ker,
      arithmeticFirstProjection πy δ₁ = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n →
      ∀ z : (arithmeticFirstProjection πy).toMonoidHom.ker,
        MulAut.conjNormal δ₁ z = z → z = 1
  have h : fixedAt (x ≫ pullback.snd b (i ≫ c)) :=
    affineArithmeticFirstKernel_frobenius_fixed_eq_one c i M eC heC jκ hjκ hproj hbase
      x p K g hxX hxκ n hn
  exact (congrArg fixedAt hxX).mp h

variable {U : Scheme.{u}} [IsIntegral U]
  (j : U ⟶ X) [IsOpenImmersion j]
  (P : Spec (.of k) ⟶ X) (hP : P ≫ (i ≫ c) = 𝟙 _)
  (hrange : Set.range j = ({P (IsLocalRing.closedPoint k)} : Set X)ᶜ)
  (g : Spec (.of K) ⟶ U) [IsDominant g] [IsPreimmersion g]
  (hgbase : (g ≫ j) ≫ (i ≫ c) = ξ k K)

include hP hrange hgbase

/-- Positive Frobenius has no nontrivial fixed class in the original first
geometric group modulo the full original inertia image. The theorem is
about the specified original open immersion, not a replacement puncture
model. -/
theorem originalOpenPointFilling_frobenius_fixed_eq_one :
    let : IsDominant (g ≫ j) :=
      ⟨(j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j).comp
        g.denseRange j.continuous⟩
    let v := P (IsLocalRing.closedPoint k)
    let A := X.presheaf.stalk v
    let : Algebra k A := stalkAlgebra (i ≫ c) v
    let : Algebra A K := genericFieldSourceStalkAlgebra (g ≫ j) v
    let : IsFractionRing A K := genericFieldSourceStalk_isFractionRing (g ≫ j) v
    let : Algebra A Ω := ((algebraMap K Ω).comp (algebraMap A K)).toAlgebra
    let : IsScalarTower A K Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (Q : Ideal (integralClosure A Ω)) [Q.IsMaximal],
      let xi := ξ K Ω ≫ g
      let π := arithmeticFundamentalGroupHom k κ (j ≫ (i ≫ c)) xi
      let I := (Q.inertia Gal(Ω/K)).map (fieldSourceAbsoluteGaloisHom K Ω g).toMonoidHom
      let J := (I.map (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom).subgroupOf
        (arithmeticFirstProjection π).toMonoidHom.ker
      ∀ (n : ℕ), n ≠ 0 → ∀ (δ : π₁ᵉᵗ(xi)),
        π δ = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n →
      ∀ a : (arithmeticFirstProjection π).toMonoidHom.ker,
        QuotientGroup.mk' J (MulAut.conjNormal (arithmeticFirstMk π.toMonoidHom.ker δ) a) =
          QuotientGroup.mk' J a → QuotientGroup.mk' J a = 1 := by
  intro compositeDominant v A instkA instAK fraction instAΩ tower Q hQ xi π I J
    n hn δ hδ a ha
  obtain ⟨e, -, he⟩ := exists_singlePointOpenArithmeticFillingEquiv k κ K Ω
    (i ≫ c) P hP j hrange g hgbase Q
  let xiX := xi ≫ j
  let πX := arithmeticFundamentalGroupHom k κ (i ≫ c) xiX
  let f := fundamentalGroupHom j xi
  have hvanish : ∀ δ₁ : ArithmeticFirstQuotient πX.toMonoidHom.ker,
      arithmeticFirstProjection πX δ₁ = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n →
      ∀ z : (arithmeticFirstProjection πX).toMonoidHom.ker,
        MulAut.conjNormal δ₁ z = z → z = 1 := by
    let fixedAt (y : Spec (.of Ω) ⟶ X) : Prop :=
      let πy := arithmeticFundamentalGroupHom k κ (i ≫ c) y
      ∀ δ₁ : ArithmeticFirstQuotient πy.toMonoidHom.ker,
        arithmeticFirstProjection πy δ₁ = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n →
        ∀ z : (arithmeticFirstProjection πy).toMonoidHom.ker,
          MulAut.conjNormal δ₁ z = z → z = 1
    have h : fixedAt (ξ K Ω ≫ (g ≫ j)) :=
      originalAffineArithmeticFirstKernel_frobenius_fixed_eq_one (k := k) (κ := κ)
        c i p K Ω (g ≫ j) hgbase n hn
    have hpoint : xiX = ξ K Ω ≫ (g ≫ j) := Category.assoc _ _ _
    exact (congrArg fixedAt hpoint).mpr h
  have hfδ : πX (f δ) = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n :=
    (arithmeticFundamentalGroupHom_comp k κ j (i ≫ c) xi δ).trans hδ
  have hfixed : MulAut.conjNormal (arithmeticFirstMk πX.toMonoidHom.ker (f δ))
      (e (QuotientGroup.mk' J a)) = e (QuotientGroup.mk' J a) :=
    (he δ a).symm.trans (congrArg e ha)
  have hzero := hvanish (arithmeticFirstMk πX.toMonoidHom.ker (f δ)) hfδ
    (e (QuotientGroup.mk' J a)) hfixed
  exact e.injective (hzero.trans e.map_one.symm)

/-- Every positive Frobenius power has trivial fixed subgroup in the
actual local first-cover quotient by the full decomposition inertia.
The equality with the filling kernel is proved from the original local
residue sequence, and the arithmetic representative is lifted internally. -/
theorem originalOpenPointFilling_inertiaQuotient_frobenius_fixed_eq_one :
    let : IsDominant (g ≫ j) :=
      ⟨(j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j).comp
        g.denseRange j.continuous⟩
    let v := P (IsLocalRing.closedPoint k)
    let A := X.presheaf.stalk v
    let : Algebra k A := stalkAlgebra (i ≫ c) v
    let : Algebra A K := genericFieldSourceStalkAlgebra (g ≫ j) v
    let : IsFractionRing A K := genericFieldSourceStalk_isFractionRing (g ≫ j) v
    let : Algebra A Ω := ((algebraMap K Ω).comp (algebraMap A K)).toAlgebra
    let : IsScalarTower A K Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (Q : Ideal (integralClosure A Ω)) [Q.IsMaximal],
      let xi := ξ K Ω ≫ g
      let π := arithmeticFundamentalGroupHom k κ (j ≫ (i ≫ c)) xi
      let q := fieldSourceAbsoluteGaloisHom K Ω g
      let D₁ := (((arithmeticFirstMk π.toMonoidHom.ker).comp q).toMonoidHom.comp
        (normalizationDecompositionInclusion A K Ω Q)).range
      let A₁ := (arithmeticFirstProjection π).toMonoidHom.ker
      ∀ n : ℕ, n ≠ 0 → ∀ d : D₁,
        arithmeticFirstProjection π d.val = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n →
      ∀ w : A₁ ⧸ D₁.subgroupOf A₁,
        decompositionInertiaQuotientConj A₁ D₁ d w = w → w = 1 := by
  intro compositeDominant v A instkA instAK fraction instAΩ tower Q hQ xi π q D₁ A₁
    n hn d hd w hw
  have : (show Ideal (normalizationCommAlgCat A Ω) from Q).IsMaximal := hQ
  have : IsIntegrallyClosed A := IsNormalIntegral.stalk_isIntegrallyClosed v
  have : IsScalarTower k A K :=
    genericFieldSourceStalk_isScalarTower (g ≫ j) v (i ≫ c) hgbase
  have : IsScalarTower k A Ω := by
    apply IsScalarTower.of_algebraMap_eq'
    rw [IsScalarTower.algebraMap_eq k K Ω, IsScalarTower.algebraMap_eq k A K,
      ← RingHom.comp_assoc]
    rfl
  let r : A →ₐ[k] k := Scheme.rationalPointStalkAlgHom (i ≫ c) P hP
  have hr : RingHom.ker r.toRingHom = IsLocalRing.maximalIdeal A :=
    Scheme.rationalPointStalkAlgHom_ker (i ≫ c) P hP
  have hxi : xi ≫ (j ≫ (i ≫ c)) = ξ k Ω := by
    calc
      _ = ξ K Ω ≫ ((g ≫ j) ≫ (i ≫ c)) := by simp only [xi, Category.assoc]
      _ = ξ K Ω ≫ ξ k K := congrArg (fun h => ξ K Ω ≫ h) hgbase
      _ = ξ k Ω := fieldGeometricPoint_comp k K Ω
  let I := (Q.inertia Gal(Ω/K)).map q.toMonoidHom
  let J := (I.map (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom).subgroupOf A₁
  have hcap : D₁ ⊓ A₁ = I.map (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom := by
    have hnative := normalLocal_arithmetic_quotient_decomposition_inf_ker_eq_inertia
      k A K κ Ω Q r hr (j ≫ (i ≫ c)) g hxi
      (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom
      (arithmeticFirstProjection π).toMonoidHom rfl
    have haction := normalizationCommAlg_inertia_eq_fractionFieldInertia
      (A := A) (F := K) (Ω := Ω) (show Ideal (normalizationCommAlgCat A Ω) from Q)
    exact hnative.trans
      ((congrArg (fun H : Subgroup Gal(Ω/K) =>
        H.map ((arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom.comp q.toMonoidHom))
          haction).trans
        (Subgroup.map_map (Q.inertia Gal(Ω/K))
          (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom q.toMonoidHom).symm)
  have hJ : D₁.subgroupOf A₁ = J := by
    ext a
    change (a : ArithmeticFirstQuotient π.toMonoidHom.ker) ∈ D₁ ↔
      (a : ArithmeticFirstQuotient π.toMonoidHom.ker) ∈
        I.map (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom
    constructor
    · intro ha
      exact hcap ▸ (show (a : ArithmeticFirstQuotient π.toMonoidHom.ker) ∈ D₁ ⊓ A₁
        from ⟨ha, a.property⟩)
    · intro ha
      exact (hcap.symm ▸ ha).1
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (D₁.subgroupOf A₁) w
  obtain ⟨δ, hδ⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel π.toMonoidHom.ker) d.val
  have hlabel : π δ = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n :=
    (congrArg (arithmeticFirstProjection π) hδ).trans hd
  change QuotientGroup.mk' (D₁.subgroupOf A₁) (MulAut.conjNormal d.val a) =
    QuotientGroup.mk' (D₁.subgroupOf A₁) a at hw
  change QuotientGroup.mk' (D₁.subgroupOf A₁) a = 1
  rw [← hδ, hJ] at hw
  rw [hJ]
  exact originalOpenPointFilling_frobenius_fixed_eq_one c i p K Ω j P hP hrange g hgbase
    Q n hn δ hlabel a hw

omit [Fintype k] in
/-- The geometric normalizer of the actual original decomposition image
is exactly its full inertia intersection. Its Frobenius element comes
from the specified rational residue map, and fixed vanishing is supplied
by the original affine point filling. -/
theorem originalOpenPointFilling_geometric_normalizer_eq_inertia [Finite k] :
    let : IsDominant (g ≫ j) :=
      ⟨(j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j).comp
        g.denseRange j.continuous⟩
    let v := P (IsLocalRing.closedPoint k)
    let A := X.presheaf.stalk v
    let : Algebra k A := stalkAlgebra (i ≫ c) v
    let : Algebra A K := genericFieldSourceStalkAlgebra (g ≫ j) v
    let : IsFractionRing A K := genericFieldSourceStalk_isFractionRing (g ≫ j) v
    let : Algebra A Ω := ((algebraMap K Ω).comp (algebraMap A K)).toAlgebra
    let : IsScalarTower A K Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (Q : Ideal (integralClosure A Ω)) [Q.IsMaximal],
      let xi := ξ K Ω ≫ g
      let π := arithmeticFundamentalGroupHom k κ (j ≫ (i ≫ c)) xi
      let q := fieldSourceAbsoluteGaloisHom K Ω g
      let D₁ := (((arithmeticFirstMk π.toMonoidHom.ker).comp q).toMonoidHom.comp
        (normalizationDecompositionInclusion A K Ω Q)).range
      (Subgroup.normalizer D₁).subgroupOf (arithmeticFirstProjection π).toMonoidHom.ker =
        D₁.subgroupOf (arithmeticFirstProjection π).toMonoidHom.ker := by
  let : Fintype k := Fintype.ofFinite k
  intro compositeDominant v A instkA instAK fraction instAΩ tower Q hQ xi π q D₁
  have : (show Ideal (normalizationCommAlgCat A Ω) from Q).IsMaximal := hQ
  have : IsIntegrallyClosed A := IsNormalIntegral.stalk_isIntegrallyClosed v
  have : IsScalarTower k A K :=
    genericFieldSourceStalk_isScalarTower (g ≫ j) v (i ≫ c) hgbase
  have : IsScalarTower k A Ω := by
    apply IsScalarTower.of_algebraMap_eq'
    rw [IsScalarTower.algebraMap_eq k K Ω, IsScalarTower.algebraMap_eq k A K,
      ← RingHom.comp_assoc]
    rfl
  let r : A →ₐ[k] k := Scheme.rationalPointStalkAlgHom (i ≫ c) P hP
  have hr : RingHom.ker r.toRingHom = IsLocalRing.maximalIdeal A :=
    Scheme.rationalPointStalkAlgHom_ker (i ≫ c) P hP
  have hxi : xi ≫ (j ≫ (i ≫ c)) = ξ k Ω := by
    calc
      _ = ξ K Ω ≫ ((g ≫ j) ≫ (i ≫ c)) := by simp only [xi, Category.assoc]
      _ = ξ K Ω ≫ ξ k K := congrArg (fun h => ξ K Ω ≫ h) hgbase
      _ = ξ k Ω := fieldGeometricPoint_comp k K Ω
  let A₁ := (arithmeticFirstProjection π).toMonoidHom.ker
  obtain ⟨δ, hδ, hlabel⟩ :=
    (normalLocal_arithmetic_decomposition_image_data k A K κ Ω Q r hr
      (j ≫ (i ≫ c)) g hxi).2.2 (FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
  let d : D₁ := ⟨arithmeticFirstMk π.toMonoidHom.ker δ, by
    obtain ⟨d₀, hd₀⟩ := hδ
    exact ⟨d₀, congrArg (arithmeticFirstMk π.toMonoidHom.ker) hd₀⟩⟩
  apply normalizer_subgroupOf_eq_inertia_of_no_fixed A₁ D₁ d
  exact originalOpenPointFilling_inertiaQuotient_frobenius_fixed_eq_one
    c i p K Ω j P hP hrange g hgbase Q 1 one_ne_zero d (hlabel.trans (pow_one _).symm)

end AnabelianGeometry.FiniteField
