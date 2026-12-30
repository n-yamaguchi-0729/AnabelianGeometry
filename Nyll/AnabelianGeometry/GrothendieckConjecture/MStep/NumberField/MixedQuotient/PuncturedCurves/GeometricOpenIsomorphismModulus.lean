/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FiniteGaloisSplitGeometricBoundary
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FiniteSplitMarkedOpenIsomorphisms
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.OpenCurveIsomorphismModulus
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveAbelianPowerQuotient
public import Nyll.AlgebraicCurves.Models.Construction.LiteralArithmeticCurveModel

/-! # A comparison modulus for the original geometric opens -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups ProCGroups.Abelian

namespace AnabelianGeometry.ArithmeticIsomorphisms

open WeightFiltration

/-- For the literal geometric opens, only finitely many coefficient-linear
isomorphisms must be distinguished by the abelian comparison. -/
theorem finite_geometricOpenCurveIso
    {k K : Type} [Field k] [Field K] [IsAlgClosed K] [CharZero K]
    {C D X Y : Scheme}
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
    (b : Spec (.of K) ⟶ Spec (.of k))
    [Nonempty (pullback b (j ≫ c) : Scheme)] [Nonempty (pullback b (i ≫ d) : Scheme)]
    (hHyper : 2 < 2 * SmoothProperCurve.geometricGenus k c +
      Nat.card ((Set.range (coefficientModelMap b c j))ᶜ : Set ↥(pullback b c : Scheme))) :
    Finite {I : pullback b (j ≫ c) ≅ pullback b (i ≫ d) //
      I.hom ≫ pullback.fst b (i ≫ d) = pullback.fst b (j ≫ c)} := by
  let U := pullback b (j ≫ c)
  let V := pullback b (i ≫ d)
  let Cbar := pullback c b
  let Dbar := pullback d b
  let cbar := pullback.snd c b
  let dbar := pullback.snd d b
  let j' := coefficientModelMap b c j
  let i' := coefficientModelMap b d i
  let jbar := j' ≫ (pullbackSymmetry b c).hom
  let ibar := i' ≫ (pullbackSymmetry b d).hom
  let B₁ := (Set.range jbar)ᶜ
  let B₂ := (Set.range ibar)ᶜ
  have hOS (T W : Scheme) {f : T ⟶ Spec (.of k)} (a : W ⟶ T) [IsOpenImmersion a] :
      IsOpenImmersion (coefficientModelMap b f a) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := (show MorphismProperty Scheme from @IsOpenImmersion))
      (coefficientBaseChange_isPullback b f a).flip (inferInstance : IsOpenImmersion a)
  let : IsOpenImmersion j' := hOS C X j
  let : IsOpenImmersion i' := hOS D Y i
  let : IsOpenImmersion jbar := inferInstanceAs
    (IsOpenImmersion (j' ≫ (pullbackSymmetry b c).hom))
  let : IsOpenImmersion ibar := inferInstanceAs
    (IsOpenImmersion (i' ≫ (pullbackSymmetry b d).hom))
  let : IsIntegral Cbar := isIntegral_pullback_Spec_field b
  let : IsIntegral Dbar := isIntegral_pullback_Spec_field b
  let : IsProper cbar := inferInstanceAs (IsProper (pullback.snd c b))
  let : IsProper dbar := inferInstanceAs (IsProper (pullback.snd d b))
  let : SmoothOfRelativeDimension 1 cbar :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c b))
  let : SmoothOfRelativeDimension 1 dbar :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd d b))
  let : GeometricallyIntegral cbar :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd c b))
  let : GeometricallyIntegral dbar :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd d b))
  obtain ⟨hB₁, _, s, hs, hsPoint⟩ := exists_geometricOpenBoundarySections c j b
    (inferInstance : Nonempty U)
  obtain ⟨hB₂, _, t, ht, htPoint⟩ := exists_geometricOpenBoundarySections d i b
    (inferInstance : Nonempty V)
  let : Finite B₁ := hB₁
  let : Finite B₂ := hB₂
  let : Fintype B₁ := Fintype.ofFinite B₁
  have hSplit {Z T : Scheme} (a : T ⟶ Z)
      (q : ↥((Set.range a)ᶜ : Set Z) → (Spec (.of K) ⟶ Z))
      (hq : ∀ x : ↥((Set.range a)ᶜ : Set Z), q x (IsLocalRing.closedPoint K) = x.val) :
      (Set.range a)ᶜ = ⋃ x, Set.range (q x) := by
    ext z
    constructor
    · intro hz
      exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, ⟨IsLocalRing.closedPoint K, hq ⟨z, hz⟩⟩⟩
    · intro hz
      obtain ⟨x, y, rfl⟩ := Set.mem_iUnion.mp hz
      rw [Subsingleton.elim y (IsLocalRing.closedPoint K), hq]
      exact x.property
  have hPre (x : ↥(pullback b c : Scheme)) : x ∈ (Set.range j')ᶜ ↔
      (pullbackSymmetry b c).hom x ∈ B₁ := by
    apply not_congr
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v, rfl⟩
    · rintro ⟨v, hv⟩
      exact ⟨v, (pullbackSymmetry b c).hom.homeomorph.injective hv⟩
  let e : ↥((Set.range j')ᶜ) ≃ B₁ :=
    (pullbackSymmetry b c).hom.homeomorph.toEquiv.subtypeEquiv hPre
  have hGen : SmoothProperCurve.geometricGenus K cbar =
      SmoothProperCurve.geometricGenus k c := by
    have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
    let : Algebra k K := (Spec.preimage b).hom.toAlgebra
    have hb : specMap k K = b := Spec.map_preimage b
    change SmoothProperCurve.geometricGenus K (pullback.snd c b) = _
    refine (congrArg (fun a : Spec (.of K) ⟶ Spec (.of k) =>
      SmoothProperCurve.geometricGenus K (pullback.snd c a)) hb.symm).trans ?_
    have : IsIntegral (pullback c (specMap k K)) := isIntegral_pullback_Spec_field _
    exact (geometricGenus_eq_nativeFunctionField K (pullback.snd c (specMap k K))).trans
      (geometricGenus_eq_genusFF_baseChange k c K).symm
  have hc₁ : 2 < 2 * SmoothProperCurve.geometricGenus K cbar + Fintype.card B₁ := by
    rw [hGen, ← Nat.card_eq_fintype_card, ← Nat.card_congr e]
    exact hHyper
  have hJ : jbar ≫ cbar = pullback.fst b (j ≫ c) := by
    rw [Category.assoc, pullbackSymmetry_hom_comp_snd]
    exact pullback.lift_fst _ _ _
  have hI : ibar ≫ dbar = pullback.fst b (i ≫ d) := by
    rw [Category.assoc, pullbackSymmetry_hom_comp_snd]
    exact pullback.lift_fst _ _ _
  have hS : Function.Injective (fun a => s a (IsLocalRing.closedPoint K)) := fun a b hab =>
    Subtype.ext ((hsPoint a).symm.trans (hab.trans (hsPoint b)))
  have hT : Function.Injective (fun a => t a (IsLocalRing.closedPoint K)) := fun a b hab =>
    Subtype.ext ((htPoint a).symm.trans (hab.trans (htPoint b)))
  have hFin := finite_splitMarkedOpenCurveIso_of_hyperbolic cbar dbar jbar ibar s t hs ht hS hT
    (hSplit jbar s hsPoint) (hSplit ibar t htPoint) hc₁
  rw [hJ, hI] at hFin
  let : Finite {I : V ≅ U // I.hom ≫ pullback.fst b (j ≫ c) =
      pullback.fst b (i ≫ d)} := hFin
  let flip (F : {I : U ≅ V // I.hom ≫ pullback.fst b (i ≫ d) = pullback.fst b (j ≫ c)}) :
      {I : V ≅ U // I.hom ≫ pullback.fst b (j ≫ c) = pullback.fst b (i ≫ d)} :=
    ⟨F.val.symm, by
      calc
        F.val.inv ≫ pullback.fst b (j ≫ c) =
            F.val.inv ≫ F.val.hom ≫ pullback.fst b (i ≫ d) :=
          congrArg (fun v : U ⟶ Spec (.of K) => F.val.inv ≫ v) F.property.symm
        _ = pullback.fst b (i ≫ d) := Iso.inv_hom_id_assoc _ _⟩
  exact Finite.of_injective flip fun F G h =>
    Subtype.ext (congrArg Iso.symm (congrArg Subtype.val h))


open AlgebraicCurve AnabelianGeometry.GeometricFundamentalGroup in
/-- There is one comparison modulus for the actual geometric isomorphisms of
these opens, and both geometric abelianizations are finite modulo this power. -/
theorem exists_geometricOpenCurveIso_comparisonModulus
    {k K Ω Λ : Type} [Field k] [Field K] [IsAlgClosed K] [CharZero K]
    [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    {C D X Y : Scheme}
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
    (b : Spec (.of K) ⟶ Spec (.of k))
    [IsIntegral (pullback b (j ≫ c))] [IsIntegral (pullback b (i ≫ d))]
    [CompactSpace (pullback b (j ≫ c) : Scheme)] [CompactSpace (pullback b (i ≫ d) : Scheme)]
    (hHyper : 2 < 2 * SmoothProperCurve.geometricGenus k c +
      Nat.card ((Set.range (coefficientModelMap b c j))ᶜ : Set ↥(pullback b c : Scheme)))
    (x : Spec (.of Ω) ⟶ pullback b (j ≫ c)) (y : Spec (.of Λ) ⟶ pullback b (i ≫ d))
    (A : TopologicalAbelianization (Aut (fiber x)) → TopologicalAbelianization (Aut (fiber y)))
    (m : ℕ) (hm : 0 < m) :
    ∃ n : ℕ, 0 < n ∧ m ∣ n ∧ Finite (abelianModPower (Aut (fiber x)) n) ∧
      Finite (abelianModPower (Aut (fiber y)) n) ∧
      ∀ (I : pullback b (j ≫ c) ≅ pullback b (i ≫ d))
        (_hI : I.hom ≫ pullback.fst b (i ≫ d) = pullback.fst b (j ≫ c))
        (t : fiber (x ≫ I.hom) ≅ fiber y),
        let q := QuotientGroup.mk'
          (powMonoidHom (α := TopologicalAbelianization (Aut (fiber y))) n).range
        (∀ a, q (geometricAbelianMap x y I.hom t a) = q (A a)) →
          ∀ a, geometricAbelianMap x y I.hom t a = A a := by
  let U := pullback b (j ≫ c)
  let V := pullback b (i ≫ d)
  let f := pullback.fst b (j ≫ c)
  let g := pullback.fst b (i ≫ d)
  let : Finite {I : U ≅ V // I.hom ≫ g = f} := finite_geometricOpenCurveIso c d j i b hHyper
  obtain ⟨n, hn, hmn, hTest⟩ := exists_curveIso_abelianComparisonModulus f g x y A m hm
  have hMod {P W : Scheme} (e : P ⟶ Spec (.of k)) [IsProper e]
      [SmoothOfRelativeDimension 1 e] [GeometricallyIntegral e]
      (a : W ⟶ P) [IsOpenImmersion a] [IsIntegral (pullback b (a ≫ e))]
      [CompactSpace (pullback b (a ≫ e) : Scheme)]
      {Ξ : Type} [Field Ξ] [IsSepClosed Ξ]
      (z : Spec (.of Ξ) ⟶ pullback b (a ≫ e)) :
      Finite (abelianModPower (Aut (fiber z)) n) := by
    let Pbar := pullback e b
    let ebar := pullback.snd e b
    let : IsIntegral Pbar := isIntegral_pullback_Spec_field b
    let : IsProper ebar := inferInstanceAs (IsProper (pullback.snd e b))
    let : SmoothOfRelativeDimension 1 ebar :=
      inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd e b))
    let : Algebra K Pbar.functionField := (baseToFunctionField ebar).toAlgebra
    let M : CurveModel K Pbar.functionField := literalCurveModel ebar
    let a' := coefficientModelMap b e a
    let : IsOpenImmersion a' :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (P := (show MorphismProperty Scheme from @IsOpenImmersion))
        (coefficientBaseChange_isPullback b e a).flip (inferInstance : IsOpenImmersion a)
    let abar : pullback b (a ≫ e) ⟶ M.C := a' ≫ (pullbackSymmetry b e).hom
    let : IsOpenImmersion abar := inferInstanceAs
      (IsOpenImmersion (a' ≫ (pullbackSymmetry b e).hom))
    exact finite_abelianModPower_of_geometricCurve M abar z n hn
  exact ⟨n, hn, hmn, hMod c j x, hMod d i y, hTest⟩

end AnabelianGeometry.ArithmeticIsomorphisms
