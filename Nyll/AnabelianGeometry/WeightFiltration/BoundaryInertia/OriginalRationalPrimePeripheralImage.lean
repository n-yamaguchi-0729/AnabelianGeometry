module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.NativeRationalPrimeNormalizer
public import Nyll.EtaleFundamentalGroups.Inertia.RationalOriginalCuspPrimeContraction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.MatchedFiberArithmeticCoverTransport

/-! # The retained arithmetic groups at the contracted geometric prime -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open SchemeTheory EtaleFundamentalGroups.Inertia
open scoped RatFunc Pointwise

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] normalizationCommAlgGaloisAction Polynomial.algebra

local instance (priority := 2000) originalPrimeRatFuncSMul
    {R K : Type*} [CommSemiring R] [Field K] [Algebra R (RatFunc K)] :
    SMul R (RatFunc K) :=
  (inferInstance : Algebra R (RatFunc K)).toSMul

/-- The actual arithmetic inertia and decomposition at the contraction of
the given same geometric prime are the included inertia and its normalizer. -/
theorem originalRationalPrime_retained_peripheral
    {k κ Ω : Type} [Field k] [Field κ] [Field Ω] [Algebra k κ]
    [Algebra (RatFunc k) Ω] [Algebra (RatFunc κ) Ω]
    [IsScalarTower (RatFunc k) (RatFunc κ) Ω] [IsAlgClosed κ] [IsAlgClosure k κ]
    (V : Place k (RatFunc k)) (hV : V.IsRational) (W : Place κ (RatFunc κ))
    (hord : ∀ x : RatFunc k,
      W.ord (algebraMap (RatFunc k) (RatFunc κ) x) = V.ord x)
    [Algebra V.toValuationSubring Ω] [Algebra W.toValuationSubring Ω]
    [IsScalarTower V.toValuationSubring (RatFunc k) Ω]
    [IsScalarTower W.toValuationSubring (RatFunc κ) Ω]
    [Algebra k Ω] [Algebra κ Ω] [IsScalarTower k κ Ω]
    [IsScalarTower k (RatFunc k) Ω] [IsScalarTower κ (RatFunc κ) Ω]
    [IsSepClosure (RatFunc k) Ω] [IsSepClosure (RatFunc κ) Ω] [IsSepClosure k κ]
    [IsSepClosed Ω]
    (Q : Ideal (normalizationCommAlgCat W.toValuationSubring Ω)) [Q.IsMaximal]
    {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    (b : Y ⟶ X) (f : X ⟶ Spec (.of k))
    (jF : Spec (.of (RatFunc k)) ⟶ X) (jL : Spec (.of (RatFunc κ)) ⟶ Y)
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y)
    (hx : ξ (RatFunc k) Ω ≫ jF = x) (hy : ξ (RatFunc κ) Ω ≫ jL = y) (h : y ≫ b = x)
    (hbase : x ≫ f = ξ k Ω)
    {G P : Type*} [Group G] [Group P]
    (m : π₁ᵉᵗ(x) →* P) (n : π₁ᵉᵗ(y) →* G) (i : G →* P) (π : P →* Gal(κ/k))
    (hm : ∀ a, π (m a) = arithmeticFundamentalGroupHom k κ f x a)
    (hi : Function.Injective i) (hexact : i.range = π.ker)
    (hinc : ∀ a, m (pointedFundamentalGroupHom b y x h a) = i (n a))
    (I : Subgroup G) (hI : Subgroup.normalizer (I : Set G) = I) :
    let e := ratFuncRationalPlaceNormalizationEquiv V hV W hord (Ω := Ω)
    let Qa : Ideal (normalizationCommAlgCat V.toValuationSubring Ω) := Q.comap e.symm.toRingHom
    let tF := pointedFundamentalGroupHom (𝟙 X) (ξ (RatFunc k) Ω ≫ jF) x
      ((Category.comp_id (ξ (RatFunc k) Ω ≫ jF)).trans hx)
    let tL := pointedFundamentalGroupHom (𝟙 Y) (ξ (RatFunc κ) Ω ≫ jL) y
      ((Category.comp_id (ξ (RatFunc κ) Ω ≫ jL)).trans hy)
    let mF := tF.toMonoidHom.comp (fieldSourceAbsoluteGaloisHom (RatFunc k) Ω jF).toMonoidHom
    let mL := tL.toMonoidHom.comp (fieldSourceAbsoluteGaloisHom (RatFunc κ) Ω jL).toMonoidHom
    ((Q.inertia Gal(Ω/RatFunc κ)).map mL).map n = I →
      (Qa.inertia Gal(Ω/RatFunc k)).map (m.comp mF) = I.map i ∧
      (MulAction.stabilizer Gal(Ω/RatFunc k) Qa).map (m.comp mF) =
        Subgroup.normalizer (I.map i : Set P) := by
  intro e Qa tF tL mF mL hGeo
  let j := (pointedFundamentalGroupHom b y x h).toMonoidHom
  have hInertia := ratFunc_rationalPlace_pointedInertia_of_geometric
    V hV W hord Q b jF jL x y hx hy h
  have hj : m.comp j = i.comp n := MonoidHom.ext hinc
  have hMap : (Qa.inertia Gal(Ω/RatFunc k)).map (m.comp mF) = I.map i := by
    rw [← Subgroup.map_map, ← hInertia, Subgroup.map_map, hj, ← Subgroup.map_map, hGeo]
  let : Qa.IsMaximal := (ratFunc_rationalPlace_normalization_inertia_of_geometric
    V hV W hord Q).1
  let : IsScalarTower k V.toValuationSubring Ω := IsScalarTower.of_algebraMap_eq fun a =>
    (IsScalarTower.algebraMap_apply k (RatFunc k) Ω a).trans
      (IsScalarTower.algebraMap_apply V.toValuationSubring (RatFunc k) Ω
        (algebraMap k V.toValuationSubring a)).symm
  let x₀ := ξ (RatFunc k) Ω ≫ jF
  have hbase₀ : x₀ ≫ f = ξ k Ω :=
    (congrArg (fun z => z ≫ f) hx).trans hbase
  have hMark (a : π₁ᵉᵗ(x₀)) : π ((m.comp tF.toMonoidHom) a) =
      arithmeticFundamentalGroupHom k κ f x₀ a := by
    have ht := arithmeticFundamentalGroupHom_pointed_comp k κ
      (𝟙 X) f x₀ x ((Category.comp_id x₀).trans hx) a
    rw [Category.id_comp] at ht
    exact (hm (tF a)).trans ht
  exact ⟨hMap, nativeRationalPrime_decompositionImage_of_markedPoint
    k V.toValuationSubring (RatFunc k) κ Ω f jF hbase₀ Qa
    (V.rationalResidueAlgHom hV) (V.rationalResidueAlgHom_ker hV)
    (m.comp tF.toMonoidHom) π hMark i hi hexact I hI hMap⟩

end AnabelianGeometry.WeightFiltration
