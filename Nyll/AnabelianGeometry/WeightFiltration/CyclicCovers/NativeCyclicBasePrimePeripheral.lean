module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.NativeCyclicGenericBasePrimePeripheral
public import Nyll.EtaleFundamentalGroups.Inertia.PointedFieldChartRestriction
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMetabelianCuspDecomposition
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedInertiaCorrespondence
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitChartDecompositionPrimeComparison
public import Nyll.AlgebraicCurves.Models.Rational.PuncturedProjectiveLineOriginalFields

/-! # Native arithmetic cusp groups at the same translated geometric prime -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve SchemeTheory
open EtaleFundamentalGroups.Inertia AlgebraicGeometry.ProjSpace
open ProCGroups ProCGroups.FiniteStepSolvableQuotients ProCGroups.ProC
open AnabelianGeometry.GeometricFundamentalGroup
open scoped RatFunc Pointwise

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] Polynomial.algebra normalizationCommAlgGaloisAction
  placeBaseAmbientAlgebra placeBaseAmbientTower MvPolynomial.gradedAlgebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  rationalConfigurationOriginalFieldAlgebra rationalConfigurationOriginalConstantAlgebra
  rationalConfigurationOriginalFieldExtensionAlgebra

local instance (priority := 2000) nativeSplitBaseRatFuncSMul
    {R K : Type*} [CommSemiring R] [Field K] [Algebra R (RatFunc K)] :
    SMul R (RatFunc K) :=
  (inferInstance : Algebra R (RatFunc K)).toSMul

private theorem kernel_map_injective_range
    {G P C : Type*} [Group G] [Group P] [Group C]
    (q : P →* C) (e : G ≃* q.ker) :
    let i := q.ker.subtype.comp e.toMonoidHom
    Function.Injective i ∧ i.range = q.ker := by
  intro i
  refine ⟨q.ker.subtype_injective.comp e.injective, ?_⟩
  change ((q.ker).subtype.comp e.toMonoidHom).range = _
  rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr e.surjective,
    ← MonoidHom.range_eq_map, Subgroup.range_subtype]

private theorem rationalConfiguration_nativeArithmeticRetained_label
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (ell : ℕ) [Fact ell.Prime] :
    let X := (rationalConfigurationOpen s : Scheme)
    let : Algebra X.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ s Ω
    let f := (rationalConfigurationOpen s).ι ≫ π k 1
    let x := X.genericExtensionMorphism Ω
    let y := rationalConfigurationArithmeticBasePoint k κ s Ω
    ∀ (hxy : x = y),
    let t := pointedFundamentalGroupHom (𝟙 X) x y ((Category.comp_id x).trans hxy)
    let q := rationalConfigurationArithmeticProjection k κ s Ω
    let m := (arithmeticProPMetabelianMk ell q).toMonoidHom.comp t.toMonoidHom
    let P := arithmeticProPMetabelianProjection ell q
    ∀ a : π₁ᵉᵗ(x), P (m a) = arithmeticFundamentalGroupHom k κ f x a := by
  intro X arithAmbient f x xa hxy t q m P a
  change q (t a) = _
  have ht := arithmeticFundamentalGroupHom_pointed_comp k κ (𝟙 X) f
    x xa ((Category.comp_id x).trans hxy) a
  rw [Category.id_comp] at ht
  exact ht

private theorem rationalConfiguration_nativeArithmeticRetained_inclusion
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (ell : ℕ) [Fact ell.Prime] :
    let X := (rationalConfigurationOpen s : Scheme)
    let Y := originalFieldGeometricScheme k κ s
    let : Algebra X.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ s Ω
    let f := (rationalConfigurationOpen s).ι ≫ π k 1
    let b : Y ⟶ X := Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f
    let x := X.genericExtensionMorphism Ω
    let y := rationalConfigurationArithmeticBasePoint k κ s Ω
    ∀ (hxy : x = y),
    let t := pointedFundamentalGroupHom (𝟙 X) x y ((Category.comp_id x).trans hxy)
    let q := rationalConfigurationArithmeticProjection k κ s Ω
    let m := (arithmeticProPMetabelianMk ell q).toMonoidHom.comp t.toMonoidHom
    let n := (proPMetabelianMk ell (rationalConfigurationGeometricGroup k κ s Ω)).toMonoidHom
    let E := geometricProPMetabelianKernelEquiv k κ X ((rationalConfigurationOpen s).ι ≫ π k 1)
      (Y.genericExtensionMorphism Ω) ell
    let P := arithmeticProPMetabelianProjection ell q
    let i := P.toMonoidHom.ker.subtype.comp E.toMonoidHom
    ∀ a : π₁ᵉᵗ(Y.genericExtensionMorphism Ω),
      m (pointedFundamentalGroupHom b (Y.genericExtensionMorphism Ω) x hxy.symm a) = i (n a) := by
  intro X Y arithAmbient f b x xa hxy t q m n E P i a
  let y := Y.genericExtensionMorphism Ω
  exact (congrArg (arithmeticProPMetabelianMk ell q)
    (pointedFundamentalGroupHom_transport_target_back b y x hxy.symm a)).trans
    (geometricProPMetabelianKernelEquiv_apply_mk k κ X f y ell a).symm

private theorem rationalConfiguration_nativeArithmeticPrime_of_maps
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (p : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s)) :
    let X := (rationalConfigurationOpen s : Scheme)
    let Y := originalFieldGeometricScheme k κ s
    let : Algebra X.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ s Ω
    let hc := rationalConfigurationArithmeticFunctionFieldEquiv k s
    let c : RatFunc k ≃ₐ[k] X.functionField := AlgEquiv.ofCommutes (e := hc) (fun _ => rfl)
    let C := rationalConfigurationGeometricFieldAlgEquiv k κ s
    let V := (rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s p).choose
    let v := Place.congrRingEquiv c.toRingEquiv c.commutes V
    let w := Place.congrRingEquiv C.toRingEquiv C.commutes p.val
    let : IsSepClosure X.functionField Ω :=
      (rationalConfigurationOriginalField_suppliers k κ s Ω).2.2.2.2.1
    let : CharZero Y.functionField := Algebra.charZero_of_charZero (R := κ) (A := Y.functionField)
    let : IsSepClosure Y.functionField Ω := inferInstance
    let x := X.genericExtensionMorphism Ω
    let f := (rationalConfigurationOpen s).ι ≫ π k 1
    ∀ (b : Y ⟶ X) (hb : Y.genericExtensionMorphism Ω ≫ b = x),
    ∀ {G P : Type*} [Group G] [Group P]
      (m : π₁ᵉᵗ(x) →* P) (n : π₁ᵉᵗ(Y.genericExtensionMorphism Ω) →* G)
      (i : G →* P) (π : P →* Gal(κ/k))
      (_hm : ∀ a, π (m a) = arithmeticFundamentalGroupHom k κ f x a)
      (_hi : Function.Injective i) (_hexact : i.range = π.ker)
      (_hinc : ∀ a,
        m (pointedFundamentalGroupHom b (Y.genericExtensionMorphism Ω) x hb a) = i (n a))
      (I : Subgroup G) (_hI : Subgroup.normalizer (I : Set G) = I)
      (R : Ideal (normalizationCommAlgCat w.toValuationSubring Ω)) (_hR : R.IsMaximal)
      (_hGeo : (R.inertia Gal(Ω/Y.functionField)).map
        (n.comp (absoluteGenericGaloisToFundamentalGroup Y Ω)) = I),
      NativeArithmeticPrimePeripheral v w R
        (m.comp (absoluteGenericGaloisToFundamentalGroup X Ω)) (I.map i) := by
  intro X Y arithAmbient hc c C V v w sepX charY sepY x f b hb
    G P groupG groupP m n i π hm hi hexact hinc I hI R hR hGeo
  let : Algebra (RatFunc k) Ω := rationalConfigurationArithmeticAmbientAlgebra k κ s Ω
  let : Algebra (RatFunc κ) Ω := rationalConfigurationGeometricAmbientAlgebra k κ s Ω
  let : Algebra k Ω := rationalConfigurationBaseAmbientAlgebra k κ s Ω
  let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
  let hTower := rationalConfigurationAmbient_scalarTowers k κ s Ω
  let : IsScalarTower (RatFunc κ) Y.functionField Ω := hTower.1
  let : IsScalarTower (RatFunc k) (RatFunc κ) Ω := hTower.2.2.2.1
  let : IsScalarTower k (RatFunc k) Ω := hTower.2.2.2.2.2
  let : IsScalarTower κ (RatFunc κ) Ω := hTower.2.1
  let : IsScalarTower k κ Ω := hTower.2.2.2.2.1
  let : IsScalarTower (RatFunc k) X.functionField Ω :=
    (rationalConfigurationOriginalField_suppliers k κ s Ω).1
  let : IsAlgClosure (RatFunc k) Ω := rationalConfigurationAmbient_isAlgClosure_arithmetic k κ s Ω
  let : IsAlgClosure (RatFunc κ) Ω := rationalConfigurationAmbient_isAlgClosure_geometric k κ s Ω
  let : IsSepClosure (RatFunc k) Ω := inferInstance
  let : IsSepClosure (RatFunc κ) Ω := inferInstance
  let jF := rationalConfigurationArithmeticGenericPoint k s
  let jG := rationalConfigurationGeometricGenericPoint k κ s
  have hx : ξ (RatFunc k) Ω ≫ jF = x :=
    (rationalConfiguration_arithmeticRatFuncChart_point k κ s Ω).trans
      (rationalConfigurationOriginalField_suppliers k κ s Ω).2.2.2.2.2.1
  have hy : ξ (RatFunc κ) Ω ≫ jG = Y.genericExtensionMorphism Ω := by
    exact (Scheme.functionFieldChartPoint_extend Y
      (rationalConfigurationGeometricFunctionFieldEquiv k κ s))
  have hbase : X.genericExtensionMorphism Ω ≫ f = ξ k Ω :=
    (rationalConfigurationOriginalField_suppliers k κ s Ω).2.2.2.2.2.2.1
  let hV := (rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s p).choose_spec
  have hcEq (z : RatFunc k) : c z = algebraMap (RatFunc k) X.functionField z := rfl
  have hCEq (z : RatFunc κ) : C z = algebraMap (RatFunc κ) Y.functionField z := rfl
  exact rationalPlace_nativeModel_retained_peripheral (Ω := Ω) (X := X) (Y := Y)
    c C hcEq hCEq V hV.1 p.val hV.2 b f jF jG hx hy hb hbase
      m n i π hm hi hexact hinc I hI R hR hGeo

/-- The same translated geometric normalization prime on the original
split curve gives the actual native arithmetic prime and retained groups. -/
theorem rationalConfiguration_nativeArithmeticPrime_of_geometric
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (ell : ℕ) [Fact ell.Prime]
    (p : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s)) :
    let X := (rationalConfigurationOpen s : Scheme)
    let Y := originalFieldGeometricScheme k κ s
    let : Algebra X.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ s Ω
    let hc := rationalConfigurationArithmeticFunctionFieldEquiv k s
    let c : RatFunc k ≃ₐ[k] X.functionField := AlgEquiv.ofCommutes (e := hc) (fun _ => rfl)
    let C := rationalConfigurationGeometricFieldAlgEquiv k κ s
    let V := (rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s p).choose
    let v := Place.congrRingEquiv c.toRingEquiv c.commutes V
    let w := Place.congrRingEquiv C.toRingEquiv C.commutes p.val
    let : IsSepClosure X.functionField Ω :=
      (rationalConfigurationOriginalField_suppliers k κ s Ω).2.2.2.2.1
    let : CharZero Y.functionField := Algebra.charZero_of_charZero (R := κ) (A := Y.functionField)
    let : IsSepClosure Y.functionField Ω := inferInstance
    let x := X.genericExtensionMorphism Ω
    let y := rationalConfigurationArithmeticBasePoint k κ s Ω
    ∀ (hxy : x = y),
    let t := pointedFundamentalGroupHom (𝟙 X) x y ((Category.comp_id x).trans hxy)
    let q := rationalConfigurationArithmeticProjection k κ s Ω
    let m := (arithmeticProPMetabelianMk ell q).toMonoidHom.comp t.toMonoidHom
    let n := (proPMetabelianMk ell (rationalConfigurationGeometricGroup k κ s Ω)).toMonoidHom
    let E := geometricProPMetabelianKernelEquiv k κ X ((rationalConfigurationOpen s).ι ≫ π k 1)
      (Y.genericExtensionMorphism Ω) ell
    let P := arithmeticProPMetabelianProjection ell q
    let i := P.toMonoidHom.ker.subtype.comp E.toMonoidHom
    let I := rationalConfigurationMetabelianInertia k κ s Ω ell p
    ∀ (R : Ideal (normalizationCommAlgCat w.toValuationSubring Ω)) (_hR : R.IsMaximal)
      (g : MaxSolvQuot (rationalConfigurationProPGroup k κ s Ω ell) 2)
      (_hGeo : (R.inertia Gal(Ω/Y.functionField)).map
        (n.comp (absoluteGenericGaloisToFundamentalGroup Y Ω)) =
          I.map (MulAut.conj g).toMonoidHom),
      NativeArithmeticPrimePeripheral v w R
        (m.comp (absoluteGenericGaloisToFundamentalGroup X Ω))
        ((I.map (MulAut.conj g).toMonoidHom).map i) := by
  intro X Y arithAmbient hc c C V v w sepX charY sepY x xa hxy t q m n E P i I R hR g hGeo
  have hm := rationalConfiguration_nativeArithmeticRetained_label k κ s Ω ell hxy
  have hinc := rationalConfiguration_nativeArithmeticRetained_inclusion k κ s Ω ell hxy
  let hKernel := kernel_map_injective_range P.toMonoidHom E.toMulEquiv
  have hnorm : Subgroup.normalizer (I : Set _) = I :=
    rationalConfigurationMetabelianInertia_self_normalizing k κ s Ω ell p hs
  have hnorm' : Subgroup.normalizer (I.map (MulAut.conj g).toMonoidHom : Set _) =
      I.map (MulAut.conj g).toMonoidHom := by
    rw [← Subgroup.map_equiv_normalizer_eq, hnorm]
  let f := (rationalConfigurationOpen s).ι ≫ π k 1
  let b : Y ⟶ X := Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f
  have hb : Y.genericExtensionMorphism Ω ≫ b = x := hxy.symm
  have hPrime := rationalConfiguration_nativeArithmeticPrime_of_maps k κ s Ω p b hb
    m n i P.toMonoidHom hm hKernel.1 hKernel.2 hinc
  exact hPrime (I.map (MulAut.conj g).toMonoidHom) hnorm' R hR hGeo

end AnabelianGeometry.WeightFiltration
