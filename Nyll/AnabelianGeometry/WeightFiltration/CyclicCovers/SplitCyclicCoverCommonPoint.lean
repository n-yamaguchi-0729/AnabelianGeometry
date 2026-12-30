module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.JacobianVarieties.Kummer.BareRationalNamedKummerRestriction
public import Nyll.EtaleFundamentalGroups.GaloisCovers.EquivariantCoverFieldCommonPoint
public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.SplitNormalizedCyclicCharacterTransport

/-! # Common arithmetic and geometric lifts of the original cyclic cover -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.ProjSpace AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AnabelianGeometry.KummerTheory EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open scoped RatFunc FintypeCatDiscrete

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  rationalConfigurationOriginalFieldAlgebra rationalConfigurationOriginalConstantAlgebra
  rationalConfigurationOriginalFieldExtensionAlgebra

local instance commonCyclicGeometricChart
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
    (s : Finset (Projectivization k (k × k))) :
    IsOpenImmersion (show originalFieldGeometricScheme k κ s ⟶
      (projectiveLineRatFuncModel κ).C from rationalConfigurationBaseChangeChart k κ s) :=
  rationalConfigurationBaseChangeChart_isOpenImmersion k κ s

/-- Move the named Kummer fiber action to the original arithmetic field point. -/
private theorem rationalConfiguration_cyclicCover_equivariantFiber
    (k κ : Type) [Field k] [CharZero k] [Field κ] [CharZero κ] [IsAlgClosed κ]
    [Algebra k κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (n : ℕ+)
    (u : Pic0.openKummerUnits k (RatFunc k)
      ((projectiveLineRatFuncModel k).openBoundaryPlaces (rationalConfigurationOpen s).ι) n)
    (w : Pic0.openKummerUnits κ (RatFunc κ)
      ((projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s)) n)
    (hw : (w.val : RatFunc κ) = algebraMap (RatFunc k) (RatFunc κ) (u.val : RatFunc k)) :
    let X : Scheme := (rationalConfigurationOpen s : Scheme)
    let Y := originalFieldGeometricScheme k κ s
    let b : Y ⟶ X := pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k κ)))
      ((rationalConfigurationOpen s).ι ≫ π k 1)
    let A := rationalConfigurationArithmeticCyclicCover k s n u
    let M := projectiveLineRatFuncModel κ
    let j := rationalConfigurationBaseChangeChart k κ s
    let G := M.openKummerCover (M.openBoundaryPlaces j) n
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.ne_zero)) w j
      (rationalConfigurationBaseChangeChart_denseRange k κ s) (M.place_not_mem_openBoundaryPlaces j)
    let y := Y.genericExtensionMorphism Ω
    ∀ (x : Spec (.of Ω) ⟶ X) (hb : y ≫ b = x),
      ∃ E : (fiber y).obj G ≃ (fiber x).obj A,
        ∀ γ z, E (γ • z) = pointedFundamentalGroupHom b y x hb γ • E z := by
  intro X Y b A M j G y x hb
  obtain ⟨_, E₀, _, hEq, _⟩ :=
    rationalConfiguration_namedKummer_geometricRestriction k κ s Ω n u w hw
  let S := FintypeCat.equivEquivIso.symm ((eqToIso (congrArg fiber hb)).app A)
  let E : (fiber y).obj G ≃ (fiber x).obj A := E₀.trans S
  exact ⟨E, fun γ z => (congrArg S (hEq γ z)).trans
    (pointedFiberEquiv_smul_of_point_eq b y x hb A γ (E₀ z))⟩

/-- The original arithmetic and geometric cyclic equations have a common
pointed cover, with the original field embeddings and the same fiber lifts. -/
theorem rationalConfiguration_cyclicCover_commonPoint
    (k κ : Type) [Field k] [CharZero k] [Field κ] [CharZero κ] [IsAlgClosed κ]
    [Algebra k κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (n : ℕ+)
    (u : Pic0.openKummerUnits k (RatFunc k)
      ((projectiveLineRatFuncModel k).openBoundaryPlaces (rationalConfigurationOpen s).ι) n)
    (w : Pic0.openKummerUnits κ (RatFunc κ)
      ((projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s)) n)
    (hw : (w.val : RatFunc κ) = algebraMap (RatFunc k) (RatFunc κ) (u.val : RatFunc k)) :
    let X : Scheme := (rationalConfigurationOpen s : Scheme)
    let Y := originalFieldGeometricScheme k κ s
    let b : Y ⟶ X := pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k κ)))
      ((rationalConfigurationOpen s).ι ≫ π k 1)
    let : Algebra X.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ s Ω
    let M := projectiveLineRatFuncModel κ
    let j := rationalConfigurationBaseChangeChart k κ s
    let A := rationalConfigurationArithmeticCyclicCover k s n u
    let G := M.openKummerCover (M.openBoundaryPlaces j) n
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.ne_zero)) w j
      (rationalConfigurationBaseChangeChart_denseRange k κ s) (M.place_not_mem_openBoundaryPlaces j)
    let x := X.genericExtensionMorphism Ω
    let y := Y.genericExtensionMorphism Ω
    ∀ (hb : y ≫ b = x) (hA : IsConnected A) (hG : IsConnected G),
      let : IsConnected A := hA
      let : IsConnected G := hG
      ∃ E : (fiber y).obj G ≃ (fiber x).obj A,
        EquivariantPointedCoverFieldSquare b Ω hb A G E := by
  intro X Y b orig M j A G x y hb hA hG connA connG
  let m : Spec (.of κ) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k κ))
  let : Surjective m := ⟨fun z => ⟨IsLocalRing.closedPoint κ, Subsingleton.elim _ z⟩⟩
  let : Surjective b := inferInstanceAs (Surjective (pullback.snd m
    ((rationalConfigurationOpen s).ι ≫ π k 1)))
  exact exists_equivariantPointedCover_fieldSquare_of_exists b Ω hb A G
    (rationalConfiguration_cyclicCover_equivariantFiber k κ s Ω n u w hw x hb)

end AnabelianGeometry.WeightFiltration
