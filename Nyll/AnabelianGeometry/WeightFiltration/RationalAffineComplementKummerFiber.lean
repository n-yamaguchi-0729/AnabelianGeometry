/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.RationalAffineComplementCuspRootCoordinates
public import Nyll.AnabelianGeometry.WeightFiltration.RationalKummerAbelianFiber
public import Nyll.AnabelianGeometry.ProjectiveLine.RationalConfigurationArithmeticFirst
public import Nyll.AnabelianGeometry.KummerTheory.MarkedKummerCuspComparison

/-! # The original complement torsor with both marked cusp evaluations -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open EtaleFundamentalGroups.Cohomology AnabelianGeometry.KummerTheory
open AlgebraicCurve.CurveModel.OpenKummer
open ProCGroups.ProC ProCGroups.Abelian
open scoped RatFunc FintypeCatDiscrete

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] Classical.propDecidable MvPolynomial.gradedAlgebra Polynomial.algebra

local instance complementFiberArithmeticChart
    (k : Type) [Field k] (s : Finset (Projectivization k (k × k))) :
    IsOpenImmersion (show (rationalConfigurationOpen s : Scheme) ⟶
      (projectiveLineRatFuncModel k).C from (rationalConfigurationOpen s).ι) :=
  inferInstanceAs (IsOpenImmersion (rationalConfigurationOpen s).ι)

local instance complementFiberGeometricChart
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
    (s : Finset (Projectivization k (k × k))) :
    IsOpenImmersion (show originalFieldGeometricScheme k κ s ⟶
      (projectiveLineRatFuncModel κ).C from rationalConfigurationBaseChangeChart k κ s) :=
  rationalConfigurationBaseChangeChart_isOpenImmersion k κ s

/-- One unchanged finite fiber supplies the geometric character, the unit
root coordinate at zero, and the complement root coordinate at the evaluation
cusp, with actions of the actual first arithmetic quotient. -/
theorem rationalConfiguration_affineComplementKummerFiber
    (k κ : Type) [Field k] [CharZero k] [Field.FG k] [Field κ] [CharZero κ]
    [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (α : Gal(κ/k)) (hα : RationalConfigurationKummerLabel k κ s Ω α)
    (p : ℕ) [Fact p.Prime] (r : ℕ) (m : ℕ+) (hm : (m : ℕ) = p ^ r)
    (a i o c : s) (b d : kˣ)
    (hoa : o ≠ a) (hoi : o ≠ i) (ho : o.val.rep.2 ≠ 0)
    (ho₀ : o.val.rep.1 / o.val.rep.2 = 0)
    (hca : c ≠ a) (hci : c ≠ i) (hc : c.val.rep.2 ≠ 0)
    (hd : (d : k) = 1 - (c.val.rep.1 / c.val.rep.2) / (b : k))
    (u : Pic0.openKummerUnits k (RatFunc k)
      ((projectiveLineRatFuncModel k).openBoundaryPlaces (rationalConfigurationOpen s).ι) m)
    (w : Pic0.openKummerUnits κ (RatFunc κ)
      ((projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s)) m)
    (hunit : (w.val : RatFunc κ) = algebraMap (RatFunc k) (RatFunc κ) (u.val : RatFunc k))
    (hu : (u.val : RatFunc k) = affineComplementCoordinate b)
    (hgeom : ∀ P : Place κ (RatFunc κ),
      P.ord (w.val : RatFunc κ) =
        (if P = (rationalConfigurationBoundaryPlace k κ s a).val then 1 else 0) -
        (if P = (rationalConfigurationBoundaryPlace k κ s i).val then 1 else 0)) :
    let M := projectiveLineRatFuncModel k
    let j := (rationalConfigurationOpen s).ι
    let hn : IsUnit ((m : ℕ) : k) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr m.ne_zero)
    let W := M.openKummerCover (M.openBoundaryPlaces j) m hn u j
      (rationalConfigurationOpen_denseRange k s) (M.place_not_mem_openBoundaryPlaces j)
    let xi := rationalConfigurationArithmeticBasePoint k κ s Ω
    let X := ((fiber xi).obj W : Type)
    let B := rationalConfigurationArithmeticProPAbelianGroup k κ s Ω p
    let F := rationalConfigurationArithmeticProPAbelianMk k κ s Ω p
    let q := rationalConfigurationArithmeticProPAbelianProjection k κ s Ω p
    let D₀ := rationalConfigurationProPAbelianDecomposition k κ s Ω p o
    let D := rationalConfigurationProPAbelianDecomposition k κ s Ω p c
    let xiG := (originalFieldGeometricScheme k κ s).genericExtensionMorphism Ω
    let jG := rationalConfigurationBaseChangeChart k κ s
    let MG := projectiveLineRatFuncModel κ
    let hjG := rationalConfigurationBaseChangeChart_denseRange k κ s
    let hnκ : IsUnit ((m : ℕ) : κ) := by
      simpa only [map_natCast] using hn.map (algebraMap k κ)
    let χ := kummerMonodromyCharacter MG (MG.openBoundaryPlaces jG)
      m w jG hjG (MG.place_not_mem_openBoundaryPlaces jG) hnκ xiG
    ∃ t : Torsor (rootsOfUnity (m : ℕ) κ) X, ∃ act : MulAction B X,
      (let := t; let := act; ∀ (g : B) (ζ : rootsOfUnity (m : ℕ) κ) (x : X),
        g • (ζ • x) = restrictRootsOfUnity (q g).toRingHom (m : ℕ) ζ • (g • x)) ∧
      (let := t; let := act; ∀ (g : Aut (fiber xiG)) (x : X),
        (F (rationalConfigurationGeometricInclusion k κ s Ω g) • x) /ₛ x =
          χ g) ∧
      ∃ S₀ S : X → κˣ,
        (∀ x, S₀ x ^ (m : ℕ) = 1) ∧
        (∀ x, S x ^ (m : ℕ) = Units.map (algebraMap k κ).toMonoidHom d) ∧
        (let := t; ∀ (ζ : rootsOfUnity (m : ℕ) κ) (x : X),
          S₀ (ζ • x) = (galoisRootRelabelling (m : ℕ) α ζ).val * S₀ x) ∧
        (let := t; ∀ (ζ : rootsOfUnity (m : ℕ) κ) (x : X),
          S (ζ • x) = (galoisRootRelabelling (m : ℕ) α ζ).val * S x) ∧
        (let := act; ∀ (g : D₀) (x : X), S₀ (g.val • x) = q g.val • S₀ x) ∧
        (let := act; ∀ (g : D) (x : X), S (g.val • x) = q g.val • S x) := by
  intro M j hn W xi X B F q D₀ D xiG jG MG hjG hnκ χ
  obtain ⟨t, hcoord, act, hmk, _hcont, hsemi, hcharacter⟩ :=
    rationalConfiguration_namedKummer_abelianFiber k κ s Ω p r m hm u w hunit
  refine ⟨t, act, hsemi, ?_, ?_⟩
  · intro rootTorsor quotientAction g x
    exact (hcharacter g x).trans (congrArg (fun χ₀ => χ₀ g)
      (h1Character_openKummer MG m hnκ (MG.openBoundaryPlaces jG)
        w jG hjG (MG.place_not_mem_openBoundaryPlaces jG) xiG))
  · let := t
    let := act
    have horders (P : Place κ (RatFunc κ)) :=
      (congrArg P.ord hunit).symm.trans (hgeom P)
    have hone : ((1 : kˣ) : k) = 1 - (o.val.rep.1 / o.val.rep.2) / (b : k) := by
      simp only [ho₀, zero_div, sub_zero, Units.val_one]
    obtain ⟨S₀, hS₀pow, hS₀scale, hS₀act⟩ :=
      rationalConfiguration_affineComplement_cuspRootCoordinate
        k κ s a i b Ω α hα m u hu horders W t o hoa hoi ho 1 hone hcoord
    obtain ⟨S, hSpow, hSscale, hSact⟩ :=
      rationalConfiguration_affineComplement_cuspRootCoordinate
        k κ s a i b Ω α hα m u hu horders W t c hca hci hc d hd hcoord
    refine ⟨S₀, S, fun x => (hS₀pow x).trans (map_one _), hSpow, hS₀scale, hSscale, ?_, ?_⟩
    · exact @cuspRootCoordinate_action_of_map k κ _ B X _ _ _ _ _ inferInstance act
        F.toMonoidHom q.toMonoidHom hmk _ S₀ (fun g x => hS₀act g.val g.property x)
    · exact @cuspRootCoordinate_action_of_map k κ _ B X _ _ _ _ _ inferInstance act
        F.toMonoidHom q.toMonoidHom hmk _ S (fun g x => hSact g.val g.property x)

end AnabelianGeometry.WeightFiltration
