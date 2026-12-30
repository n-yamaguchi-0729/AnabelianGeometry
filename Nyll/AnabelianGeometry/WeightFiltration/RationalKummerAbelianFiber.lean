/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticProPAbelianKummerTorsors
public import Nyll.AnabelianGeometry.WeightFiltration.RationalKummerMetabelianFiber
public import Nyll.AnabelianGeometry.WeightFiltration.KummerCohomologyCharacters
public import Nyll.AnabelianGeometry.WeightFiltration.RationalConfigurations.BareRationalArithmeticScalarRoots

/-!
# Named Kummer fibers on the original pro-p abelian arithmetic group

The named fiber descends to the first geometric pro-p quotient. Its
displacement on the same original geometric representatives is precisely
the named Kummer character, independently of the point of the torsor.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AlgebraicGeometry.ProjSpace CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open EtaleFundamentalGroups.Cohomology
open scoped RatFunc FintypeCatDiscrete

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  rationalConfigurationOriginalFieldAlgebra rationalConfigurationOriginalConstantAlgebra
  rationalConfigurationOriginalFieldExtensionAlgebra

local instance (priority := 2000) abelianRootFiberSMulRatFunc
    {A E : Type*} [CommSemiring A] [Field E] [Algebra A (RatFunc E)] :
    SMul A (RatFunc E) := (inferInstance : Algebra A (RatFunc E)).toSMul

local instance abelianRootFiberArithmeticChart
    (k : Type) [Field k] (s : Finset (Projectivization k (k × k))) :
    IsOpenImmersion (show (rationalConfigurationOpen s : Scheme) ⟶
      (projectiveLineRatFuncModel k).C from (rationalConfigurationOpen s).ι) :=
  inferInstanceAs (IsOpenImmersion (rationalConfigurationOpen s).ι)

local instance abelianRootFiberGeometricChart
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
    (s : Finset (Projectivization k (k × k))) :
    IsOpenImmersion (show originalFieldGeometricScheme k κ s ⟶
      (projectiveLineRatFuncModel κ).C from rationalConfigurationBaseChangeChart k κ s) :=
  rationalConfigurationBaseChangeChart_isOpenImmersion k κ s

local instance compactAbelianRootFiberKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (q : P →ₜ* Γ) :
    CompactSpace q.toMonoidHom.ker := by
  have hclosed : IsClosed (q.toMonoidHom.ker : Set P) :=
    isClosed_singleton.preimage q.continuous
  exact hclosed.isClosedEmbedding_subtypeVal.compactSpace

/-- The original named prime-power fibers retain both their actual arithmetic
action on the first quotient and their named character on the geometric group. -/
theorem rationalConfiguration_namedKummer_abelianFiber
    (k κ : Type) [Field k] [CharZero k] [Field κ] [IsAlgClosed κ]
    [Algebra k κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (p : ℕ) [Fact p.Prime] (r : ℕ) (m : ℕ+) (hm : (m : ℕ) = p ^ r)
    (u : Pic0.openKummerUnits k (RatFunc k)
      ((projectiveLineRatFuncModel k).openBoundaryPlaces (rationalConfigurationOpen s).ι) m)
    (w : Pic0.openKummerUnits κ (RatFunc κ)
      ((projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s)) m)
    (hunit : (w.val : RatFunc κ) = algebraMap (RatFunc k) (RatFunc κ) (u.val : RatFunc k)) :
    let : Algebra (rationalConfigurationOpen s : Scheme).functionField Ω :=
      rationalConfigurationOriginalAmbientAlgebra k κ s Ω
    let : Algebra (RatFunc k) Ω := rationalConfigurationArithmeticAmbientAlgebra k κ s Ω
    let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
    let : IsSepClosure (rationalConfigurationOpen s : Scheme).functionField Ω :=
      (rationalConfigurationOriginalField_suppliers k κ s Ω).2.2.2.2.1
    let hn : IsUnit ((m : ℕ) : k) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr m.ne_zero)
    let xi := rationalConfigurationArithmeticBasePoint k κ s Ω
    let M := projectiveLineRatFuncModel k
    let j := (rationalConfigurationOpen s).ι
    let W := M.openKummerCover (M.openBoundaryPlaces j) m hn u j
      (rationalConfigurationOpen_denseRange k s) (M.place_not_mem_openBoundaryPlaces j)
    let q := arithmeticFundamentalGroupHom k κ (j ≫ M.toBase) xi
    let q' := arithmeticProPProjection p q
    let B := ArithmeticFirstQuotient q'.toMonoidHom.ker
    let F : π₁ᵉᵗ(xi) →ₜ* B := (arithmeticFirstMk q'.toMonoidHom.ker).comp
      (arithmeticProPMk p q.toMonoidHom.ker)
    let ξG := (originalFieldGeometricScheme k κ s).genericExtensionMorphism Ω
    let jG := rationalConfigurationBaseChangeChart k κ s
    let MG := projectiveLineRatFuncModel κ
    let hjG := rationalConfigurationBaseChangeChart_denseRange k κ s
    let hnκ : IsUnit ((m : ℕ) : κ) := by
      simpa only [map_natCast] using hn.map (algebraMap k κ)
    let : NeZero (m : ℕ) := ⟨m.ne_zero⟩
    let A := AddCommGrpCat.of (Additive (rootsOfUnity (m : ℕ) κ))
    let y := CurveModel.OpenKummer.kummerEtaleClass MG (MG.openBoundaryPlaces jG)
      m w jG hjG (MG.place_not_mem_openBoundaryPlaces jG) hnκ ξG
    ∃ t : Torsor (rootsOfUnity (m : ℕ) κ) ((fiber xi).obj W),
      ArithmeticFiberRootCoordinate κ (rationalConfigurationOpen s : Scheme) Ω
        (m : ℕ) W xi (algebraMap (RatFunc k) Ω (u.val : RatFunc k)) (algebraMap κ Ω) t ∧
      ∃ act : MulAction B ((fiber xi).obj W),
        (∀ γ x, act.toSMul.smul (F γ) x = γ • x) ∧
        (let := act; ContinuousSMul B ((fiber xi).obj W)) ∧
        (∀ (b : B) (ζ : rootsOfUnity (m : ℕ) κ) x,
          act.toSMul.smul b (t.toMulAction.toSMul.smul ζ x) =
            t.toMulAction.toSMul.smul
              (restrictRootsOfUnity (arithmeticFirstProjection q' b).toRingHom
                (m : ℕ) ζ) (act.toSMul.smul b x)) ∧
        ∀ (g : Aut (fiber ξG)) x,
          t.toSDiv.sdiv
              (act.toSMul.smul (F (rationalConfigurationGeometricInclusion k κ s Ω g)) x) x =
            h1Character A ξG y g := by
  intro originalAlgebra arithmeticAlgebra constantAlgebra sepClosure hn xi M j W q q' B F
    ξG jG MG hjG hnκ nz A y
  obtain ⟨hp, eCan, hCan, t, E, eBare, hscale, hμ, hI, hsemi, hcoord⟩ :=
    rationalConfiguration_namedKummer_geometricRestriction_with_rootCoordinate
      k κ s Ω m u w hunit
  refine ⟨t, ⟨hp, eCan, hCan, eBare, hscale, hcoord⟩, ?_⟩
  let := t
  let := kummerFiberRootsGaloisAction k κ (m : ℕ)
  let : TopologicalSpace (rootsOfUnity (m : ℕ) κ) := ⊥
  let : DiscreteTopology (rootsOfUnity (m : ℕ) κ) := ⟨rfl⟩
  have hpow (z : rootsOfUnity (m : ℕ) κ) : z ^ (p ^ r) = 1 := by
    apply Subtype.ext
    rw [← hm]
    exact (mem_rootsOfUnity (m : ℕ) z.val).mp z.property
  obtain ⟨act, hmk, hcont, hsem⟩ := exists_arithmeticProPAbelian_torsor_action p q r hpow hsemi
  refine ⟨act, hmk, hcont, hsem, ?_⟩
  let tG := CurveModel.OpenKummer.kummerGeometricRootTorsor MG
    (MG.openBoundaryPlaces jG) m w jG hjG (MG.place_not_mem_openBoundaryPlaces jG) hnκ ξG
  let := tG
  let := CurveModel.OpenKummer.kummerGeometricRootAction_commutes MG
    (MG.openBoundaryPlaces jG) m w jG hjG (MG.place_not_mem_openBoundaryPlaces jG) hnκ ξG
  intro g x
  obtain ⟨x₀, rfl⟩ := E.surjective x
  let inc := rationalConfigurationGeometricInclusion k κ s Ω
  change (act.toSMul.smul (F (inc g)) (E x₀)) /ₛ E x₀ = h1Character A ξG y g
  rw [hmk]
  let d : rootsOfUnity (m : ℕ) κ := (g • x₀) /ₛ x₀
  have hδ : E (g • x₀) = d • E x₀ :=
    (congrArg E (sdiv_smul (g • x₀) x₀).symm).trans (hμ d x₀)
  have hdisp : (inc g • E x₀) /ₛ E x₀ = d := by
    rw [← hI g x₀, hδ, smul_sdiv]
  have hmono : h1Character A ξG y = torsorCharacter x₀ :=
    (h1Character_openKummer MG m hnκ (MG.openBoundaryPlaces jG) w jG hjG
      (MG.place_not_mem_openBoundaryPlaces jG) ξG).trans
        (CurveModel.OpenKummer.kummerMonodromyCharacter_eq_torsorCharacter MG
          (MG.openBoundaryPlaces jG) m w jG hjG (MG.place_not_mem_openBoundaryPlaces jG) hnκ ξG x₀)
  rw [hmono]
  exact hdisp

end AnabelianGeometry.WeightFiltration
