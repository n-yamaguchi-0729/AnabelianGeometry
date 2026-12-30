module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.RationalConfigurations.BareRationalThirdCuspFiberCoordinates
public import Nyll.EtaleFundamentalGroups.Cohomology.TorsorCharacter
public import Nyll.JacobianVarieties.Kummer.OpenCurveCoverCharacter
public import Nyll.AnabelianGeometry.WeightFiltration.RationalKummerMetabelianFiber
public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.SplitCyclicCharacterArithmetic

/-!
# The normalized character of the original split cyclic cover

The actual reference-cusp specialization takes values in the roots of unity.
When these roots are rational, this forces the decomposition action on the
original fiber to be trivial. Its original displacement character then descends
through the prescribed arithmetic pro-p metabelian quotient.
-/

public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AlgebraicGeometry.ProjSpace EtaleFundamentalGroups.Cohomology
open AlgebraicCurve.CurveModel.OpenKummer
open ProCGroups ProCGroups.ProC
open scoped RatFunc FintypeCatDiscrete

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] Classical.propDecidable MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationOriginalFieldAlgebra rationalConfigurationOriginalConstantAlgebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  markedCuspSourceSMulRatFunc

local instance referenceCyclicArithmeticChart
    (k : Type) [Field k] (s : Finset (Projectivization k (k × k))) :
    IsOpenImmersion (show (rationalConfigurationOpen s : Scheme) ⟶
      (projectiveLineRatFuncModel k).C from (rationalConfigurationOpen s).ι) :=
  inferInstanceAs (IsOpenImmersion (rationalConfigurationOpen s).ι)

local instance referenceCyclicGeometricChart
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
    (s : Finset (Projectivization k (k × k))) :
    IsOpenImmersion (show originalFieldGeometricScheme k κ s ⟶
      (projectiveLineRatFuncModel κ).C from rationalConfigurationBaseChangeChart k κ s) :=
  rationalConfigurationBaseChangeChart_isOpenImmersion k κ s

/-- Having all coefficient roots over the base field makes the actual
Galois action on the ambient roots group trivial. -/
theorem restrictRootsOfUnity_eq_self_of_hasEnoughRootsOfUnity
    (k κ : Type) [Field k] [Field κ] [Algebra k κ]
    (n : ℕ+) [HasEnoughRootsOfUnity k (n : ℕ)]
    (σ : Gal(κ/k)) (ζ : rootsOfUnity (n : ℕ) κ) :
    restrictRootsOfUnity σ.toRingHom (n : ℕ) ζ = ζ := by
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  obtain ⟨a, ha⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k (n : ℕ)
  have hprim : (primitiveRoots (n : ℕ) k).Nonempty :=
    ⟨a, (mem_primitiveRoots n.pos).mpr ha⟩
  let e := rootsOfUnityEquivOfPrimitiveRoots (algebraMap k κ).injective hprim
  have hζ : algebraMap k κ ((e.symm ζ).val : k) = (ζ.val : κ) :=
    rootsOfUnityEquivOfPrimitiveRoots_symm_apply (algebraMap k κ).injective hprim ζ
  apply Subtype.ext
  apply Units.ext
  change σ (ζ.val : κ) = (ζ.val : κ)
  rw [← hζ, σ.commutes]

variable (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k))) (a b c : s)
    (hca : c ≠ a) (hcb : c ≠ b)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (m : ℤ) (n : ℕ+)
    (u : Pic0.openKummerUnits k (RatFunc k)
      ((projectiveLineRatFuncModel k).openBoundaryPlaces (rationalConfigurationOpen s).ι) n)
    (hgeom : ∀ P : Place κ (RatFunc κ),
      P.ord (algebraMap (RatFunc k) (RatFunc κ) (u.val : RatFunc k)) =
        m * ((if P = (rationalConfigurationBoundaryPlace k κ s a).val then 1 else 0) -
          (if P = (rationalConfigurationBoundaryPlace k κ s b).val then 1 else 0)))
    (hroots : ∀ (σ : Gal(κ/k)) (ζ : rootsOfUnity (n : ℕ) κ),
      restrictRootsOfUnity σ.toRingHom (n : ℕ) ζ = ζ)

include hca hcb hgeom hroots in
/-- A reference value of one and rational coefficient roots force the actual
chosen decomposition group to fix every point of the original root fiber. -/
theorem rationalConfiguration_thirdCusp_fiber_fixed_of_value_one
    (W : FiniteEtale (rationalConfigurationOpen s : Scheme))
    (ts : Torsor (rootsOfUnity (n : ℕ) κ)
      ((fiber (rationalConfigurationArithmeticBasePoint k κ s Ω)).obj W)) :
    let X : Scheme := (rationalConfigurationOpen s : Scheme)
    let : Algebra X.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ s Ω
    let : Algebra (RatFunc k) Ω := rationalConfigurationArithmeticAmbientAlgebra k κ s Ω
    let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
    let : IsSepClosure X.functionField Ω :=
      (rationalConfigurationOriginalField_suppliers k κ s Ω).2.2.2.2.1
    let x := rationalConfigurationArithmeticBasePoint k κ s Ω
    let p := rationalConfigurationBoundaryPlace k κ s c
    let V := (rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s p).choose
    V.evalAt (u.val : RatFunc k) = 1 →
    ArithmeticFiberRootCoordinate κ X Ω (n : ℕ) W x
      (algebraMap (RatFunc k) Ω (u.val : RatFunc k)) (algebraMap κ Ω) ts →
    ∀ γ ∈ rationalConfigurationChosenDecomposition k κ s Ω p,
      ∀ y : (fiber x).obj W, γ • y = y := by
  intro X orig arith const sep x p V hvalue hcoord γ hγ y
  obtain ⟨α, h⟩ :=
    rationalConfiguration_pair_thirdCusp_fiberCoordinates k κ s a b Ω m n u hgeom W ts hcoord
  obtain ⟨hord, S, hpow, hscale, hact⟩ := h c hca hcb
  have hroot (z : (fiber x).obj W) : S z ^ (n : ℕ) = 1 := by
    have hz := hpow z
    change S z ^ (n : ℕ) = algebraMap k κ (V.evalAt (u.val : RatFunc k)) at hz
    exact hz.trans ((congrArg (algebraMap k κ) hvalue).trans (map_one (algebraMap k κ)))
  have hnonzero (z : (fiber x).obj W) : S z ≠ 0 := by
    intro hz
    have hz' := hroot z
    rw [hz, zero_pow n.ne_zero] at hz'
    exact zero_ne_one hz'
  let : Torsor (rootsOfUnity (n : ℕ) κ) ((fiber x).obj W) := ts
  have hinj : Function.Injective S := by
    intro z w hzw
    let ζ : rootsOfUnity (n : ℕ) κ := z /ₛ w
    have hsw : S z = α (ζ.val : κ) * S w :=
      (congrArg S (sdiv_smul z w)).symm.trans (hscale ζ w)
    have hα : α (ζ.val : κ) = 1 := (mul_eq_right₀ (hnonzero w)).mp (hsw.symm.trans hzw)
    have hζ : ζ = 1 := Subtype.ext (Units.ext (α.injective (hα.trans (map_one α).symm)))
    exact sdiv_eq_one_iff_eq.mp hζ
  let ζ : rootsOfUnity (n : ℕ) κ :=
    ⟨Units.mk0 (S y) (hnonzero y), (mem_rootsOfUnity _ _).mpr (Units.ext (hroot y))⟩
  let q := rationalConfigurationArithmeticProjection k κ s Ω
  have hfixed : q γ (S y) = S y :=
    congrArg (fun z : rootsOfUnity (n : ℕ) κ => (z.val : κ)) (hroots (q γ) ζ)
  exact hinj ((hact γ hγ y).trans hfixed)

include hca hcb hgeom hroots in
/-- The original named prime-power Kummer cover has a retained arithmetic
displacement character. Its value at every element of the chosen reference
decomposition is one. The character formula retains the actual original fiber. -/
theorem rationalConfiguration_namedKummer_metabelianCharacter_at_unit_cusp
    (ell : ℕ) [Fact ell.Prime] (r : ℕ) (hnp : (n : ℕ) = ell ^ r)
    (w : Pic0.openKummerUnits κ (RatFunc κ)
      ((projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s)) n)
    (hunit : (w.val : RatFunc κ) = algebraMap (RatFunc k) (RatFunc κ) (u.val : RatFunc k)) :
    let X : Scheme := (rationalConfigurationOpen s : Scheme)
    let : Algebra X.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ s Ω
    let : Algebra (RatFunc k) Ω := rationalConfigurationArithmeticAmbientAlgebra k κ s Ω
    let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
    let : IsSepClosure X.functionField Ω :=
      (rationalConfigurationOriginalField_suppliers k κ s Ω).2.2.2.2.1
    let xi := rationalConfigurationArithmeticBasePoint k κ s Ω
    let M := projectiveLineRatFuncModel k
    let j := (rationalConfigurationOpen s).ι
    let hn : IsUnit ((n : ℕ) : k) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.ne_zero)
    let W := M.openKummerCover (M.openBoundaryPlaces j) n hn u j
      (rationalConfigurationOpen_denseRange k s) (M.place_not_mem_openBoundaryPlaces j)
    let p := rationalConfigurationBoundaryPlace k κ s c
    let V := (rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s p).choose
    let q := rationalConfigurationArithmeticProjection k κ s Ω
    let F := arithmeticProPMetabelianMk ell q
    let : TopologicalSpace (rootsOfUnity (n : ℕ) κ) := ⊥
    let G := projectiveLineRatFuncModel κ
    let jG := rationalConfigurationBaseChangeChart k κ s
    let hjG := rationalConfigurationBaseChangeChart_denseRange k κ s
    let hG : IsUnit ((n : ℕ) : κ) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.ne_zero)
    let ξG := (originalFieldGeometricScheme k κ s).genericExtensionMorphism Ω
    let χG := kummerMonodromyCharacter G (G.openBoundaryPlaces jG)
      n w jG hjG (G.place_not_mem_openBoundaryPlaces jG) hG ξG
    V.evalAt (u.val : RatFunc k) = 1 →
    ∃ ts : Torsor (rootsOfUnity (n : ℕ) κ) ((fiber xi).obj W),
      ArithmeticFiberRootCoordinate κ X Ω (n : ℕ) W xi
        (algebraMap (RatFunc k) Ω (u.val : RatFunc k)) (algebraMap κ Ω) ts ∧
      ∃ χ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω ell →ₜ*
          rootsOfUnity (n : ℕ) κ,
        (∀ (γ : rationalConfigurationArithmeticGroup k κ s Ω) y,
          γ • y = ts.toMulAction.toSMul.smul (χ (F γ)) y) ∧
        (∀ g : rationalConfigurationGeometricGroup k κ s Ω,
          χ (F (rationalConfigurationGeometricInclusion k κ s Ω g)) = χG g) ∧
        ∀ γ ∈ rationalConfigurationChosenDecomposition k κ s Ω p, χ (F γ) = 1 := by
  intro X orig arith const sep xi M j hn W p V q F top G jG hjG hG ξG χG hvalue
  obtain ⟨hp, eCan, hCan, ts, E, eBare, hroot, hμ, hgeomFiber, hsemi, hcoord⟩ :=
    rationalConfiguration_namedKummer_geometricRestriction_with_rootCoordinate
      k κ s Ω n u w hunit
  let : Torsor (rootsOfUnity (n : ℕ) κ) ((fiber xi).obj W) := ts
  let : MulDistribMulAction Gal(κ/k) (rootsOfUnity (n : ℕ) κ) :=
    kummerFiberRootsGaloisAction k κ (n : ℕ)
  let : DiscreteTopology (rootsOfUnity (n : ℕ) κ) := ⟨rfl⟩
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  have hpow (z : rootsOfUnity (n : ℕ) κ) : z ^ (ell ^ r) = 1 := by
    apply Subtype.ext
    rw [← hnp]
    exact (mem_rootsOfUnity (n : ℕ) z.val).mp z.property
  obtain ⟨act, hmk, hcont, hsemi'⟩ :=
    exists_arithmeticProPMetabelian_torsor_action ell q r hpow hsemi
  have hrootCoordinate : ArithmeticFiberRootCoordinate κ X Ω (n : ℕ) W xi
      (algebraMap (RatFunc k) Ω (u.val : RatFunc k)) (algebraMap κ Ω) ts :=
    ⟨hp, eCan, hCan, eBare, hroot, hcoord⟩
  have hfix :=
    rationalConfiguration_thirdCusp_fiber_fixed_of_value_one k κ s a b c hca hcb
      Ω m n u hgeom hroots W ts hvalue hrootCoordinate
  let B := rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω ell
  let : MulAction B ((fiber xi).obj W) := act
  let : ContinuousSMul B ((fiber xi).obj W) := hcont
  let : SMulCommClass B (rootsOfUnity (n : ℕ) κ) ((fiber xi).obj W) :=
    ⟨fun g z y => (hsemi' g z y).trans
      (congrArg (fun ε : rootsOfUnity (n : ℕ) κ => ε • (g • y)) (hroots _ z))⟩
  let y₀ : (fiber xi).obj W := Classical.choice ts.nonempty
  let χ := torsorCharacter (G := B) y₀
  refine ⟨ts, hrootCoordinate, χ, ?_, ?_, ?_⟩
  · intro γ y
    let g : B := F γ
    have hpoint : g • y₀ = (χ g) • y₀ := (sdiv_smul _ _).symm
    have htranslate : g • y = (χ g) • y := by
      calc
        g • y = g • ((y /ₛ y₀ : rootsOfUnity (n : ℕ) κ) • y₀) :=
          congrArg (fun z : (fiber xi).obj W => g • z) (sdiv_smul y y₀).symm
        _ = (y /ₛ y₀ : rootsOfUnity (n : ℕ) κ) • (g • y₀) := smul_comm _ _ _
        _ = (y /ₛ y₀ : rootsOfUnity (n : ℕ) κ) • ((χ g) • y₀) :=
          congrArg (fun z : (fiber xi).obj W => (y /ₛ y₀ : rootsOfUnity (n : ℕ) κ) • z) hpoint
        _ = (χ g) • y := by
          rw [← mul_smul, mul_comm, mul_smul, sdiv_smul]
    exact (hmk γ y).symm.trans htranslate
  · intro g
    let WG := G.openKummerCover (G.openBoundaryPlaces jG) n hG w jG hjG
      (G.place_not_mem_openBoundaryPlaces jG)
    let : Torsor (rootsOfUnity (n : ℕ) κ) ((fiber ξG).obj WG) :=
      kummerGeometricRootTorsor G (G.openBoundaryPlaces jG) n w jG hjG
        (G.place_not_mem_openBoundaryPlaces jG) hG ξG
    let : SMulCommClass (rationalConfigurationGeometricGroup k κ s Ω)
        (rootsOfUnity (n : ℕ) κ) ((fiber ξG).obj WG) :=
      kummerGeometricRootAction_commutes G (G.openBoundaryPlaces jG) n w jG hjG
        (G.place_not_mem_openBoundaryPlaces jG) hG ξG
    let xg : (fiber ξG).obj WG := E.symm y₀
    have hE : E xg = y₀ := E.apply_symm_apply y₀
    have hg : χG g = ((g • xg) /ₛ xg : rootsOfUnity (n : ℕ) κ) :=
      congrArg (fun f : rationalConfigurationGeometricGroup k κ s Ω →ₜ*
        rootsOfUnity (n : ℕ) κ => f g)
        (kummerMonodromyCharacter_eq_torsorCharacter G (G.openBoundaryPlaces jG)
          n w jG hjG (G.place_not_mem_openBoundaryPlaces jG) hG ξG xg)
    have hgact : χG g • xg = g • xg := by rw [hg, sdiv_smul]
    let d := rationalConfigurationGeometricInclusion k κ s Ω g
    have hcomp : d • y₀ = χG g • y₀ := by
      calc
        d • y₀ = d • E xg := congrArg (fun z : (fiber xi).obj W => d • z) hE.symm
        _ = E (g • xg) := (hgeomFiber g xg).symm
        _ = E (χG g • xg) := congrArg E hgact.symm
        _ = χG g • E xg := hμ (χG g) xg
        _ = χG g • y₀ := congrArg (fun z : (fiber xi).obj W => χG g • z) hE
    change (((F d) • y₀) /ₛ y₀ : rootsOfUnity (n : ℕ) κ) = χG g
    exact (congrArg (fun z : (fiber xi).obj W => z /ₛ y₀)
      ((hmk d y₀).trans hcomp)).trans (smul_sdiv _ _)
  · intro γ hγ
    change (((F γ) • y₀) /ₛ y₀ : rootsOfUnity (n : ℕ) κ) = 1
    exact (congrArg (fun z : (fiber xi).obj W => z /ₛ y₀)
      ((hmk γ y₀).trans (hfix γ hγ y₀))).trans (sdiv_self y₀)

end AnabelianGeometry.WeightFiltration
