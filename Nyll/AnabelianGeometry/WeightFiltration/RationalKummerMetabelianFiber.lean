/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.EtaleFundamentalGroups.Cohomology.ArithmeticProPKummerTorsors
public import Nyll.AnabelianGeometry.WeightFiltration.RationalConfigurations.BareRationalArithmeticScalarRoots

/-! # The original named Kummer cover on the arithmetic metabelian group

The arithmetic cover is the original normalization of the original open unit.
Its actual generic root coordinate is retained while its fiber action descends
to the geometric pro-p metabelian quotient. The coefficient action remains the
literal Galois action on all roots at the given prime-power level.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AlgebraicGeometry.ProjSpace CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.ProC ProCGroups.Abelian.MixedAbelianProSigma
open scoped RatFunc FintypeCatDiscrete

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  rationalConfigurationOriginalFieldAlgebra rationalConfigurationOriginalConstantAlgebra
  rationalConfigurationOriginalFieldExtensionAlgebra

local instance (priority := 2000) metabelianRootFiberSMulRatFunc
    {A E : Type*} [CommSemiring A] [Field E] [Algebra A (RatFunc E)] :
    SMul A (RatFunc E) := (inferInstance : Algebra A (RatFunc E)).toSMul

local instance metabelianRootFiberArithmeticChart
    (k : Type) [Field k] (s : Finset (Projectivization k (k × k))) :
    IsOpenImmersion (show (rationalConfigurationOpen s : Scheme) ⟶
      (projectiveLineRatFuncModel k).C from (rationalConfigurationOpen s).ι) :=
  inferInstanceAs (IsOpenImmersion (rationalConfigurationOpen s).ι)

local instance metabelianRootFiberGeometricChart
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
    (s : Finset (Projectivization k (k × k))) :
    IsOpenImmersion (show originalFieldGeometricScheme k κ s ⟶
      (projectiveLineRatFuncModel κ).C from rationalConfigurationBaseChangeChart k κ s) :=
  rationalConfigurationBaseChangeChart_isOpenImmersion k κ s

local instance compactMetabelianRootFiberKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (q : P →ₜ* Γ) :
    CompactSpace q.toMonoidHom.ker := by
  have hclosed : IsClosed (q.toMonoidHom.ker : Set P) :=
    isClosed_singleton.preimage q.continuous
  exact hclosed.isClosedEmbedding_subtypeVal.compactSpace

/-- The literal roots action, packaged for descent of semilinear torsors. -/
@[instance_reducible]
def kummerFiberRootsGaloisAction
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] (m : ℕ) :
    MulDistribMulAction Gal(κ/k) (rootsOfUnity m κ) where
  smul σ ζ := restrictRootsOfUnity σ.toRingHom m ζ
  one_smul ζ := by apply Subtype.ext; apply Units.ext; rfl
  mul_smul σ τ ζ := by apply Subtype.ext; apply Units.ext; rfl
  smul_one σ := (restrictRootsOfUnity σ.toRingHom m).map_one
  smul_mul σ ζ ε := (restrictRootsOfUnity σ.toRingHom m).map_mul ζ ε

/-- Every original named prime-power Kummer cover supplies a continuous fiber
action of the actual arithmetic metabelian group and its unchanged root coordinate. -/
theorem rationalConfiguration_namedKummer_metabelianFiber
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
    let B := ArithmeticProPMetabelianQuotient p q
    let F : π₁ᵉᵗ(xi) →ₜ* B :=
      (arithmeticMetabelianMk (arithmeticProPProjection p q).toMonoidHom.ker).comp
        (arithmeticProPMk p q.toMonoidHom.ker)
    ∃ t : Torsor (rootsOfUnity (m : ℕ) κ) ((fiber xi).obj W),
      ArithmeticFiberRootCoordinate κ (rationalConfigurationOpen s : Scheme) Ω
        (m : ℕ) W xi (algebraMap (RatFunc k) Ω (u.val : RatFunc k)) (algebraMap κ Ω) t ∧
      ∃ act : MulAction B ((fiber xi).obj W),
        (∀ γ x, act.toSMul.smul (F γ) x = γ • x) ∧
        (let := act; ContinuousSMul B ((fiber xi).obj W)) ∧
        ∀ (b : B) (ζ : rootsOfUnity (m : ℕ) κ) x,
          act.toSMul.smul b (t.toMulAction.toSMul.smul ζ x) =
            t.toMulAction.toSMul.smul
              (restrictRootsOfUnity (arithmeticProPMetabelianProjection p q b).toRingHom
                (m : ℕ) ζ) (act.toSMul.smul b x) := by
  intro originalAlgebra arithmeticAlgebra constantAlgebra sepClosure hn xi M j W q B F
  obtain ⟨hp, eCan, hCan, t, _E, eBare, hscale, _hμ, _hgeom, hsemi, hcoord⟩ :=
    rationalConfiguration_namedKummer_geometricRestriction_with_rootCoordinate
      k κ s Ω m u w hunit
  refine ⟨t, ⟨hp, eCan, hCan, eBare, hscale, hcoord⟩, ?_⟩
  let := t
  let := kummerFiberRootsGaloisAction k κ (m : ℕ)
  let : TopologicalSpace (rootsOfUnity (m : ℕ) κ) := ⊥
  let : DiscreteTopology (rootsOfUnity (m : ℕ) κ) := ⟨rfl⟩
  let : NeZero (m : ℕ) := ⟨m.ne_zero⟩
  have hpow (z : rootsOfUnity (m : ℕ) κ) : z ^ (p ^ r) = 1 := by
    apply Subtype.ext
    rw [← hm]
    exact (mem_rootsOfUnity (m : ℕ) z.val).mp z.property
  exact exists_arithmeticProPMetabelian_torsor_action p q r hpow hsemi

end AnabelianGeometry.WeightFiltration
