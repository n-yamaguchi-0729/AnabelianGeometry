module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedMetabelianBoundaryCommonUnit
public import Nyll.AnabelianGeometry.WeightFiltration.SplitPrimaryCharacterLift

/-! # Cyclotomic conjugation on the exact split cusp parameter -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace
open AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.Completion ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

private theorem padicPowerHom_apply_parameter
    (p : ℕ) [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (hG : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) G)
    (f : Multiplicative ℤ_[p] →ₜ* G) (x y : ℤ_[p]) :
    padicPowerHom p hG (f (Multiplicative.ofAdd x)) (Multiplicative.ofAdd y) =
      f (Multiplicative.ofAdd (x * y)) := by
  have heq : (fun z : ℤ_[p] =>
      padicPowerHom p hG (f (Multiplicative.ofAdd x)) (Multiplicative.ofAdd z)) =
      (fun z : ℤ_[p] => f (Multiplicative.ofAdd (x * z))) := by
    apply (PadicInt.denseRange_intCast (p := p)).equalizer
      ((padicPowerHom p hG _).continuous.comp continuous_ofAdd)
      (f.continuous.comp (continuous_ofAdd.comp (continuous_const.mul continuous_id)))
    funext n
    change padicPowerHom p hG (f (Multiplicative.ofAdd x))
        (Multiplicative.ofAdd (n : ℤ_[p])) = f (Multiplicative.ofAdd (x * (n : ℤ_[p])))
    rw [padicPowerHom_int, ← map_zpow]
    congr 1
    apply Multiplicative.ext
    change n • x = x * (n : ℤ_[p])
    rw [zsmul_eq_mul, mul_comm]
  exact congrFun heq y

local instance compactCyclotomicProjectionKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (r : A →ₜ* B) :
    CompactSpace r.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker r).isClosedEmbedding_subtypeVal.compactSpace

local instance cyclotomicParameterTotallyDisconnected
    (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace
      (MaxSolvQuot (G ⧸ proCResidualCore (FiniteGroupClass.pGroup p) G) 2) :=
  totallyDisconnectedSpace_quotient_closedNormal _ (topDerivedTop_isClosedInst (m := 2))

/-- A lift of any arithmetic label acts on the literal split cusp parameter
by the cyclotomic unit. Its image formula is in the original retained
arithmetic group, with the same parameter as the split correspondence. -/
theorem rationalConfiguration_cusp_parameter_cyclotomic
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (p : ℕ) [Fact p.Prime]
    (v : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s)) (σ : Gal(κ/k))
    (e : Multiplicative ℤ_[p] ≃ₜ* ((primeToRootsSystem κ κ).inverseLimit ⧸
      proCResidualCore (FiniteGroupClass.pGroup p) (primeToRootsSystem κ κ).inverseLimit)) :
    let r := rationalConfigurationRetainedProjection k κ s Ω p
    let E := rationalConfigurationRetainedKernelEquiv k κ s Ω p
    let B := rationalConfigurationMetabelianBoundaryParameter k κ s hs Ω p v
    let vσ := (cyclotomicCharacter κ p σ.toRingEquiv).val
    ∃ γ, r γ = σ ∧ ∀ a : ℤ_[p],
      γ * (E (B.val (e (Multiplicative.ofAdd a)))).val * γ⁻¹ =
        (E (B.val (e (Multiplicative.ofAdd (vσ * a))))).val := by
  intro r E B vσ
  let G := rationalConfigurationGeometricGroup k κ s Ω
  let hG := proPMetabelian_hasPGroupOpenNormalBasis p G
  let t := B.val.comp (ContinuousMonoidHom.toContinuousMonoidHom e)
  have hdata := rationalConfiguration_metabelian_cusp_data k κ s hs Ω v p
  obtain ⟨γ, hγ, hact⟩ := hdata.2.2.2.1 σ
  refine ⟨γ, hγ, ?_⟩
  intro a
  let b := B.val (e (Multiplicative.ofAdd a))
  have hb : b ∈ rationalConfigurationMetabelianInertia k κ s Ω p v :=
    B.property.1.le ⟨e (Multiplicative.ofAdd a), rfl⟩
  have hh := hact b hb
  have hpower : padicPowerHom p hG b (Multiplicative.ofAdd vσ) =
      B.val (e (Multiplicative.ofAdd (vσ * a))) := by
    have h := padicPowerHom_apply_parameter p hG t a vσ
    change padicPowerHom p hG b (Multiplicative.ofAdd vσ) =
      B.val (e (Multiplicative.ofAdd (a * vσ))) at h
    simpa only [mul_comm a vσ] using h
  let f := (rationalConfigurationOpen s).ι ≫ π k 1
  let xi := (originalFieldGeometricScheme k κ s).genericExtensionMorphism Ω
  have hcal := geometricProPMetabelianConjugation_apply k κ
    (rationalConfigurationOpen s : Scheme) f xi p γ b
  exact hcal.symm.trans (congrArg (fun z => (E z).val) (hh.trans hpower))

end AnabelianGeometry.WeightFiltration
