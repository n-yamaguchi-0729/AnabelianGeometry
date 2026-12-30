module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Inertia.MarkedPointedCoverPlace
public import Nyll.AnabelianGeometry.KummerTheory.NormalizedCyclicCoverConnected
public import Nyll.AnabelianGeometry.WeightFiltration.SplitCoverBasePrime
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedInertiaCorrespondence
public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.SplitNamedCyclicPrimaryComparison

/-!
# Place fibres of the original normalized split cyclic covers

At paired boundary places the finite deck transport on the literal
geometric covers is the reduction of the common inertia unit. The place
comparison is induced by the marked geometric map and the actual inertia
conjugator, and uses the same absolute primes as the base inertia maps.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.ProjSpace AlgebraicGeometry.FiniteEtale
open SchemeTheory EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Cohomology
open AlgebraicCurve.CurveModel.OpenKummer AnabelianGeometry.KummerTheory
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.GeometricFundamentalGroup
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  rationalConfigurationGeometricField_scalarTower placeBaseAmbientAlgebra placeBaseAmbientTower
  absolutePlaceNormalizationAction proCResidualCore_isClosed
  residualQuotient_totallyDisconnectedSpace

local instance normalizedCyclicCoverGeometricOpen
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
    (s : Finset (Projectivization k (k × k))) :
    IsOpenImmersion (show originalFieldGeometricScheme k κ s ⟶
      (projectiveLineRatFuncModel κ).C from rationalConfigurationBaseChangeChart k κ s) :=
  rationalConfigurationBaseChangeChart_isOpenImmersion k κ s

/-- At each paired cusp, the retained cyclic character gives the comparison
of the actual places over it, with its deck action and original normalization primes. -/
theorem splitNormalizedCyclicPlaceFiber_transport
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card) (ht : 3 ≤ t.card)
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω₂]
    (ell : ℕ) [Fact ell.Prime] (r : ℕ) (n : ℕ+) (hnp : (n : ℕ) = ell ^ r)
    (Φ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω₁ ell ≃ₜ*
      rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ ell)
    (hΦ : ∀ γ, rationalConfigurationRetainedProjection k κ t Ω₂ ell (Φ γ) =
      rationalConfigurationRetainedProjection k κ s Ω₁ ell γ)
    (u : ℤ_[ell]ˣ)
    (w₁ : Pic0.openKummerUnits κ (RatFunc κ)
      ((projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s)) n)
    (w₂ : Pic0.openKummerUnits κ (RatFunc κ)
      ((projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ t)) n)
    (hw₁ : (w₁.val : RatFunc κ) = RatFunc.X) (hw₂ : (w₂.val : RatFunc κ) = RatFunc.X)
    (p₁ : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s))
    (p₂ : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ t))
    (hp : (rationalConfigurationPrimaryInertia k κ s Ω₁ ell p₁).map
        (rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ).toMonoidHom =
      rationalConfigurationPrimaryInertia k κ t Ω₂ ell p₂) :
    let A := rootsOfUnity (n : ℕ) κ
    let : TopologicalSpace A := ⊥
    let F₁ := arithmeticProPMetabelianMk ell (rationalConfigurationArithmeticProjection k κ s Ω₁)
    let F₂ := arithmeticProPMetabelianMk ell (rationalConfigurationArithmeticProjection k κ t Ω₂)
    ∀ (χ₁ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω₁ ell →ₜ* A)
      (χ₂ : rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ ell →ₜ* A),
      (∀ g, χ₁ (F₁ (rationalConfigurationGeometricInclusion k κ s Ω₁ g)) =
        rationalConfigurationNamedKummerCharacter k κ s Ω₁ n w₁ g) →
      (∀ g, χ₂ (F₂ (rationalConfigurationGeometricInclusion k κ t Ω₂ g)) =
        rationalConfigurationNamedKummerCharacter k κ t Ω₂ n w₂ g) →
      (∀ x, χ₂ (Φ x) = χ₁ x ^ ((u : ℤ_[ell]).toZModPow r).val) →
      let U₁ := originalFieldGeometricScheme k κ s
      let U₂ := originalFieldGeometricScheme k κ t
      let M := projectiveLineRatFuncModel κ
      let j₁ : U₁ ⟶ M.C := rationalConfigurationBaseChangeChart k κ s
      let j₂ : U₂ ⟶ M.C := rationalConfigurationBaseChangeChart k κ t
      let hj₁ : DenseRange j₁ := rationalConfigurationBaseChangeChart_denseRange k κ s
      let hj₂ : DenseRange j₂ := rationalConfigurationBaseChangeChart_denseRange k κ t
      let hn : IsUnit ((n : ℕ) : κ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.ne_zero)
      let W₁ := M.openKummerCover (M.openBoundaryPlaces j₁) n hn w₁ j₁ hj₁
        (M.place_not_mem_openBoundaryPlaces j₁)
      let W₂ := M.openKummerCover (M.openBoundaryPlaces j₂) n hn w₂ j₂ hj₂
        (M.place_not_mem_openBoundaryPlaces j₂)
      let v₁ := (M.reparametrizeFieldBoundaryEquiv
        (rationalConfigurationGeometricFieldAlgEquiv k κ s) j₁ p₁).val
      let v₂ := (M.reparametrizeFieldBoundaryEquiv
        (rationalConfigurationGeometricFieldAlgEquiv k κ t) j₂ p₂).val
      let : IsCurveOver κ U₁.functionField := rationalConfigurationFunctionField_isCurveOver k κ s
      let : IsCurveOver κ U₂.functionField := rationalConfigurationFunctionField_isCurveOver k κ t
      let : CharZero U₁.functionField :=
        Algebra.charZero_of_charZero (R := κ) (A := U₁.functionField)
      let : CharZero U₂.functionField :=
        Algebra.charZero_of_charZero (R := κ) (A := U₂.functionField)
      let : IsSepClosure U₁.functionField Ω₁ := inferInstance
      let : IsSepClosure U₂.functionField Ω₂ := inferInstance
      let Γ₁ := rationalConfigurationGeometricGroup k κ s Ω₁
      let Γ₂ := rationalConfigurationGeometricGroup k κ t Ω₂
      let m₁ := (proPMetabelianMk ell Γ₁).toMonoidHom
      let m₂ := (proPMetabelianMk ell Γ₂).toMonoidHom
      let e := (rationalConfigurationMarkedGeometricEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ).toMulEquiv
      let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
      let a := finitePadicUnitPowerEquiv ell r A
        ((HasEnoughRootsOfUnity.natCard_rootsOfUnity κ (n : ℕ)).trans hnp) u
      ∀ (x₁ : (fiber (U₁.genericExtensionMorphism Ω₁)).obj W₁)
        (x₂ : (fiber (U₂.genericExtensionMorphism Ω₂)).obj W₂),
      ∃ (Q₁ : Ideal (integralClosure v₁.toValuationSubring Ω₁))
        (Q₂ : Ideal (integralClosure v₂.toValuationSubring Ω₂)), Q₁.IsMaximal ∧ Q₂.IsMaximal ∧
        (Q₁.inertia Gal(Ω₁/U₁.functionField)).map (absoluteGenericGaloisToFundamentalGroup U₁ Ω₁) =
          rationalConfigurationChosenInertia k κ s Ω₁ p₁ ∧
        (Q₂.inertia Gal(Ω₂/U₂.functionField)).map (absoluteGenericGaloisToFundamentalGroup U₂ Ω₂) =
          rationalConfigurationChosenInertia k κ t Ω₂ p₂ ∧
        ∃ d : MaxSolvQuot (rationalConfigurationProPGroup k κ t Ω₂ ell) 2,
          ((rationalConfigurationMetabelianInertia k κ s Ω₁ ell p₁).map e.toMonoidHom).map
              (MulAut.conj d).toMonoidHom = rationalConfigurationMetabelianInertia k κ t Ω₂ ell p₂ ∧
          MarkedPointedCoverPlaceFiberCorrespondence Ω₁ Ω₂ W₁ W₂ A x₁ x₂ m₁ m₂
            (rationalConfigurationNamedKummerCharacter k κ s Ω₁ n w₁)
            (rationalConfigurationNamedKummerCharacter k κ t Ω₂ n w₂) e a v₁ v₂ Q₁ Q₂ d := by
  intro A top F₁ F₂ χ₁ χ₂ hχ₁ hχ₂ hχ U₁ U₂ M j₁ j₂ hj₁ hj₂ hn W₁ W₂ v₁ v₂
    curve₁ curve₂ char₁ char₂ sep₁ sep₂ Γ₁ Γ₂ m₁ m₂ e nz a x₁ x₂
  let η₁ := U₁.genericExtensionMorphism Ω₁
  let η₂ := U₂.genericExtensionMorphism Ω₂
  let hi₁ := M.place_not_mem_openBoundaryPlaces j₁
  let hi₂ := M.place_not_mem_openBoundaryPlaces j₂
  let T₁ := kummerGeometricRootTorsor M (M.openBoundaryPlaces j₁) n w₁ j₁ hj₁ hi₁ hn η₁
  let T₂ := kummerGeometricRootTorsor M (M.openBoundaryPlaces j₂) n w₂ j₂ hj₂ hi₂ hn η₂
  have := kummerGeometricRootAction_commutes M (M.openBoundaryPlaces j₁) n w₁ j₁ hj₁ hi₁ hn η₁
  have := kummerGeometricRootAction_commutes M (M.openBoundaryPlaces j₂) n w₂ j₂ hj₂ hi₂ hn η₂
  let : QuasiCompact j₁ := inferInstanceAs
    (QuasiCompact (rationalConfigurationBaseChangeChart k κ s))
  let : QuasiCompact j₂ := inferInstanceAs
    (QuasiCompact (rationalConfigurationBaseChangeChart k κ t))
  let : IsConnected W₁ := normalizedCyclicKummerCover_isConnected
    j₁ hj₁ n (M.openBoundaryPlaces j₁) w₁ hi₁ hn hw₁
  let : IsConnected W₂ := normalizedCyclicKummerCover_isConnected
    j₂ hj₂ n (M.openBoundaryPlaces j₂) w₂ hi₂ hn hw₂
  let E₁ := rationalConfigurationRetainedKernelEquiv k κ s Ω₁ ell
  let E₂ := rationalConfigurationRetainedKernelEquiv k κ t Ω₂ ell
  let q₁ := rationalConfigurationRetainedProjection k κ s Ω₁ ell
  let q₂ := rationalConfigurationRetainedProjection k κ t Ω₂ ell
  let c₁ := χ₁.toMonoidHom.comp (q₁.toMonoidHom.ker.subtype.comp E₁.toMonoidHom)
  let c₂ := χ₂.toMonoidHom.comp (q₂.toMonoidHom.ker.subtype.comp E₂.toMonoidHom)
  have hc₁ (g : Γ₁) : c₁ (m₁ g) = rationalConfigurationNamedKummerCharacter k κ s Ω₁ n w₁ g :=
    (congrArg χ₁ (geometricProPMetabelianKernelEquiv_apply_mk k κ
      (rationalConfigurationOpen s : Scheme) ((rationalConfigurationOpen s).ι ≫ π k 1)
      η₁ ell g)).trans (hχ₁ g)
  have hc₂ (g : Γ₂) : c₂ (m₂ g) = rationalConfigurationNamedKummerCharacter k κ t Ω₂ n w₂ g :=
    (congrArg χ₂ (geometricProPMetabelianKernelEquiv_apply_mk k κ
      (rationalConfigurationOpen t : Scheme) ((rationalConfigurationOpen t).ι ≫ π k 1)
      η₂ ell g)).trans (hχ₂ g)
  have htor₁ (g : Γ₁) : torsorCharacter (A := A) x₁ g = c₁ (m₁ g) :=
    (congrArg (fun (f : Γ₁ →ₜ* A) => f g)
      (kummerMonodromyCharacter_eq_torsorCharacter M (M.openBoundaryPlaces j₁) n w₁
        j₁ hj₁ hi₁ hn η₁ x₁)).symm.trans
      (hc₁ g).symm
  have htor₂ (g : Γ₂) : torsorCharacter (A := A) x₂ g = c₂ (m₂ g) :=
    (congrArg (fun (f : Γ₂ →ₜ* A) => f g)
      (kummerMonodromyCharacter_eq_torsorCharacter M (M.openBoundaryPlaces j₂) n w₂
        j₂ hj₂ hi₂ hn η₂ x₂)).symm.trans
      (hc₂ g).symm
  have hpow (g : MaxSolvQuot (rationalConfigurationProPGroup k κ s Ω₁ ell) 2) :
      c₂ (e g) = a (c₁ g) := by
    let z := kernelContinuousMulEquiv Φ q₁.toMonoidHom q₂.toMonoidHom hΦ (E₁ g)
    have hz : (E₂ (e g)).val = Φ (E₁ g).val :=
      congrArg Subtype.val (E₂.apply_symm_apply z)
    exact (congrArg χ₂ hz).trans (hχ (E₁ g).val)
  obtain ⟨Q₁, hQ₁, hbase₁⟩ := rationalConfiguration_exists_functionFieldBoundaryPrime k κ s Ω₁ p₁
  obtain ⟨Q₂, hQ₂, hbase₂⟩ := rationalConfiguration_exists_functionFieldBoundaryPrime k κ t Ω₂ p₂
  let : Q₁.IsMaximal := hQ₁
  let : Q₂.IsMaximal := hQ₂
  obtain ⟨d, hd⟩ := rationalConfiguration_marked_metabelian_inertia_conjugacy
    k κ s t hs ht Ω₁ Ω₂ ell Φ hΦ p₁ p₂ hp
  refine ⟨Q₁, Q₂, hQ₁, hQ₂, hbase₁, hbase₂, d, hd, ?_⟩
  let σ₁ : Γ₁ → A := rationalConfigurationNamedKummerCharacter k κ s Ω₁ n w₁
  let σ₂ : Γ₂ → A := rationalConfigurationNamedKummerCharacter k κ t Ω₂ n w₂
  have hσ₁ : (fun g : Γ₁ => c₁ (m₁ g)) = σ₁ := funext hc₁
  have hσ₂ : (fun g : Γ₂ => c₂ (m₂ g)) = σ₂ := funext hc₂
  have heq := congrArg₂ (fun ψ₁ ψ₂ =>
    MarkedPointedCoverPlaceFiberCorrespondence Ω₁ Ω₂ W₁ W₂ A x₁ x₂ m₁ m₂
      ψ₁ ψ₂ e a v₁ v₂ Q₁ Q₂ d) hσ₁ hσ₂
  apply heq.mp
  apply exists_markedPointedCoverPlaceFiber_equiv Ω₁ Ω₂ W₁ W₂ A x₁ x₂
    m₁ m₂ c₁ c₂ htor₁ htor₂ e a hpow v₁ v₂ Q₁ Q₂ d
  change (((Q₁.inertia Gal(Ω₁/U₁.functionField)).map
      (m₁.comp (absoluteGenericGaloisToFundamentalGroup U₁ Ω₁))).map e.toMonoidHom).map
      (MulAut.conj d).toMonoidHom = (Q₂.inertia Gal(Ω₂/U₂.functionField)).map
        (m₂.comp (absoluteGenericGaloisToFundamentalGroup U₂ Ω₂))
  let abs₁ := absoluteGenericGaloisToFundamentalGroup U₁ Ω₁
  let abs₂ := absoluteGenericGaloisToFundamentalGroup U₂ Ω₂
  let I₁ := Q₁.inertia Gal(Ω₁/U₁.functionField)
  let I₂ := Q₂.inertia Gal(Ω₂/U₂.functionField)
  have hm₁ : I₁.map (m₁.comp abs₁) = rationalConfigurationMetabelianInertia k κ s Ω₁ ell p₁ :=
    (Subgroup.map_map I₁ m₁ abs₁).symm.trans (congrArg (fun H : Subgroup Γ₁ => H.map m₁) hbase₁)
  have hm₂ : I₂.map (m₂.comp abs₂) = rationalConfigurationMetabelianInertia k κ t Ω₂ ell p₂ :=
    (Subgroup.map_map I₂ m₂ abs₂).symm.trans (congrArg (fun H : Subgroup Γ₂ => H.map m₂) hbase₂)
  exact (congrArg (fun H => (H.map e.toMonoidHom).map (MulAut.conj d).toMonoidHom) hm₁).trans
    (hd.trans hm₂.symm)

end AnabelianGeometry.WeightFiltration
