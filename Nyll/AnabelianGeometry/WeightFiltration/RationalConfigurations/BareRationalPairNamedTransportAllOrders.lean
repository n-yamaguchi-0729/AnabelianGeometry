/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.SchemeTheory.FunctionFields.RatFuncScalarAction
public import Nyll.AnabelianGeometry.WeightFiltration.RationalConfigurations.BareRationalPairNamedTransport
public import Nyll.JacobianVarieties.Kummer.RationalConfigurationPairKummerAllOrders
public import Nyll.AlgebraicCurves.FunctionFields.Rational.InstIsCurveOverRatFunc

/-! # Full arithmetic and geometric orders in named cover transport

All arithmetic and geometric orders, as well as both units, are retained for the original pair
functions. The geometric equivalence, puncture equivalence, functions, primes,
and ambient points are selected once and reused throughout the construction.
The original geometric transport API remains available unchanged.
-/

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicCurve AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace EtaleFundamentalGroups.Inertia
open scoped RatFunc
attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] Classical.propDecidable

open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups.Cohomology
open SchemeTheory ProCGroups.Abelian
open scoped FintypeCatDiscrete
attribute [local instance]
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  rationalConfigurationGeometricField_scalarTower
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower

attribute [local instance 2000] RatFunc.algebraSMul

/-- The same functions over k provide both actual arithmetic covers and the
geometric named cover comparison, for all exponents and the same eΔ and σ. -/
theorem bare_rationalConfiguration_pair_namedCoverTransport_with_all_orders
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card) (ht : 3 ≤ t.card)
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω₂]
    (eP : rationalConfigurationArithmeticGroup k κ s Ω₁ ≃ₜ*
      rationalConfigurationArithmeticGroup k κ t Ω₂)
    (hP : ∀ γ,
      arithmeticFundamentalGroupHom k κ ((rationalConfigurationOpen t).ι ≫ π k 1)
        (rationalConfigurationArithmeticBasePoint k κ t Ω₂) (eP γ) =
      arithmeticFundamentalGroupHom k κ ((rationalConfigurationOpen s).ι ≫ π k 1)
        (rationalConfigurationArithmeticBasePoint k κ s Ω₁) γ) :
    ∃ eΔ : rationalConfigurationGeometricGroup k κ s Ω₁ ≃ₜ*
        rationalConfigurationGeometricGroup k κ t Ω₂,
      (∀ v, rationalConfigurationGeometricInclusion k κ t Ω₂ (eΔ v) =
        eP (rationalConfigurationGeometricInclusion k κ s Ω₁ v)) ∧
      ∃ σ : s ≃ t,
        (∀ p : s, ∃ a : rationalConfigurationGeometricGroup k κ t Ω₂,
          (rationalConfigurationChosenInertia k κ s Ω₁
            (rationalConfigurationBoundaryPlace k κ s p)).map eΔ.toMonoidHom =
          (rationalConfigurationChosenInertia k κ t Ω₂
            (rationalConfigurationBoundaryPlace k κ t (σ p))).map
              (MulAut.conj a).toMonoidHom) ∧
        ∀ a b : s,
          ∃ Vs₀ Vsinf : (projectiveLineRatFuncModel k).openBoundaryPlaces
              (rationalConfigurationOpen s).ι,
          ∃ Vt₀ Vtinf : (projectiveLineRatFuncModel k).openBoundaryPlaces
              (rationalConfigurationOpen t).ι,
          ∃ f g : RatFunc k, f ≠ 0 ∧ g ≠ 0 ∧
          (∀ V : Place k (RatFunc k),
            V.ord f = (if V = Vs₀.val then 1 else 0) -
              (if V = Vsinf.val then 1 else 0)) ∧
          (∀ V : Place k (RatFunc k),
            V.ord g = (if V = Vt₀.val then 1 else 0) -
              (if V = Vtinf.val then 1 else 0)) ∧
          (∀ W : Place κ (RatFunc κ),
            W.ord (algebraMap (RatFunc k) (RatFunc κ) f) =
              (if W = (rationalConfigurationBoundaryPlace k κ s a).val then 1 else 0) -
              (if W = (rationalConfigurationBoundaryPlace k κ s b).val then 1 else 0)) ∧
          (∀ W : Place κ (RatFunc κ),
            W.ord (algebraMap (RatFunc k) (RatFunc κ) g) =
              (if W = (rationalConfigurationBoundaryPlace k κ t (σ a)).val then 1 else 0) -
              (if W = (rationalConfigurationBoundaryPlace k κ t (σ b)).val then 1 else 0)) ∧
          ∀ (n : ℕ+) (hn : IsUnit ((n : ℕ) : κ)),
            ∃ us : Pic0.openKummerUnits k (RatFunc k)
              ((projectiveLineRatFuncModel k).openBoundaryPlaces
                (rationalConfigurationOpen s).ι) n,
            ∃ ut : Pic0.openKummerUnits k (RatFunc k)
              ((projectiveLineRatFuncModel k).openBoundaryPlaces
                (rationalConfigurationOpen t).ι) n,
            ∃ ws : Pic0.openKummerUnits κ (RatFunc κ)
              ((projectiveLineRatFuncModel κ).openBoundaryPlaces
                (rationalConfigurationBaseChangeChart k κ s)) n,
            ∃ wt : Pic0.openKummerUnits κ (RatFunc κ)
              ((projectiveLineRatFuncModel κ).openBoundaryPlaces
                (rationalConfigurationBaseChangeChart k κ t)) n,
              (us.val : RatFunc k) = f ∧ (ut.val : RatFunc k) = g ∧
              (ws.val : RatFunc κ) = algebraMap (RatFunc k) (RatFunc κ) f ∧
              (wt.val : RatFunc κ) = algebraMap (RatFunc k) (RatFunc κ) g ∧
              (∀ x : s, rationalConfigurationNamedResidue k κ s Ω₁ n hn ws
                (rationalConfigurationBoundaryPlace k κ s x) =
                  (if x = a then 1 else 0) - (if x = b then 1 else 0)) ∧
              (∀ p, rationalConfigurationNamedResidue k κ t Ω₂ n hn wt p =
                rationalConfigurationNamedResidue k κ s Ω₁ n hn ws
                  (rationalConfigurationBoundaryPlaceEquiv k κ s
                    (σ.symm ((rationalConfigurationBoundaryPlaceEquiv k κ t).symm p)))) ∧
              RationalConfigurationNamedTransport k κ s t Ω₁ Ω₂ n hn ws wt eΔ := by
  classical
  obtain ⟨eΔ, heΔ, σ, hI⟩ :=
    bare_rationalConfiguration_punctureEquiv k κ s t hs ht Ω₁ Ω₂ eP hP
  refine ⟨eΔ, heΔ, σ, hI, fun a b => ?_⟩
  obtain ⟨Vs₀, Vsinf, f, hf, hfa, hfg, hfs⟩ :=
    rationalConfiguration_exists_pair_openKummerUnits_with_all_orders k κ s a b
  obtain ⟨Vt₀, Vtinf, g, hg, hga, hgg, hgt⟩ :=
    rationalConfiguration_exists_pair_openKummerUnits_with_all_orders k κ t (σ a) (σ b)
  refine ⟨Vs₀, Vsinf, Vt₀, Vtinf, f, g, hf, hg, hfa, hga, hfg, hgg, fun n hn => ?_⟩
  obtain ⟨us, ws, hus, hws, hrs⟩ := hfs n
  obtain ⟨ut, wt, hut, hwt, hrt⟩ := hgt n
  have hvector (x : s) : rationalConfigurationNamedResidue k κ s Ω₁ n hn ws
      (rationalConfigurationBoundaryPlace k κ s x) =
        (if x = a then 1 else 0) - (if x = b then 1 else 0) := by
    rw [rationalConfigurationNamedResidue_eq]
    exact hrs x
  have hres (p : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ t)) :
      rationalConfigurationNamedResidue k κ t Ω₂ n hn wt p =
        rationalConfigurationNamedResidue k κ s Ω₁ n hn ws
          (rationalConfigurationBoundaryPlaceEquiv k κ s
            (σ.symm ((rationalConfigurationBoundaryPlaceEquiv k κ t).symm p))) := by
    rw [rationalConfigurationNamedResidue_eq, rationalConfigurationNamedResidue_eq]
    let x := σ.symm ((rationalConfigurationBoundaryPlaceEquiv k κ t).symm p)
    have hlabel : rationalConfigurationBoundaryPlace k κ t (σ x) = p := by
      exact (congrArg (rationalConfigurationBoundaryPlace k κ t)
        (σ.apply_symm_apply _)).trans
          ((rationalConfigurationBoundaryPlaceEquiv k κ t).apply_symm_apply p)
    have h := hrt (σ x)
    rw [hlabel] at h
    change Multiplicative.toAdd (Pic0.openKummerResidue _ n wt) p =
      Multiplicative.toAdd (Pic0.openKummerResidue _ n ws)
        (rationalConfigurationBoundaryPlace k κ s x)
    exact h.trans (by simpa only [σ.injective.eq_iff] using (hrs x).symm)
  refine ⟨us, ut, ws, wt, hus, hut, hws, hwt, hvector, hres, ?_⟩
  exact rationalConfigurationNamedTransport_of_inertia_and_residues k κ s t hs ht
    Ω₁ Ω₂ n hn ws wt eΔ σ hI hres

end AnabelianGeometry.WeightFiltration
