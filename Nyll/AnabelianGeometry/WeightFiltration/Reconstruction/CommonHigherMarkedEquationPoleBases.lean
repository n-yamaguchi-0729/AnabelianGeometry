/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CommonAffineCoefficientImage
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedEquationIntegralPoleBasis
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedPoleFunctionsCommonTower
public import Mathlib.RingTheory.Localization.InvSubmonoid

/-! # Higher normalized pole bases for the marked equations -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors

namespace AnabelianGeometry.WeightFiltration

/-- All finite sets of marked equation coefficients admit actual normalized
higher pole bases over one finite coefficient enlargement. Each family keeps
its original generic coefficient bound and its literal normalized functions
at every further scalar extension. -/
theorem exists_common_fg_normalizedPoleBases_for_equations
    (K : Type) [Field K] (T : Subalgebra ℤ K) (hT : T.FG)
    [IsFractionRing T K] {J : Type} [Finite J]
    (X : J → Scheme) (c : ∀ j, X j ⟶ Spec (.of T))
    [∀ j, IsProper (c j)] [∀ j, SmoothOfRelativeDimension 1 (c j)]
    [∀ j, GeometricallyIntegral (c j)]
    (σ : ∀ j, Spec (.of T) ⟶ X j) (hσ : ∀ j, σ j ≫ c j = 𝟙 _)
    [∀ j, Nonempty (markedSectionAfterBaseChange (S := K) (c j) (σ j) (hσ j)).ker.supportComplement]
    (E V : J → Type) [∀ j, Finite (E j)]
    (U : ∀ j, (X j).Opens) (hU : ∀ j, U j = (σ j).ker.supportComplement)
    (equations : ∀ j, E j → MvPolynomial (V j) Γ(X j, U j)) :
    ∃ n : J → ℕ, (∀ j, n j ≠ 0) ∧
      ∃ (S : Subalgebra ℤ K) (hTS : T ≤ S), S.FG ∧ IsFractionRing S K ∧
      let _ : Algebra T S := (Subalgebra.inclusion hTS).toRingHom.toAlgebra
      ∀ j,
        let bS := specMap T S
        let XS := pullback (c j) bS
        let cS := pullback.snd (c j) bS
        let IS := (markedSectionAfterBaseChange (S := S) (c j) (σ j) (hσ j)).ker ^ n j
        let US := IS.supportComplement
        let _ : Module S Γ(IS.invModule, ⊤) := moduleSectionsOfHom cS IS.invModule ⊤
        ∃ (q : ℕ) (basisS : Module.Basis (Fin q) S Γ(IS.invModule, ⊤)) (hIS : IS.IsInvertible),
          let u i := markedPoleSectionFunction IS hIS (basisS i)
          (∀ (Q : Type) [CommRing Q] [Algebra T Q] [Algebra S Q] [IsScalarTower T S Q],
            let bQ := specMap T Q
            let XQ := pullback (c j) bQ
            let cQ := pullback.snd (c j) bQ
            let IQ := (markedSectionAfterBaseChange (S := Q) (c j) (σ j) (hσ j)).ker ^ n j
            let UQ := IQ.supportComplement
            let _ : Module Q Γ(IQ.invModule, ⊤) := moduleSectionsOfHom cQ IQ.invModule ⊤
            ∃ (φ : XQ ⟶ XS) (_hCart : IsPullback φ cQ cS (specMap S Q))
              (_hProj : φ ≫ pullback.fst (c j) bS = pullback.fst (c j) bQ)
              (hOpen : UQ = φ ⁻¹ᵁ US) (hIQ : IQ.IsInvertible)
              (basisQ : Module.Basis (Fin q) Q Γ(IQ.invModule, ⊤)),
              ∀ i, markedPoleSectionFunction IQ hIQ (basisQ i) = φ.appLE US UQ hOpen.le (u i)) ∧
          (let bK := specMap T K
           let XK := pullback (c j) bK
           let cK := pullback.snd (c j) bK
           let πK := pullback.fst (c j) bK
           let IK := (markedSectionAfterBaseChange (S := K) (c j) (σ j) (hσ j)).ker ^ n j
           let UK := IK.supportComplement
           ∃ hOpen : UK = πK ⁻¹ᵁ U j,
             let _ : Algebra K Γ(XK, UK) := algebraOfHom cK UK
             let _ : Module K Γ(IK.invModule, ⊤) := moduleSectionsOfHom cK IK.invModule ⊤
             ∀ (hI : IK.IsInvertible) (basisK : Module.Basis (Fin q) K Γ(IK.invModule, ⊤)),
               let uK i := markedPoleSectionFunction IK hI (basisK i)
               LinearIndependent K uK ∧
                 ∀ e d, πK.appLE (U j) UK hOpen.le
                   ((equations j e).coeff d) ∈ Submodule.span K (Set.range uK)) := by
  have h : U = fun j => (σ j).ker.supportComplement := funext hU
  subst U
  let : Algebra.FiniteType ℤ T := T.fg_iff_finiteType.mp hT
  let : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing ℤ T
  choose n hn r hr q basisA hIA hData using fun j =>
    exists_away_integralNormalizedPoleBasis_for_equations (K := K)
      (c j) (σ j) (hσ j) (equations j)
  let A (j : J) := Localization.Away (r j)
  let toA (j : J) : A j →ₐ[T] K := IsLocalization.Away.liftAlgHom
    (S := A j) (f := Algebra.ofId T K) (r j)
    ((map_ne_zero_iff _ (IsFractionRing.injective T K)).mpr (hr j)).isUnit
  let : ∀ j, Algebra.FiniteType T (A j) := fun j =>
    IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (r j)) (A j)
  obtain ⟨S, hTS, hS, hFrac, e, _⟩ :=
    exists_fg_coefficientRing_containing_algebraImages K T hT A toA
  refine ⟨n, hn, S, hTS, hS, hFrac, ?_⟩
  intro algTS j bS XS cS IS US modS
  let algTA : Algebra T (A j) := inferInstanceAs (Algebra T (Localization.Away (r j)))
  let algAS : Algebra (A j) S := (e j).toRingHom.toAlgebra
  let : Algebra (A j) S := algAS
  let : @IsScalarTower T (A j) S algTA.toSMul algAS.toSMul algTS.toSMul :=
    @IsScalarTower.of_algebraMap_eq T (A j) S _ _ _ algTA algAS algTS
      (fun t => ((e j).commutes t).symm)
  obtain ⟨hScalar, hGeneric⟩ := hData j
  obtain ⟨gS, hCartS, hProjS, hOpenS, hIS, basisS, hNormS⟩ := hScalar S
  refine ⟨q j, basisS, hIS, ?_⟩
  intro u
  refine ⟨?_, hGeneric⟩
  intro Q ringQ algTQ algSQ towerTSQ bQ XQ cQ IQ UQ modQ
  let algAQ : Algebra (A j) Q := ((algebraMap S Q).comp (algebraMap (A j) S)).toAlgebra
  let : Algebra (A j) Q := algAQ
  let : IsScalarTower (A j) S Q := IsScalarTower.of_algebraMap_eq' rfl
  let : @IsScalarTower T (A j) Q algTA.toSMul algAQ.toSMul algTQ.toSMul :=
    @IsScalarTower.of_algebraMap_eq T (A j) Q _ _ _ algTA algAQ algTQ (fun t => by
      change algebraMap T Q t = algebraMap S Q (e j (algebraMap T (A j) t))
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply T S Q])
  obtain ⟨gQ, hCartQ, hProjQ, hOpenQ, hIQ, basisQ, hNormQ⟩ := hScalar Q
  obtain ⟨φ, hCart, hProj, hOpen, hFunctions⟩ :=
    markedPoleFunctions_appLE_commonTower (R := T) (A := A j) (S := S) (Q := Q)
      (c j) (σ j) (hσ j) (n j) gS gQ hProjS hProjQ hCartS.w hCartQ.w hOpenS hOpenQ
  refine ⟨φ, hCart, hProj, hOpen, hIQ, basisQ, fun i => ?_⟩
  exact (hNormQ i).trans ((hFunctions _).symm.trans
    (congrArg (fun z => φ.appLE US UQ hOpen.le z) (hNormS i).symm))

end AnabelianGeometry.WeightFiltration
