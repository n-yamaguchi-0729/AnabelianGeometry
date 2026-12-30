/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CommonPoleLocalizationStages
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.IntegralMarkedPolePresentations
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedPoleFunctionsCommonTower

/-! # Simultaneous normalized marked pole presentations on scalar fibres -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors

namespace AnabelianGeometry.WeightFiltration

private theorem away_scalarTower_of_algebraMap_eq {R Q : Type} [CommRing R] [CommRing Q]
    [Algebra R Q] {r : R} [Algebra (Localization.Away r) Q]
    (h : ∀ t, algebraMap R Q t =
      algebraMap (Localization.Away r) Q (algebraMap R (Localization.Away r) t)) :
    IsScalarTower R (Localization.Away r) Q :=
  IsScalarTower.of_algebraMap_eq (R := R) (S := Localization.Away r) (A := Q) h

/-- A finite family of actual affine pole complements has simultaneous
normalized integral presentations after one common coefficient enlargement.
The exponent is the same for every chart, including both sides of every
marked permutation. Each presentation also retains its normalized family
on every later scalar fibre, under the actual chart homomorphism. -/
theorem exists_common_fg_normalizedMarkedPolePresentations_with_scalarFibres
    (K : Type) [Field K] (T : Subalgebra ℤ K) (hT : T.FG)
    [IsFractionRing T K] {J : Type} [Finite J]
    (X : J → Scheme) (c : ∀ j, X j ⟶ Spec (.of T))
    [∀ j, IsProper (c j)] [∀ j, SmoothOfRelativeDimension 1 (c j)]
    [∀ j, GeometricallyIntegral (c j)]
    (σ : ∀ j, Spec (.of T) ⟶ X j) (hσ : ∀ j, σ j ≫ c j = 𝟙 _)
    (hAff : ∀ j, IsAffineOpen (σ j).ker.supportComplement)
    [∀ j, Nonempty (markedSectionAfterBaseChange (S := K) (c j) (σ j) (hσ j)).ker.supportComplement]
    (minimum : J → ℕ) :
    ∃ n : ℕ, n ≠ 0 ∧ (∀ j, minimum j ≤ n) ∧
      ∃ (S : Subalgebra ℤ K) (hTS : T ≤ S), S.FG ∧ IsFractionRing S K ∧
      let _ : Algebra T S := (Subalgebra.inclusion hTS).toRingHom.toAlgebra
      ∀ j, let bS := specMap T S
        let XS := pullback (c j) bS
        let cS := pullback.snd (c j) bS
        let IS := (markedSectionAfterBaseChange (S := S) (c j) (σ j) (hσ j)).ker ^ n
        let US := IS.supportComplement
        let _ : Module S Γ(IS.invModule, ⊤) := moduleSectionsOfHom cS IS.invModule ⊤
        let _ : Algebra S Γ(XS, US) := algebraOfHom cS US
        ∃ (q : ℕ) (basisS : Module.Basis (Fin q) S Γ(IS.invModule, ⊤))
          (hIS : IS.IsInvertible) (rels : Finset (MvPolynomial (Fin q) S)),
          let a i := markedPoleSectionFunction IS hIS (basisS i)
          let f := (aeval a : MvPolynomial (Fin q) S →ₐ[S] Γ(XS, US))
          Function.Surjective f ∧ RingHom.ker f.toRingHom = Ideal.span (↑rels : Set _) ∧
            ∀ (Q : Type) [CommRing Q] [Algebra T Q] [Algebra S Q] [IsScalarTower T S Q],
              let bQ := specMap T Q
              let XQ := pullback (c j) bQ
              let cQ := pullback.snd (c j) bQ
              let IQ := (markedSectionAfterBaseChange (S := Q) (c j) (σ j) (hσ j)).ker ^ n
              let UQ := IQ.supportComplement
              let _ : Module Q Γ(IQ.invModule, ⊤) := moduleSectionsOfHom cQ IQ.invModule ⊤
              let _ : Algebra Q Γ(XQ, UQ) := algebraOfHom cQ UQ
              ∃ (φ : XQ ⟶ XS) (_hCart : IsPullback φ cQ cS (specMap S Q))
                (_hProj : φ ≫ pullback.fst (c j) bS = pullback.fst (c j) bQ)
                (hOpen : UQ = φ ⁻¹ᵁ US) (hIQ : IQ.IsInvertible)
                (basisQ : Module.Basis (Fin q) Q Γ(IQ.invModule, ⊤)),
                let aQ i := markedPoleSectionFunction IQ hIQ (basisQ i)
                let fQ := (aeval aQ : MvPolynomial (Fin q) Q →ₐ[Q] Γ(XQ, UQ))
                (∀ i, aQ i = φ.appLE US UQ hOpen.le (a i)) ∧
                Function.Surjective fQ ∧ RingHom.ker fQ.toRingHom =
                  Ideal.span (MvPolynomial.map (algebraMap S Q) '' (↑rels : Set _)) := by
  classical
  let : Fintype J := Fintype.ofFinite J
  let : Algebra.FiniteType ℤ T := T.fg_iff_finiteType.mp hT
  let : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing ℤ T
  choose N hN using fun j => exists_away_markedPolePresentation_of_affineComplement
    (K := K) (c j) (σ j) (hσ j) (hAff j)
  let H (j : J) := max (N j) (minimum j)
  let n := Finset.univ.sup H + 1
  have hH (j : J) : H j ≤ n :=
    (Finset.le_sup (f := H) (Finset.mem_univ j)).trans (Nat.le_succ _)
  have hn (j : J) : N j ≤ n := (le_max_left _ _).trans (hH j)
  have hn₀ : n ≠ 0 := Nat.succ_ne_zero _
  choose r hr q basisA hIA d hd relations hScalar using fun j => hN j n (hn j) hn₀
  let A (j : J) := Localization.Away (r j)
  let B (j : J) := Localization.Away (d j)
  let ι (j : J) : A j →+* B j :=
    algebraMap (Localization.Away (r j)) (Localization.Away (d j))
  let : ∀ j, Algebra T (B j) := fun j =>
    ((ι j).comp (algebraMap T (A j))).toAlgebra' (fun _ _ => mul_comm _ _)
  obtain ⟨S, hTS, hS, hFrac, e, e₀, hBoth⟩ :=
    exists_common_fg_coefficientRing_of_nestedPoleLocalizations K T hT r hr d hd
  refine ⟨n, hn₀, fun j => (le_max_right _ _).trans (hH j), S, hTS, hS, hFrac, ?_⟩
  intro algTS j bS XS cS IS US modS algS
  let : Algebra (A j) S := (e₀ j).toRingHom.toAlgebra
  let : Algebra (B j) S := (e j).toRingHom.toAlgebra
  let : IsScalarTower T (A j) S :=
    away_scalarTower_of_algebraMap_eq (r := r j) fun t => ((e₀ j).commutes t).symm
  let : IsScalarTower (A j) (B j) S :=
    away_scalarTower_of_algebraMap_eq (r := d j) fun t => (hBoth j t).symm
  obtain ⟨gS, hCartS, hProjS, hOpenS, hIS, basisS, hNormS, hGen, hKer⟩ := hScalar j S
  let rels := (relations j).image (MvPolynomial.map (algebraMap (B j) S))
  refine ⟨q j, basisS, hIS, rels, hGen, ?_, ?_⟩
  · simpa only [rels, Finset.coe_image] using hKer
  · intro Q hRingQ hTQ hSQ hTSQ bQ XQ cQ IQ UQ modQ algQ
    let : Algebra (A j) Q := ((algebraMap S Q).comp (algebraMap (A j) S)).toAlgebra
    let : Algebra (B j) Q := ((algebraMap S Q).comp (algebraMap (B j) S)).toAlgebra
    let : IsScalarTower (A j) S Q := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower (B j) S Q := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower T (A j) Q := away_scalarTower_of_algebraMap_eq (r := r j) fun t => by
      change algebraMap T Q t = algebraMap S Q (e₀ j (algebraMap T (A j) t))
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply T S Q]
    let : IsScalarTower (A j) (B j) Q := away_scalarTower_of_algebraMap_eq (r := d j) fun t =>
      congrArg (algebraMap S Q) (hBoth j t).symm
    obtain ⟨gQ, hCartQ, hProjQ, hOpenQ, hIQ, basisQ, hNormQ, hGenQ, hKerQ⟩ := hScalar j Q
    obtain ⟨φ, hCart, hProj, hOpen, hFunctions⟩ :=
      markedPoleFunctions_appLE_commonTower (R := T) (A := A j) (S := S) (Q := Q)
        (c j) (σ j) (hσ j) n gS gQ hProjS hProjQ hCartS.w hCartQ.w hOpenS hOpenQ
    refine ⟨φ, hCart, hProj, hOpen, hIQ, basisQ, ?_, hGenQ, ?_⟩
    · intro i
      exact (hNormQ i).trans ((hFunctions _).symm.trans
        (congrArg (fun z => φ.appLE US UQ hOpen.le z) (hNormS i).symm))
    · have hMap :
          (MvPolynomial.map (algebraMap S Q) :
            MvPolynomial (Fin (q j)) S → MvPolynomial (Fin (q j)) Q)
            ∘ MvPolynomial.map (algebraMap (B j) S) = MvPolynomial.map (algebraMap (B j) Q) := by
          funext p
          change MvPolynomial.map (algebraMap S Q) (MvPolynomial.map (algebraMap (B j) S) p) = _
          rw [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq (B j) S Q]
      refine hKerQ.trans ?_
      simp only [rels, Finset.coe_image, Set.image_image]
      exact (congrArg (fun f : MvPolynomial (Fin (q j)) (B j) → MvPolynomial (Fin (q j)) Q =>
        Ideal.span (f '' (↑(relations j) : Set (MvPolynomial (Fin (q j)) (B j))))) hMap).symm

end AnabelianGeometry.WeightFiltration
