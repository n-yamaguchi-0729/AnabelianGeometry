/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAffineParameterSpecialization
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedPoleChartTransport

/-! # Lifting the parameter of a reconstructed marked residue isomorphism -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.TwoAffineOpenCover
open AlgebraicCurves.RelativeDivisors CategoryTheory MvPolynomial

namespace AnabelianGeometry.WeightFiltration

/-- At the already selected place, use the point lift for the original
bounded parameter algebra of a matching to lift the actual reconstructed
residue map. The chart algebra equivalence has the contravariant direction
of the proper residue isomorphism. -/
theorem exists_markedSectionEquiv_lifting_chosenResidueIso_of_spans
    {R A k B C I J I' J' C₀ D₀ M : Type}
    [CommRing R] [CommRing A] [Field k] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra A k] [Algebra R k] [IsScalarTower R A k]
    [Algebra R B] [Algebra R C] [Fintype I] [Fintype J] [Fintype C₀] [Fintype D₀]
    (a : I → B) (b : J → C) (ra : Finset (MvPolynomial I R)) (rb : Finset (MvPolynomial J R))
    {X Y Xₛ Yₛ : Scheme} (c : X ⟶ Spec (.of A)) (d : Y ⟶ Spec (.of A))
    (cs : Xₛ ⟶ Spec (.of k)) (ds : Yₛ ⟶ Spec (.of k)) [IsSeparated cs] [IsSeparated ds]
    (O : X.Opens) (W : Y.Opens) (P : Xₛ ⟶ X) (Q : Yₛ ⟶ Y)
    (T : Xₛ ≅ Yₛ) (hT : T.hom ≫ ds = cs)
    (m : M → (Spec (.of k) ⟶ Xₛ)) (n : M → (Spec (.of k) ⟶ Yₛ))
    (hm : ∀ i, m i ≫ cs = 𝟙 _) (hn : ∀ i, n i ≫ ds = 𝟙 _)
    (hMatch : ∀ i, m i ≫ T.hom = n i) (pole : M) (degree : ℕ)
    (p : {i // i ≠ pole} → B →ₐ[R] R) (q : {i // i ≠ pole} → C →ₐ[R] R)
    (coeffB : MarkedIsomEquationCoefficients (R := R) (C₀ := C₀)
      (markedIsomFirstAlgebraEquation a rb))
    (coeffC : MarkedIsomEquationCoefficients (R := R) (C₀ := D₀)
      (markedIsomSecondAlgebraEquation b ra)) :
    let IB := (m pole).ker ^ degree
    let IC := (n pole).ker ^ degree
    let Oₛ := IB.supportComplement
    let Wₛ := IC.supportComplement
    let _ : Module k Γ(IB.invModule, ⊤) := moduleSectionsOfHom cs IB.invModule ⊤
    let _ : Module k Γ(IC.invModule, ⊤) := moduleSectionsOfHom ds IC.invModule ⊤
    let AB := Γ(X, O)
    let AC := Γ(Y, W)
    let KB := Γ(Xₛ, Oₛ)
    let KC := Γ(Yₛ, Wₛ)
    let _ : Algebra A AB := algebraOfHom c O
    let _ : Algebra A AC := algebraOfHom d W
    let _ : Algebra k KB := algebraOfHom cs Oₛ
    let _ : Algebra k KC := algebraOfHom ds Wₛ
    let _ : Algebra R AB := ((algebraMap A AB).comp (algebraMap R A)).toAlgebra
    let _ : Algebra R AC := ((algebraMap A AC).comp (algebraMap R A)).toAlgebra
    let _ : Algebra A KB := ((algebraMap k KB).comp (algebraMap A k)).toAlgebra
    let _ : Algebra A KC := ((algebraMap k KC).comp (algebraMap A k)).toAlgebra
    let _ : Algebra R KB := ((algebraMap k KB).comp (algebraMap R k)).toAlgebra
    let _ : Algebra R KC := ((algebraMap k KC).comp (algebraMap R k)).toAlgebra
    ∀ (hIB : IB.IsInvertible) (hIC : IC.IsInvertible)
      (basisB : Module.Basis I' k Γ(IB.invModule, ⊤))
      (basisC : Module.Basis J' k Γ(IC.invModule, ⊤))
      (hInsideB : ∀ i : {i // i ≠ pole}, ⊤ ≤ (m i.val) ⁻¹ᵁ Oₛ)
      (hInsideC : ∀ i : {i // i ≠ pole}, ⊤ ≤ (n i.val) ⁻¹ᵁ Wₛ)
      (hP : Oₛ ≤ P ⁻¹ᵁ O) (hQ : Wₛ ≤ Q ⁻¹ᵁ W)
      (gB : B →ₐ[R] AB) (gC : C →ₐ[R] AC) (fB : AB →ₐ[A] KB) (fC : AC →ₐ[A] KC),
      (∀ z, fB z = P.appLE O Oₛ hP z) → (∀ z, fC z = Q.appLE W Wₛ hQ z) →
      Submodule.span k (Set.range (fun i => fB (gB (a i)))) =
        Submodule.span k (Set.range (fun i => markedPoleSectionFunction IB hIB (basisB i))) →
      Submodule.span k (Set.range (fun j => fC (gC (b j)))) =
        Submodule.span k (Set.range (fun j => markedPoleSectionFunction IC hIC (basisC j))) →
      Function.Surjective (aeval (gB ∘ a) : MvPolynomial I A →ₐ[A] AB) →
      Function.Surjective (aeval (gC ∘ b) : MvPolynomial J A →ₐ[A] AC) →
      RingHom.ker (aeval (gB ∘ a) : MvPolynomial I A →ₐ[A] AB).toRingHom =
        Ideal.span (MvPolynomial.map (algebraMap R A) '' (↑ra : Set (MvPolynomial I R))) →
      RingHom.ker (aeval (gC ∘ b) : MvPolynomial J A →ₐ[A] AC).toRingHom =
        Ideal.span (MvPolynomial.map (algebraMap R A) '' (↑rb : Set (MvPolynomial J R))) →
    ∀ (pA : {i // i ≠ pole} → AB →ₐ[A] A) (qA : {i // i ≠ pole} → AC →ₐ[A] A),
      (∀ i z, pA i (gB z) = algebraMap R A (p i z)) →
      (∀ i z, qA i (gC z) = algebraMap R A (q i z)) →
      LinearIndependent A (gB ∘ coeffB.elements) → LinearIndependent A (gC ∘ coeffC.elements) →
    let pₛ : {i : M // i ≠ pole} → Γ(Xₛ, Oₛ) →ₐ[k] k :=
      fun i => @affineMarkedSectionEvaluation k _ Xₛ cs (m i.val) (hm i.val) Oₛ (hInsideB i)
    let qₛ : {i : M // i ≠ pole} → Γ(Yₛ, Wₛ) →ₐ[k] k :=
      fun i => @affineMarkedSectionEvaluation k _ Yₛ ds (n i.val) (hn i.val) Wₛ (hInsideC i)
    (∀ i z, pₛ i (fB (gB z)) = algebraMap R k (p i z)) →
    (∀ i z, qₛ i (fC (gC z)) = algebraMap R k (q i z)) →
    LinearIndependent k (fB ∘ gB ∘ coeffB.elements) →
    LinearIndependent k (fC ∘ gC ∘ coeffC.elements) →
    let D := BoundedMarkedIsomParameterRing a b ra rb p q coeffB coeffC
    (∀ u : D →+* k,
      u.comp (algebraMap R D) = (algebraMap A k).comp (algebraMap R A) →
      ∃ z : D →+* A, z.comp (algebraMap R D) = algebraMap R A ∧
        (algebraMap A k).comp z = u) →
    ∃ (hChart : Oₛ ≤ T.hom ⁻¹ᵁ Wₛ) (F : AC ≃ₐ[A] AB),
      (∀ i z, pA i (F z) = qA i z) ∧
      ∀ z, P.appLE O Oₛ hP (F z) = T.hom.appLE Wₛ Oₛ hChart (Q.appLE W Wₛ hQ z) := by
  intro IB IC Oₛ Wₛ modB modC AB AC KB KC algAB algAC algKB algKC
    rAB rAC aKB aKC rKB rKC hIB hIC basisB basisC hInsideB hInsideC hP hQ
    gB gC fB fC hFB hFC hGB hGC hSurjB hSurjC hKerB hKerC
    pA qA hpA hqA hlib hlic pₛ qₛ hpₛ hqₛ hlibₛ hlicₛ D hLift
  let : IsScalarTower R A AB := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower R A AC := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower R k KB := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower R k KC := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A k KB := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A k KC := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower R A KB := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap k KB (algebraMap R k r) = algebraMap k KB (algebraMap A k (algebraMap R A r))
    rw [IsScalarTower.algebraMap_apply R A k]
  let : IsScalarTower R A KC := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap k KC (algebraMap R k r) = algebraMap k KC (algebraMap A k (algebraMap R A r))
    rw [IsScalarTower.algebraMap_apply R A k]
  obtain ⟨hChart, e, he, hMark, hForward, hInverse⟩ := exists_markedPoleChartAlgEquiv_of_iso
    ds cs T hT n m hn hm hMatch pole degree hIC hIB basisC basisB hInsideC hInsideB
  have hMark' (i : {i // i ≠ pole}) : (qₛ i).comp e.symm.toAlgHom = pₛ i := by
    apply AlgHom.ext
    intro z
    have hz := DFunLike.congr_fun (hMark i) (e.symm z)
    change pₛ i (e (e.symm z)) = qₛ i (e.symm z) at hz
    rw [e.apply_symm_apply] at hz
    exact hz.symm
  have hForwardMap :
      (Submodule.span k (Set.range (fun i => fB (gB (a i))))).map e.symm.toLinearMap ≤
        Submodule.span k (Set.range (fun j => fC (gC (b j)))) := by
    rw [hGB, hGC, Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hInverse i
  have hInverseMap :
      (Submodule.span k (Set.range (fun j => fC (gC (b j))))).map e.toLinearMap ≤
        Submodule.span k (Set.range (fun i => fB (gB (a i)))) := by
    rw [hGB, hGC, Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hForward j
  have hForward' (i : I) : e.symm (fB (gB (a i))) ∈
      Submodule.span k (Set.range (fun j => fC (gC (b j)))) :=
    hForwardMap (Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_range_self i)))
  have hInverse' (j : J) : e (fC (gC (b j))) ∈
      Submodule.span k (Set.range (fun i => fB (gB (a i)))) :=
    hInverseMap (Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_range_self j)))
  have hSections (u : D →ₐ[R] k) : ∃ w : D →ₐ[R] A,
      ((Algebra.ofId A k).restrictScalars R).comp w = u := by
    have hu : u.toRingHom.comp (algebraMap R D) = (algebraMap A k).comp (algebraMap R A) := by
      apply RingHom.ext
      intro r
      change u (algebraMap R D r) = algebraMap A k (algebraMap R A r)
      rw [u.commutes, ← IsScalarTower.algebraMap_apply R A k]
    obtain ⟨w, hw, hwRes⟩ := hLift u.toRingHom hu
    let wA : D →ₐ[R] A := { toRingHom := w, commutes' := RingHom.congr_fun hw }
    exact ⟨wA, AlgHom.toRingHom_injective hwRes⟩
  obtain ⟨E, hE, hERes⟩ := exists_markedAlgEquiv_lifting_residue_of_parameterSections
    a b ra rb p q coeffB coeffC gB gC fB fC hSurjB hSurjC hKerB hKerC
    pA qA hpA hqA hlib hlic pₛ qₛ hpₛ hqₛ hlibₛ hlicₛ hSections e.symm
    hMark' hForward' hInverse'
  refine ⟨hChart.ge, E.symm, ?_, fun z => ?_⟩
  · intro i z
    have hz := DFunLike.congr_fun (hE i) (E.symm z)
    change qA i (E (E.symm z)) = pA i (E.symm z) at hz
    rw [E.apply_symm_apply] at hz
    exact hz.symm
  · have hz := hERes (E.symm z)
    rw [E.apply_symm_apply] at hz
    have hInv : fB (E.symm z) = e (fC z) := by
      rw [hz, e.apply_symm_apply]
    rw [← hFB, ← hFC, ← he]
    exact hInv

/-- A normalized basis presentation gives the same lift from its normalized pole span. -/
theorem exists_markedSectionEquiv_lifting_chosenResidueIso
    {R A k B C I J C₀ D₀ M : Type}
    [CommRing R] [CommRing A] [Field k] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra A k] [Algebra R k] [IsScalarTower R A k]
    [Algebra R B] [Algebra R C] [Fintype I] [Fintype J] [Fintype C₀] [Fintype D₀]
    (a : I → B) (b : J → C) (ra : Finset (MvPolynomial I R)) (rb : Finset (MvPolynomial J R))
    {X Y Xₛ Yₛ : Scheme} (c : X ⟶ Spec (.of A)) (d : Y ⟶ Spec (.of A))
    (cs : Xₛ ⟶ Spec (.of k)) (ds : Yₛ ⟶ Spec (.of k)) [IsSeparated cs] [IsSeparated ds]
    (O : X.Opens) (W : Y.Opens) (P : Xₛ ⟶ X) (Q : Yₛ ⟶ Y)
    (T : Xₛ ≅ Yₛ) (hT : T.hom ≫ ds = cs)
    (m : M → (Spec (.of k) ⟶ Xₛ)) (n : M → (Spec (.of k) ⟶ Yₛ))
    (hm : ∀ i, m i ≫ cs = 𝟙 _) (hn : ∀ i, n i ≫ ds = 𝟙 _)
    (hMatch : ∀ i, m i ≫ T.hom = n i) (pole : M) (degree : ℕ)
    (p : {i // i ≠ pole} → B →ₐ[R] R) (q : {i // i ≠ pole} → C →ₐ[R] R)
    (coeffB : MarkedIsomEquationCoefficients (R := R) (C₀ := C₀)
      (markedIsomFirstAlgebraEquation a rb))
    (coeffC : MarkedIsomEquationCoefficients (R := R) (C₀ := D₀)
      (markedIsomSecondAlgebraEquation b ra)) :
    let IB := (m pole).ker ^ degree
    let IC := (n pole).ker ^ degree
    let Oₛ := IB.supportComplement
    let Wₛ := IC.supportComplement
    let _ : Module k Γ(IB.invModule, ⊤) := moduleSectionsOfHom cs IB.invModule ⊤
    let _ : Module k Γ(IC.invModule, ⊤) := moduleSectionsOfHom ds IC.invModule ⊤
    let AB := Γ(X, O)
    let AC := Γ(Y, W)
    let KB := Γ(Xₛ, Oₛ)
    let KC := Γ(Yₛ, Wₛ)
    let _ : Algebra A AB := algebraOfHom c O
    let _ : Algebra A AC := algebraOfHom d W
    let _ : Algebra k KB := algebraOfHom cs Oₛ
    let _ : Algebra k KC := algebraOfHom ds Wₛ
    let _ : Algebra R AB := ((algebraMap A AB).comp (algebraMap R A)).toAlgebra
    let _ : Algebra R AC := ((algebraMap A AC).comp (algebraMap R A)).toAlgebra
    let _ : Algebra A KB := ((algebraMap k KB).comp (algebraMap A k)).toAlgebra
    let _ : Algebra A KC := ((algebraMap k KC).comp (algebraMap A k)).toAlgebra
    let _ : Algebra R KB := ((algebraMap k KB).comp (algebraMap R k)).toAlgebra
    let _ : Algebra R KC := ((algebraMap k KC).comp (algebraMap R k)).toAlgebra
    ∀ (hIB : IB.IsInvertible) (hIC : IC.IsInvertible)
      (basisB : Module.Basis I k Γ(IB.invModule, ⊤))
      (basisC : Module.Basis J k Γ(IC.invModule, ⊤))
      (hInsideB : ∀ i : {i // i ≠ pole}, ⊤ ≤ (m i.val) ⁻¹ᵁ Oₛ)
      (hInsideC : ∀ i : {i // i ≠ pole}, ⊤ ≤ (n i.val) ⁻¹ᵁ Wₛ)
      (hP : Oₛ ≤ P ⁻¹ᵁ O) (hQ : Wₛ ≤ Q ⁻¹ᵁ W)
      (gB : B →ₐ[R] AB) (gC : C →ₐ[R] AC) (fB : AB →ₐ[A] KB) (fC : AC →ₐ[A] KC),
      (∀ z, fB z = P.appLE O Oₛ hP z) → (∀ z, fC z = Q.appLE W Wₛ hQ z) →
      (∀ i, fB (gB (a i)) = markedPoleSectionFunction IB hIB (basisB i)) →
      (∀ j, fC (gC (b j)) = markedPoleSectionFunction IC hIC (basisC j)) →
      Function.Surjective (aeval (gB ∘ a) : MvPolynomial I A →ₐ[A] AB) →
      Function.Surjective (aeval (gC ∘ b) : MvPolynomial J A →ₐ[A] AC) →
      RingHom.ker (aeval (gB ∘ a) : MvPolynomial I A →ₐ[A] AB).toRingHom =
        Ideal.span (MvPolynomial.map (algebraMap R A) '' (↑ra : Set (MvPolynomial I R))) →
      RingHom.ker (aeval (gC ∘ b) : MvPolynomial J A →ₐ[A] AC).toRingHom =
        Ideal.span (MvPolynomial.map (algebraMap R A) '' (↑rb : Set (MvPolynomial J R))) →
    ∀ (pA : {i // i ≠ pole} → AB →ₐ[A] A) (qA : {i // i ≠ pole} → AC →ₐ[A] A),
      (∀ i z, pA i (gB z) = algebraMap R A (p i z)) →
      (∀ i z, qA i (gC z) = algebraMap R A (q i z)) →
      LinearIndependent A (gB ∘ coeffB.elements) → LinearIndependent A (gC ∘ coeffC.elements) →
    let pₛ : {i : M // i ≠ pole} → Γ(Xₛ, Oₛ) →ₐ[k] k :=
      fun i => @affineMarkedSectionEvaluation k _ Xₛ cs (m i.val) (hm i.val) Oₛ (hInsideB i)
    let qₛ : {i : M // i ≠ pole} → Γ(Yₛ, Wₛ) →ₐ[k] k :=
      fun i => @affineMarkedSectionEvaluation k _ Yₛ ds (n i.val) (hn i.val) Wₛ (hInsideC i)
    (∀ i z, pₛ i (fB (gB z)) = algebraMap R k (p i z)) →
    (∀ i z, qₛ i (fC (gC z)) = algebraMap R k (q i z)) →
    LinearIndependent k (fB ∘ gB ∘ coeffB.elements) →
    LinearIndependent k (fC ∘ gC ∘ coeffC.elements) →
    let D := BoundedMarkedIsomParameterRing a b ra rb p q coeffB coeffC
    (∀ u : D →+* k,
      u.comp (algebraMap R D) = (algebraMap A k).comp (algebraMap R A) →
      ∃ z : D →+* A, z.comp (algebraMap R D) = algebraMap R A ∧
        (algebraMap A k).comp z = u) →
    ∃ (hChart : Oₛ ≤ T.hom ⁻¹ᵁ Wₛ) (F : AC ≃ₐ[A] AB),
      (∀ i z, pA i (F z) = qA i z) ∧
      ∀ z, P.appLE O Oₛ hP (F z) = T.hom.appLE Wₛ Oₛ hChart (Q.appLE W Wₛ hQ z) := by
  intro IB IC Oₛ Wₛ modB modC AB AC KB KC algAB algAC algKB algKC
    rAB rAC aKB aKC rKB rKC hIB hIC basisB basisC hInsideB hInsideC hP hQ
    gB gC fB fC hFB hFC hGB hGC hSurjB hSurjC hKerB hKerC
    pA qA hpA hqA hlib hlic pₛ qₛ hpₛ hqₛ hlibₛ hlicₛ D hLift
  exact exists_markedSectionEquiv_lifting_chosenResidueIso_of_spans
    a b ra rb c d cs ds O W P Q T hT m n hm hn hMatch pole degree p q coeffB coeffC
    hIB hIC basisB basisC hInsideB hInsideC hP hQ gB gC fB fC hFB hFC
    (congrArg (fun z => Submodule.span k (Set.range z)) (funext hGB))
    (congrArg (fun z => Submodule.span k (Set.range z)) (funext hGC))
    hSurjB hSurjC hKerB hKerC pA qA hpA hqA hlib hlic hpₛ hqₛ hlibₛ hlicₛ hLift

end AnabelianGeometry.WeightFiltration
