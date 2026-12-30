/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.DescendedOriginalAlignedGeometricComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.RelativeCoefficientSpecialization

/-! # The actual geometric abelian comparison across coefficient extension -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups.Tame ProCGroups.Abelian
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

/-- A compatible square of original and completed coefficients induces the
actual equivariant geometric abelian isomorphism on the two aligned generic
points. Both source and target points use the observed arithmetic labels. -/
theorem exists_geometricAbelianEquiv_of_compatibleCoefficientExtensions
    (K E L Ω : Type) [Field K] [Field E] [Field L] [Field Ω]
    [CharZero L] [IsAlgClosed L] [IsAlgClosed Ω]
    [Algebra K E] [Algebra K L] [Algebra L Ω] [Algebra E Ω]
    [IsSepClosure K L] [IsSepClosure E Ω]
    (h : (algebraMap E Ω).comp (algebraMap K E) =
      (algebraMap L Ω).comp (algebraMap K L))
    {C X : Scheme} [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
    (c : C ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (i : X ⟶ C) [IsOpenImmersion i] :
    let f := i ≫ c
    let a := Spec.algebraMap K E
    let b := Spec.algebraMap K L
    let d := Spec.algebraMap E Ω
    let g := Spec.algebraMap L Ω
    let Xₑ := pullback a f
    let fₑ := pullback.fst a f
    let U := pullback d fₑ
    let V := pullback b f
    let _ : IsIntegral V := originalGeometricOpen_isIntegral K L c i
    ∀ [IsIntegral Xₑ] [IsIntegral U] [CompactSpace V]
      [CompactSpace Xₑ] [QuasiSeparatedSpace Xₑ],
    let mₑ := tameGenericMarking E Ω fₑ
    let mₖ := tameGenericMarking K L f
    let _ : Algebra U.functionField (SeparableClosure Xₑ.functionField) := mₑ.fieldAlgebra
    let _ : Algebra V.functionField (SeparableClosure X.functionField) := mₖ.fieldAlgebra
    let x := U.genericExtensionMorphism (SeparableClosure Xₑ.functionField)
    let y := V.genericExtensionMorphism (SeparableClosure X.functionField)
    let A := TopologicalAbelianization (Aut (fiber x))
    let B := TopologicalAbelianization (Aut (fiber y))
    ∃ (P : U ⟶ V) (t : fiber (x ≫ P) ≅ fiber y) (e : A ≃ₜ* B),
      IsPullback (pullback.fst d fₑ) P g (pullback.fst b f) ∧
      P ≫ pullback.snd b f = pullback.snd d fₑ ≫ pullback.snd a f ∧
      (∀ z : A, e z = geometricAbelianMap x y P t z) ∧
      ∀ (τ : Gal(Ω/E)) (σ : Gal(L/K)),
        (∀ z : L, τ (algebraMap L Ω z) = algebraMap L Ω (σ z)) →
        ∀ z : A, e (geometricAbelianGaloisAction E Ω Xₑ fₑ x τ z) =
          geometricAbelianGaloisAction K L X f y σ (e z) := by
  intro f a b d g Xₑ fₑ U V hV hXE hU hVC hXEC hXEQS mₑ mₖ hMA hMB x y A B
  have hbase : d ≫ a = g ≫ b := by
    change Spec.map (CommRingCat.ofHom (algebraMap E Ω)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K E)) =
      Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K L))
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, h]
  obtain ⟨P, hP, hPr, _⟩ := exists_commonCoefficientFibrePullback b a f g d hbase
  have hAct (τ : Gal(Ω/E)) (σ : Gal(L/K))
      (hComm : ∀ z : L, τ (algebraMap L Ω z) = algebraMap L Ω (σ z)) :
      (coefficientBaseChangeIso E Ω fₑ τ).hom ≫ P =
        P ≫ (coefficientBaseChangeIso K L f σ).hom :=
    completedGeometricFibre_inertia_natural K E L Ω f P hP.w.symm hPr σ τ hComm
  let : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  obtain ⟨_, e, t, he, _, hEq, _⟩ := exists_descendedOriginalAlignedGeometricComparison
    (Set.univ : Set ℕ) K E L Ω c i fₑ P hP hAct mₑ mₖ
  exact ⟨P, t, e, hP, hPr, he, hEq⟩

end AnabelianGeometry.WeightFiltration
