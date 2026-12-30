/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.MixedPuncturedCurveReconstruction
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.AffineGeometricCurveNumerics
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MixedGeometricRepresentative
public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr

/-! # The cover isomorphism that realizes the full geometric abelian action -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- Theorem 4.1 on the common full constants of two covers realizes the
abelianization of the actual geometric group equivalence on those covers. -/
theorem exists_numberFieldIso_realizing_fullGeometricAbelianization_of_threeBoundary
    (E K : Type) [Field E] [NumberField E] [Field K] [IsAlgClosed K]
    [Algebra E K] [IsSepClosure E K]
    {C D A B : Scheme} [IsIntegral C] [IsIntegral A] [IsIntegral B] [IsAffine A] [IsAffine B]
    (c : C ⟶ Spec (.of E)) (d : D ⟶ Spec (.of E))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (j : A ⟶ C) (i : B ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
    (hThree : 3 ≤ Nat.card (GeometricBoundaryPoint E K c j)) :
    let e := Spec.algebraMap E K
    let f := j ≫ c
    let g := i ≫ d
    let U := (pullback e f : Scheme)
    let V := (pullback e g : Scheme)
    let hIntU : IsIntegral U := originalGeometricOpen_isIntegral E K c j
    let hIntV : IsIntegral V := originalGeometricOpen_isIntegral E K d i
    let M := tameGenericMarking E K f
    let N := tameGenericMarking E K g
    let Ω := SeparableClosure A.functionField
    let Λ := SeparableClosure B.functionField
    let _ : IrreducibleSpace U := @irreducibleSpace_of_isIntegral U hIntU
    let _ : IrreducibleSpace V := @irreducibleSpace_of_isIntegral V hIntV
    let _ : Algebra U.functionField Ω := M.fieldAlgebra
    let _ : Algebra V.functionField Λ := N.fieldAlgebra
    let x := U.genericExtensionMorphism Ω
    let y := V.genericExtensionMorphism Λ
    let a₀ := x ≫ pullback.snd e f
    let b₀ := y ≫ pullback.snd e g
    let p := arithmeticFundamentalGroupHom E K f a₀
    let q := arithmeticFundamentalGroupHom E K g b₀
    ∀ (r : π₁ᵉᵗ(a₀) ≃ₜ* π₁ᵉᵗ(b₀)) (rG : π₁ᵉᵗ(x) ≃ₜ* π₁ᵉᵗ(y)),
    (∀ z, q (r z) = p z) →
    (∀ z, fundamentalGroupHom (pullback.snd e g) y (rG z) =
      r (fundamentalGroupHom (pullback.snd e f) x z)) →
    ∃ (I : A ≅ B) (hI : I.hom ≫ g = f),
      let Ibar := coefficientBaseChangeSchemeIso e f g I hI
      ∃ t : fiber (x ≫ Ibar.hom) ≅ fiber y,
        geometricAbelianMap x y Ibar.hom t =
          ContinuousMonoidHom.ofClass (TopologicalAbelianization.congr rG) := by
  intro e f g U V hU hV M N Ω Λ hIrrU hIrrV algU algV x y a₀ b₀ p q r rG hr hrG
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  have hKer : p.toMonoidHom.ker.map r.toMonoidHom = q.toMonoidHom.ker := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (hr w).trans hw
    · intro hz
      refine ⟨r.symm z, ?_, r.apply_symm_apply z⟩
      change p (r.symm z) = 1
      rw [← hr, r.apply_symm_apply]
      exact hz
  let sigma : Set ℕ := Set.univ
  have hPrime : ∃ ℓ ∈ sigma, ℓ.Prime := ⟨2, Set.mem_univ 2, Nat.prime_two⟩
  let ψ := arithmeticCongr sigma p.toMonoidHom.ker q.toMonoidHom.ker r hKer
  have hψ (z) : arithmeticProjection sigma q (ψ z) = arithmeticProjection sigma p z :=
    arithmeticCongr_over_base sigma p q r hKer hr z
  let : GeometricallyConnected c := GeometricallyIrreducible.geometricallyConnected c
  let : GeometricallyConnected d := GeometricallyIrreducible.geometricallyConnected d
  have hCard := geometricBoundaryPoint_card_eq_literalComplement E K c j
  obtain ⟨I, ⟨hI, t, hAb⟩, _⟩ :=
    numberFieldMixedCurveReconstruction_of_isSepClosure E K c d j i
      (hCard ▸ hThree) sigma hPrime ψ hψ
  refine ⟨I, hI, t, ?_⟩
  apply TopologicalAbelianization.hom_ext
  intro z
  rw [hAb]
  change geometricAbelianEquivOfMixed E K f g x y sigma ψ hψ
      (TopologicalAbelianization.mk _ z) =
    TopologicalAbelianization.congr rG (TopologicalAbelianization.mk _ z)
  rw [TopologicalAbelianization.congr_apply_mk]
  apply geometricAbelianEquivOfMixed_apply_mk_of_matched_representatives
    E K f g x y sigma ψ hψ z (rG z)
  rw [arithmeticCongr_apply_mk, hrG]

end AnabelianGeometry.ArithmeticIsomorphisms
