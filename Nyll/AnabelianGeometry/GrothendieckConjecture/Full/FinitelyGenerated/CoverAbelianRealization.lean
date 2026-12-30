/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.Full.FinitelyGenerated.ThreeStepCoverRealization
public import Nyll.ProCGroups.Abelian.ArithmeticThreeStepCongr

/-! # Realization of the full geometric abelian action over finitely generated fields -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- Over a finitely generated field of characteristic zero, a full marked comparison
and its geometric restriction give a curve isomorphism realizing that restriction on
the full geometric abelianization. Only the source has a hyperbolicity hypothesis.
The proper case and the once-punctured elliptic case are included. -/
theorem exists_finitelyGeneratedIso_realizing_fullGeometricAbelianization_of_hyperbolic
    (k K : Type) [Field k] [CharZero k] [Field.FG k] [Field K]
    [Algebra k K] [IsSepClosure k K] [IsAlgClosed K] [CharZero K]
    {C D X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
    (hHyper : 0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k K c j) : ℤ)) :
    let e := Spec.algebraMap k K
    let f := j ≫ c
    let g := i ≫ d
    let U := (pullback e f : Scheme)
    let V := (pullback e g : Scheme)
    let hIntU : IsIntegral U := originalGeometricOpen_isIntegral k K c j
    let hIntV : IsIntegral V := originalGeometricOpen_isIntegral k K d i
    let M := tameGenericMarking k K f
    let N := tameGenericMarking k K g
    let Ω := SeparableClosure X.functionField
    let Λ := SeparableClosure Y.functionField
    let _ : IrreducibleSpace U := @irreducibleSpace_of_isIntegral U hIntU
    let _ : IrreducibleSpace V := @irreducibleSpace_of_isIntegral V hIntV
    let _ : Algebra U.functionField Ω := M.fieldAlgebra
    let _ : Algebra V.functionField Λ := N.fieldAlgebra
    let x := U.genericExtensionMorphism Ω
    let y := V.genericExtensionMorphism Λ
    let a₀ := x ≫ pullback.snd e f
    let b₀ := y ≫ pullback.snd e g
    let p := arithmeticFundamentalGroupHom k K f a₀
    let q := arithmeticFundamentalGroupHom k K g b₀
    ∀ (r : π₁ᵉᵗ(a₀) ≃ₜ* π₁ᵉᵗ(b₀)) (rG : π₁ᵉᵗ(x) ≃ₜ* π₁ᵉᵗ(y)),
    (∀ z, q (r z) = p z) →
    (∀ z, fundamentalGroupHom (pullback.snd e g) y (rG z) =
      r (fundamentalGroupHom (pullback.snd e f) x z)) →
    ∃ (I : X ≅ Y) (hI : I.hom ≫ g = f),
      let Ibar := coefficientBaseChangeSchemeIso e f g I hI
      ∃ t : fiber (x ≫ Ibar.hom) ≅ fiber y,
        geometricAbelianMap x y Ibar.hom t =
          ContinuousMonoidHom.ofClass (TopologicalAbelianization.congr rG) := by
  intro e f g U V hU hV M N Ω Λ hIrrU hIrrV algU algV x y a₀ b₀ p q r rG hE hrG
  let Φ := arithmeticThreeStepCongr p q r hE
  have hΦ := arithmeticThreeStepCongr_over_base p q r hE
  let R : OverQuotientEquiv (arithmeticThreeStepProjection p).toMonoidHom
      (arithmeticThreeStepProjection q).toMonoidHom := ⟨Φ, hΦ⟩
  have hσ : ∃ ℓ ∈ (Set.univ : Set ℕ), ℓ.Prime := ⟨2, Set.mem_univ 2, Nat.prime_two⟩
  obtain ⟨I, hI, t, ht⟩ := exists_finitelyGeneratedIso_realizing_threeStep_of_hyperbolic
    k K c d j i hHyper Set.univ hσ Φ hΦ
  have hsq := geometricAbelianActionOfThreeStepOuter_mk_of_geometricSquare
    k K f g x y Set.univ R (ContinuousMonoidHom.ofClass rG) (by
      intro z
      change arithmeticThreeStepCongr p q r hE
          (arithmeticThreeStepMk p.ker (fundamentalGroupHom (pullback.snd e f) x z)) =
        arithmeticThreeStepMk q.ker (fundamentalGroupHom (pullback.snd e g) y (rG z))
      rw [arithmeticThreeStepCongr_apply_mk, hrG])
  rw [geometricAbelianActionOfThreeStepOuter_mk] at hsq
  refine ⟨I, hI, t, ?_⟩
  apply ContinuousMonoidHom.ext
  intro z
  exact (ht z).trans (DFunLike.congr_fun hsq z)

end AnabelianGeometry.ArithmeticIsomorphisms
