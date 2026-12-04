module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMixedInertiaDeckTrace
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMixedInertiaWeightTrace

/-! # Trace comparison for the actual residue maps -/

public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.PreGaloisCategory EtaleCohomology.Classical
open AnabelianGeometry.FiniteField ProCGroups.Abelian
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

universe u v w

/-- An equivalence of the original primary groups preserving the proper kernels
and the pointed inverse deck actions gives equal traces on the actual residue
spaces of the two open covers. -/
theorem actualBoundaryTrace_eq_of_primaryDeckComparison
    {k k' : Type u} {F : Type v} {L : Type w}
    [Field k] [IsAlgClosed k] [Field k'] [IsAlgClosed k']
    [Field F] [Algebra k F] [Algebra.EssFiniteType k F] [IsCurveOver k F]
    [Field L] [Algebra k' L] [Algebra.EssFiniteType k' L] [IsCurveOver k' L]
    (M : CurveModel k F) (N : CurveModel k' L)
    {X Y : Scheme.{u}} [IsIntegral X] [ConnectedSpace X] [CompactSpace X]
    [IsIntegral Y] [ConnectedSpace Y] [CompactSpace Y]
    (jX : X ⟶ M.C) [IsOpenImmersion jX] (hjX : DenseRange jX)
    (jY : Y ⟶ N.C) [IsOpenImmersion jY] (hjY : DenseRange jY)
    {Ω Λ : Type u} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    (xi : Spec (.of Ω) ⟶ X) (eta : Spec (.of Λ) ⟶ Y)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k)) (hℓ' : IsUnit (ℓ : k'))
    (dX : X ⟶ X) (dY : Y ⟶ Y)
    (tX : FiniteEtale.pullback dX ⋙ fiber xi ≅ fiber xi)
    (tY : FiniteEtale.pullback dY ⋙ fiber eta ≅ fiber eta)
    (e : AbelianProPQuotient ℓ (π₁ᵉᵗ(xi)) ≃ₜ* AbelianProPQuotient ℓ (π₁ᵉᵗ(eta)))
    (hkernel : ((AbelianProPQuotient.map ℓ (fundamentalGroupHom jX xi)).toMonoidHom.ker).map
      e.toMonoidHom = (AbelianProPQuotient.map ℓ (fundamentalGroupHom jY eta)).toMonoidHom.ker)
    (hdeck : ∀ a,
      e (AbelianProPQuotient.map ℓ (autHomOfCompIso (FiniteEtale.pullback dX) tX) a) =
        AbelianProPQuotient.map ℓ (autHomOfCompIso (FiniteEtale.pullback dY) tY) (e a)) :
    let qX := rationalEllAdicBoundaryMap M jX hjX xi ℓ hℓ
    let qY := rationalEllAdicBoundaryMap N jY hjY eta ℓ hℓ'
    let BX := ℚ_[ℓ] ⊗[ℤ_[ℓ]] ellAdicBoundarySpace M jX ℓ
    let BY := ℚ_[ℓ] ⊗[ℤ_[ℓ]] ellAdicBoundarySpace N jY ℓ
    ∀ (TX : Module.End ℚ_[ℓ] BX) (TY : Module.End ℚ_[ℓ] BY),
      qX.comp (rationalEllAdicPullback dX ℓ 1) = TX.comp qX →
      qY.comp (rationalEllAdicPullback dY ℓ 1) = TY.comp qY →
      LinearMap.trace ℚ_[ℓ] BX TX = LinearMap.trace ℚ_[ℓ] BY TY := by
  intro qX qY BX BY TX TY hTX hTY
  let : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  let : Smooth N.toBase := SmoothOfRelativeDimension.smooth 1 N.toBase
  let : IsIntegrallyClosed Γ(Spec (.of k), ⊤) := IsIntegrallyClosed.of_equiv
    (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  let : IsIntegrallyClosed Γ(Spec (.of k'), ⊤) := IsIntegrallyClosed.of_equiv
    (Scheme.ΓSpecIso (.of k')).symm.commRingCatIsoToRingEquiv
  let : IsNormalIntegral M.C := IsNormalIntegral.of_stalks M.C
    (fun z => (Smooth.isDomain_and_isIntegrallyClosed_stalk M.toBase z).2)
  let : IsNormalIntegral N.C := IsNormalIntegral.of_stalks N.C
    (fun z => (Smooth.isDomain_and_isIntegrallyClosed_stalk N.toBase z).2)
  let : IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  let : IsLocallyNoetherian N.C := LocallyOfFiniteType.isLocallyNoetherian N.toBase
  obtain ⟨E, hproper, hconj⟩ := exists_rationalH1Equiv_of_primaryDeckComparison
    jX jY xi eta ℓ dX dY tX tY e hkernel hdeck
  have hker : LinearMap.ker qX = LinearMap.ker (qY.comp E.toLinearMap) := by
    ext a
    change a ∈ LinearMap.ker (rationalEllAdicBoundaryMap M jX hjX xi ℓ hℓ) ↔
      E a ∈ LinearMap.ker (rationalEllAdicBoundaryMap N jY hjY eta ℓ hℓ')
    rw [← range_rationalEllAdicPullback_eq_ker_boundaryMap M jX hjX xi ℓ hℓ,
      ← range_rationalEllAdicPullback_eq_ker_boundaryMap N jY hjY eta ℓ hℓ']
    exact hproper a
  exact EtaleFundamentalGroups.boundaryTrace_eq_of_equiv_preserving_kernels qX qY
    (rationalEllAdicBoundaryMap_surjective M jX hjX xi ℓ hℓ)
    (rationalEllAdicBoundaryMap_surjective N jY hjY eta ℓ hℓ') E hker
    (rationalEllAdicPullback dX ℓ 1) (rationalEllAdicPullback dY ℓ 1) TX TY hconj hTX hTY

/-- Equality of the sum-zero residue traces determines the number of fixed
cusp places of the original deck transformations. -/
theorem card_fixed_eq_of_boundaryTrace_eq
    (ℓ : ℕ) [Fact ℓ.Prime] {BX BY : Type*} [AddCommGroup BX] [AddCommGroup BY]
    [Module ℚ_[ℓ] BX] [Module ℚ_[ℓ] BY] {TX : Module.End ℚ_[ℓ] BX} {TY : Module.End ℚ_[ℓ] BY}
    {n m : ℕ} (hX : LinearMap.trace ℚ_[ℓ] BX TX = (n : ℚ_[ℓ]) - 1)
    (hY : LinearMap.trace ℚ_[ℓ] BY TY = (m : ℚ_[ℓ]) - 1)
    (h : LinearMap.trace ℚ_[ℓ] BX TX = LinearMap.trace ℚ_[ℓ] BY TY) : n = m := by
  have hsub := hX.symm.trans (h.trans hY)
  simp only [sub_eq_add_neg] at hsub
  have hcast : (n : ℚ_[ℓ]) = (m : ℚ_[ℓ]) := add_right_cancel hsub
  exact_mod_cast hcast

end AnabelianGeometry.WeightFiltration
