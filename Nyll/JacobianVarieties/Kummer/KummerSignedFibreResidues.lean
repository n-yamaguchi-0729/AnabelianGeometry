/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Kummer.SignedCartierPuncturedCover
public import Nyll.JacobianVarieties.Kummer.KummerSignedLocalEquation
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerBoundaryFrameChange
public import Nyll.AlgebraicCurves.Models.Divisors.KummerSignedLocalOrder
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerRadicandBaseChange

/-! # The signed relative root computes the residue on its actual geometric fibre -/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry AlgebraicCurve CategoryTheory MonoidalCategory TopologicalSpace Opposite
open Scheme.Modules EtaleFundamentalGroups.Kummer
open AlgebraicGeometry.GeneralizedJacobian.RigidifiedLineBundle

namespace AlgebraicCurve.CurveModel

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- At an omitted point, any frame of the actual signed root on a geometric fibre
has residue the signed multiplicity of the two original base-changed Cartier ideals. -/
theorem ord_zmod_nativeSignedCartierFrame
    {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X T U : Scheme.{u}} [IsIntegral X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (n : ℕ+)
    (q : U ⟶ T) {I J : T.IdealSheafData} (hI : I.IsInvertible) (hJ : J.IsInvertible)
    {L : T.Modules} (hL : Scheme.Modules.IsInvertible L) (β : L.tensorPow
      (n : ℕ) ≅ I.invModule ⊗ J.module)
    (avoidI : ∀ y : U, q y ∉ I.support) (avoidJ : ∀ y : U, q y ∉ J.support)
    (g : X ⟶ U) (z : M.C ⟶ T) (hz : g ≫ q = j ≫ z)
    (hI' : (I.comap z).IsInvertible) (hJ' : (J.comap z).IsInvertible) :
    let τ := signedCartierPunctureTrivialization q hI hJ β avoidI avoidJ
    let α := pullbackPowerTrivialization g τ
    ∀ {V : X.Opens} [Nonempty V] {s : Γ(((pullback g).obj ((pullback q).obj L)), V)},
      IsFrameOn s V → ∀ (a : Fˣ),
      (M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion) (a : F) =
        X.germToFunctionField V (kummerFrameRadicand α s) →
      ∀ x : closedPoints M.C,
        ((M.placeOfPoint x).ord (a : F) : ZMod (n : ℕ)) =
          (((M.cartierMultiplicity (J.comap z) hJ' x : ℤ) -
            (M.cartierMultiplicity (I.comap z) hI' x : ℤ)) : ZMod (n : ℕ)) := by
  intro τ α V hV s hs a ha x
  let e := M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion
  let γ := signedCartierCancel hJ β
  obtain ⟨U₀, s₀, t₀, bI, bJ, _, hxU, hs₀, ht₀, eqI, eqJ, hGenI, hGenJ⟩ :=
    exists_signedRootFrames_of_specializes γ hL hI.isInvertible_invModule hJ.isInvertible_invModule
      I.invModuleSection J.invModuleSection (specializes_rfl (x := z x.val))
  rw [hI.zeroSchemeIdeal_invModuleSection] at hGenI
  rw [hJ.zeroSchemeIdeal_invModuleSection] at hGenJ
  have avoidI' (y : U) : q y ∉ (zeroSchemeIdeal I.invModuleSection).support := by
    simpa only [hI.zeroSchemeIdeal_invModuleSection] using avoidI y
  have avoidJ' (y : U) : q y ∉ (zeroSchemeIdeal J.invModuleSection).support := by
    simpa only [hJ.zeroSchemeIdeal_invModuleSection] using avoidJ y
  let V₀ := q ⁻¹ᵁ U₀.val
  let s₁ := pullbackLocalSection q s₀
  let a₀ := kummerFrameRadicand τ s₁
  have hEquation : a₀ * q.app U₀.val bI = q.app U₀.val bJ :=
    signedPowerTrivialization_radicand_mul_pullbackCoefficient q γ
      hI.isInvertible_invModule hJ.isInvertible_invModule I.invModuleSection J.invModuleSection
      avoidI' avoidJ' s₀ t₀ hs₀ ht₀ bI bJ eqI eqJ
  obtain ⟨V₁, hAff, hx₁, hV₁⟩ := exists_isAffineOpen_mem_and_subset (X := M.C)
    (show x.val ∈ z ⁻¹ᵁ U₀.val from hxU)
  let W := j ⁻¹ᵁ V₁
  let : Nonempty V₁ := ⟨⟨x.val, hx₁⟩⟩
  have hj : DenseRange j := j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j
  let : Nonempty W := by
    obtain ⟨y, hy⟩ := hj.exists_mem_open V₁.isOpen ⟨x.val, hx₁⟩
    exact ⟨⟨y, hy⟩⟩
  have hW : W ≤ g ⁻¹ᵁ V₀ := by
    change j ⁻¹ᵁ V₁ ≤ g ⁻¹ᵁ q ⁻¹ᵁ U₀.val
    rw [← Scheme.Hom.comp_preimage, hz, Scheme.Hom.comp_preimage]
    exact (Opens.map j.base).monotone hV₁
  let s₂ := pullbackLocalSection g s₁
  let s₃ := ((pullback g).obj ((pullback q).obj L)).presheaf.map (homOfLE hW).op s₂
  let a₁ := g.appLE V₀ W hW a₀
  have hs₁ : IsFrameOn s₁ V₀ := hs₀.pullbackLocalSection q
  have hs₂ : IsFrameOn s₂ (g ⁻¹ᵁ V₀) := hs₁.pullbackLocalSection g
  have hs₃ : IsFrameOn s₃ W := (hs₂.map (homOfLE hW)).mono hW
  have ha₁ : kummerFrameRadicand α s₃ = a₁ := by
    change kummerFrameRadicand (pullbackPowerTrivialization g τ) s₃ = g.appLE V₀ W hW a₀
    rw [← kummerFrameRadicand_restrict (pullbackPowerTrivialization g τ) hW s₂]
    have ha₂ : kummerFrameRadicand (pullbackPowerTrivialization g τ) s₂ = g.app V₀ a₀ :=
      powerTrivialization_radicand_pullback g τ s₁
    exact congrArg (X.presheaf.map (homOfLE hW).op) ha₂
  obtain ⟨c, hc⟩ := exists_generic_unit_kummerFrameRadicand_eq α hs₃ hs
  have hfield : (a : F) =
      (e.symm (c : X.functionField)) ^ (n : ℕ) * e.symm (X.germToFunctionField W a₁) := by
    apply e.injective
    simp only [map_mul, map_pow, e.apply_symm_apply]
    have hA : e (a : F) = X.germToFunctionField V (kummerFrameRadicand α s) := ha
    exact (hA.trans hc).trans
      (congrArg (fun x => (c : X.functionField) ^ (n : ℕ) * X.germToFunctionField W x) ha₁)
  have hor := M.ord_signedRootEquation_baseChange j q z g hz I J hI' hJ' U₀ ⟨V₁, hAff⟩ hV₁
    x hx₁ bI bJ hGenI hGenJ a₀ hEquation
  have hmod := (M.placeOfPoint x).ord_zmod_eq_of_eq_pow_mul (n : ℕ) (a : F)
    (e.symm (X.germToFunctionField W a₁)) (Units.map e.symm.toMonoidHom c) a.ne_zero hfield
  change (M.placeOfPoint x).ord (e.symm (X.germToFunctionField W a₁)) = _ at hor
  rw [hmod, hor, Int.cast_sub]

end AlgebraicCurve.CurveModel
