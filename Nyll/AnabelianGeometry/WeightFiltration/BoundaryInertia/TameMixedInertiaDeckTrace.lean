module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GaloisCovers.FunctionFieldAutomorphisms
public import Nyll.EtaleFundamentalGroups.GeometricFiber.DeckOverComparison
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMixedInertiaCoverChart

/-! # Boundary trace of the original finite deck action -/

public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.PreGaloisCategory EtaleCohomology.Classical
open AnabelianGeometry.FiniteField
open scoped TensorProduct

namespace EtaleFundamentalGroups

/-- Every original deck transformation has an operator on the rational
boundary quotient whose trace counts the fixed places in its actual
function-field realization. The operator intertwines pullback by the
inverse of the original deck map. -/
theorem exists_actualDeck_boundaryTrace
    {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    [Algebra K X.functionField] (W : FiniteEtale X) (hW : IsGalois W) :
    let : IsGalois W := hW
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let F := X.functionField
    let L := W.left.functionField
    let : Algebra F L := finiteEtaleFunctionFieldAlgebra W
    let : FiniteDimensional F L := finiteDimensional_functionField_of_finiteEtale_isConnected W
    let : _root_.IsGalois F L := isGalois_functionField_of_isGalois_finiteEtale W hW
    ∀ [Algebra K L] [IsScalarTower K F L] [IsCurveOver K L] [CompactSpace W.left]
      (S : Set (Place K F)) (N : CurveModel K L)
      (j : W.left ⟶ N.C) [IsOpenImmersion j] (hj : DenseRange j)
      [Finite (N.openBoundaryPlaces j)] [Nonempty (N.openBoundaryPlaces j)]
      (_hfield : ∀ z : L, j.denseFieldMap hj (N.ffEquiv z) = z)
      (_hboundary : N.openBoundaryPlaces j = {v : Place K L | v.restrict F ∈ S})
      (Ω : Type) [Field Ω] [Algebra L Ω] [IsSepClosed Ω] [IsSepClosure L Ω]
      (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))
      (δ : (Aut W)ᵐᵒᵖ),
      let α := finiteEtaleAutOpFunctionFieldMulEquiv W hW δ
      let xi := W.left.genericExtensionMorphism Ω
      let B := ℚ_[ℓ] ⊗[ℤ_[ℓ]] ellAdicBoundarySpace N j ℓ
      ∃ T : Module.End ℚ_[ℓ] B,
        (rationalEllAdicBoundaryMap N j hj xi ℓ hℓ).comp
            (rationalEllAdicCohomologyPullback ℓ δ.unop.asIso.inv.left 1) =
          T.comp (rationalEllAdicBoundaryMap N j hj xi ℓ hℓ) ∧
        LinearMap.trace ℚ_[ℓ] B T =
          (Nat.card (MulAction.fixedBy (Place.galoisPlacePreimage (L := L) S) α) : ℚ_[ℓ]) -
            1 := by
  intro galois integral F L alg dim fieldGalois algK tower curve compact
    S N j hjOpen hj fin nonempty hfield hboundary Ω field algΩ sepClosed sepClosure
    ℓ prime hℓ δ α xi B
  let θ := deckSchemeIso W δ.unop
  let g := SemilinearAut.ofAlgAut (α.restrictScalars K)
  have hg : SemilinearAut.baseAut g = RingEquiv.refl K := rfl
  have hα : θ.hom.functionFieldRingEquivOfIsOpenImmersion.toRingHom = α.toRingHom := by
    change δ.unop.asIso.hom.left.denseFieldMap
      δ.unop.asIso.hom.left.surjective.denseRange = α.toRingHom
    rw [show α = finiteEtaleAutFunctionFieldAlgEquiv W δ.unop from
      finiteEtaleAutOpFunctionFieldMulEquiv_apply W hW δ]
    exact (finiteEtaleAutFunctionFieldAlgEquiv_eq_functionFieldMap W δ.unop).symm
  have hφ (z : L) : θ.hom.functionFieldRingEquivOfIsOpenImmersion
      (j.denseFieldMap hj (N.ffEquiv z)) =
        j.denseFieldMap hj (N.ffEquiv (SemilinearAut.toRingAut g z)) := by
    rw [hfield z, hfield (SemilinearAut.toRingAut g z)]
    exact DFunLike.congr_fun hα z
  have hS (v : Place K L) : v ∈ N.openBoundaryPlaces j ↔
      g • v ∈ N.openBoundaryPlaces j := by
    rw [hboundary]
    change v.restrict F ∈ S ↔ (g • v).restrict F ∈ S
    rw [show (g • v).restrict F = v.restrict F from Place.restrict_ofAlgAut_smul α v]
  let E : N.openBoundaryPlaces j ≃ Place.galoisPlacePreimage (L := L) S :=
    Set.equivOfEq hboundary
  let e : Equiv.Perm (N.openBoundaryPlaces j) :=
    ((MulAction.toPermHom (SemilinearAut K L) (Place K L)) g).subtypePerm
      (fun v => (hS v).symm)
  have haction (v : N.openBoundaryPlaces j) : E (e v) = α • E v :=
    Subtype.ext rfl
  have hcount : Nat.card {v : N.openBoundaryPlaces j // e v = v} =
      Nat.card (MulAction.fixedBy (Place.galoisPlacePreimage (L := L) S) α) := by
    apply Nat.card_congr (E.subtypeEquiv ?_)
    intro v
    change e v = v ↔ α • E v = E v
    rw [← haction, E.injective.eq_iff]
  obtain ⟨T, hT, htrace⟩ :=
    exists_boundaryDeck_trace N j hj θ g hg hφ hS (Ω := Ω) ℓ hℓ
  refine ⟨T, hT, ?_⟩
  rw [show LinearMap.trace ℚ_[ℓ] B T =
    (Nat.card {v : N.openBoundaryPlaces j // e v = v} : ℚ_[ℓ]) - 1 from htrace, hcount]

/-- Two actions on quotient spaces have equal traces when the comparison
of the original spaces preserves the quotient kernels and the actions. -/
theorem boundaryTrace_eq_of_equiv_preserving_kernels
    {K V W B C : Type*} [Field K]
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup B] [AddCommGroup C]
    [Module K V] [Module K W] [Module K B] [Module K C]
    (q : V →ₗ[K] B) (r : W →ₗ[K] C)
    (hq : Function.Surjective q) (hr : Function.Surjective r) (e : V ≃ₗ[K] W)
    (hker : LinearMap.ker q = LinearMap.ker (r.comp e.toLinearMap))
    (u : Module.End K V) (v : Module.End K W)
    (U : Module.End K B) (V' : Module.End K C)
    (hcomp : ∀ x : V, e (u x) = v (e x))
    (hU : q.comp u = U.comp q) (hV' : r.comp v = V'.comp r) :
    LinearMap.trace K B U = LinearMap.trace K C V' := by
  let eq := q.quotKerEquivOfSurjective hq
  let er := (r.comp e.toLinearMap).quotKerEquivOfSurjective (hr.comp e.surjective)
  let ec := Submodule.quotEquivOfEq _ _ hker
  let b := (eq.symm.trans ec).trans er
  have hb (x : V) : b (q x) = r (e x) := by
    change er (ec (eq.symm (q x))) = r (e x)
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
    rfl
  have hB (y : B) : b (U y) = V' (b y) := by
    obtain ⟨x, rfl⟩ := hq y
    have h₁ : q (u x) = U (q x) := DFunLike.congr_fun hU x
    have h₂ : r (v (e x)) = V' (r (e x)) := DFunLike.congr_fun hV' (e x)
    rw [← h₁, hb, hb, hcomp, h₂]
  have hconj : b.conj U = V' := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := b.surjective y
    change b (U (b.symm (b x))) = V' (b x)
    rw [b.symm_apply_apply]
    exact hB x
  rw [← hconj, LinearMap.trace_conj']

end EtaleFundamentalGroups
