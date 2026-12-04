/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.RelativeMixedPointedFamily
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperCompleteGeometricSpecialization

/-! # Coefficient actions on the actual proper geometric specialization -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

/-- The ordinary closed fibre equivalence compares the two pointed
actions using the path induced by the original projection square. -/
theorem inverseClosedFibre_equivariant_of_bijective_projection
    {V C : Scheme} [ConnectedSpace V] (b : V ⟶ C) (Fₛ : V ≅ V) (F : C ≅ C)
    (hs : Fₛ.hom ≫ b = b ≫ F.hom)
    {Λ : Type} [Field Λ] [IsSepClosed Λ] (y : Spec (.of Λ) ⟶ V)
    (tₛ : fiber (y ≫ Fₛ.hom) ≅ fiber y)
    (B : π₁ᵉᵗ(y) ≃ₜ* π₁ᵉᵗ(y ≫ b))
    (hB : ∀ v, B v = fundamentalGroupHom b y v)
    (sigma : Set ℕ) :
    let t := fiberPathOfCommutingSquare b b Fₛ.hom F.hom hs y y tₛ
    let d := FullOuterEquiv.schemeIsoGroupEquiv y y Fₛ (pullbackFiberIso Fₛ.hom y ≪≫ tₛ)
    let u := (MixedAbelianProSigma.mk sigma).comp
      (ContinuousMonoidHom.toContinuousMonoidHom B.symm)
    ∀ z, u (t.conjAut (fundamentalGroupHom F.hom (y ≫ b) z)) =
      MixedAbelianProSigma.congr sigma d (u z) := by
  intro t d u z
  obtain ⟨v, rfl⟩ := B.surjective z
  have hd (a : π₁ᵉᵗ(y)) : d a = tₛ.conjAut (fundamentalGroupHom Fₛ.hom y a) := by
    change FullOuterEquiv.schemeIsoGroupEquiv y y Fₛ (pullbackFiberIso Fₛ.hom y ≪≫ tₛ) a = _
    rw [FullOuterEquiv.schemeIsoGroupEquiv_apply]
    simp only [autHomOfCompIso_apply, Iso.trans_conjAut]
    rfl
  have hsq : t.conjAut (fundamentalGroupHom F.hom (y ≫ b) (B v)) = B (d v) := by
    rw [hB v, hB (d v), hd]
    exact fundamentalGroupHom_comp_conjAut_of_commuting_square b b Fₛ.hom F.hom hs y y tₛ v
  rw [hsq]
  change MixedAbelianProSigma.mk sigma (B.symm (B (d v))) =
    MixedAbelianProSigma.congr sigma d (MixedAbelianProSigma.mk sigma (B.symm (B v)))
  rw [B.symm_apply_apply, B.symm_apply_apply, MixedAbelianProSigma.congr_apply_mk]

/-- The literal completed proper specialization commutes with compatible
coefficient automorphisms up to its closed geometric inner action. No
condition on the residue characteristic or on a boundary is needed. -/
theorem properComplete_mixedSpecialization_equivariant_up_to_inner
    (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [IsSepClosed (IsLocalRing.ResidueField R)]
    {C : Scheme} (f : C ⟶ Spec (.of R)) [IsProper f]
    {k K Ω Λ : Type} [Field k] [IsSepClosed k] [Field K]
    [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    (s : Spec (.of k) ⟶ Spec (.of R)) (ι : IsLocalRing.ResidueField R →+* k)
    (hs : s = Spec.map (CommRingCat.ofHom ι) ≫
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (η : Spec (.of K) ⟶ Spec (.of R))
    [ConnectedSpace (pullback f η : Scheme)] [ConnectedSpace (pullback f s : Scheme)]
    (x : Spec (.of Ω) ⟶ pullback f η) (y : Spec (.of Λ) ⟶ pullback f s)
    (F : C ≅ C) (Fη : pullback f η ≅ pullback f η) (Fₛ : pullback f s ≅ pullback f s)
    (hη : Fη.hom ≫ pullback.fst f η = pullback.fst f η ≫ F.hom)
    (hₛ : Fₛ.hom ≫ pullback.fst f s = pullback.fst f s ≫ F.hom)
    (t : fiber (x ≫ pullback.fst f η) ≅ fiber (y ≫ pullback.fst f s))
    (tη : fiber (x ≫ Fη.hom) ≅ fiber x) (tₛ : fiber (y ≫ Fₛ.hom) ≅ fiber y)
    (sigma : Set ℕ) :
    let sp := MixedAbelianProSigma.map sigma
      (properCompleteGeometricSpecializationHom R f s ι hs η x y t)
    let dη := FullOuterEquiv.schemeIsoGroupEquiv x x Fη (pullbackFiberIso Fη.hom x ≪≫ tη)
    let dₛ := FullOuterEquiv.schemeIsoGroupEquiv y y Fₛ (pullbackFiberIso Fₛ.hom y ≪≫ tₛ)
    ∃ c, ∀ z, sp (MixedAbelianProSigma.congr sigma dη z) =
      c * MixedAbelianProSigma.congr sigma dₛ (sp z) * c⁻¹ := by
  intro sp dη dₛ
  let a := pullback.fst f η
  let b := pullback.fst f s
  let B := fundamentalGroupEquivProperCompleteGeometricClosedFiber R f s ι hs y
  let u := (MixedAbelianProSigma.mk sigma).comp
    (ContinuousMonoidHom.toContinuousMonoidHom B.symm)
  have hRel := inverseClosedFibre_equivariant_of_bijective_projection b Fₛ F hₛ y tₛ B
    (fundamentalGroupEquivProperCompleteGeometricClosedFiber_apply R f s ι hs y) sigma
  exact genericMixedSpecialization_equivariant_up_to_inner
    a b Fη Fₛ F hη hₛ x y t tη tₛ sigma dₛ u hRel sp (fun _ => rfl)

end AnabelianGeometry.WeightFiltration
