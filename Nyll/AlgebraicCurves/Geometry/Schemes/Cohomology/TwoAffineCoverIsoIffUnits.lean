/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverIsoSectionsOfLinearEquiv

/-! # Isomorphisms in local coordinates

A frame identifies the image of its generator with a unit. Restricting
just the two generators to the overlap determines the coboundary.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

private theorem frame_scalar {X : Scheme.{u}} {L N : X.Modules} (φ : L ≅ N) (U : X.Opens)
    (e : Γ(L, U) ≃ₗ[Γ(X, U)] Γ(X, U)) (d : Γ(N, U) ≃ₗ[Γ(X, U)] Γ(X, U)) :
    ∃ u : Γ(X, U)ˣ, ∀ s, d (φ.hom.app U s) = u.val * e s := by
  let a := d (φ.hom.app U (e.symm 1))
  have action (s : Γ(L, U)) : d (φ.hom.app U s) = a * e s := by
    have eq : e s • e.symm 1 = s := by
      apply e.injective
      rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    calc
      _ = d (φ.hom.app U (e s • e.symm 1)) := congrArg (fun x => d (φ.hom.app U x)) eq.symm
      _ = a * e s := by rw [Modules.Hom.app_smul, map_smul, smul_eq_mul, mul_comm]
  have hu : IsUnit a := by
    refine isUnit_iff_exists_inv.mpr ⟨e (φ.inv.app U (d.symm 1)), ?_⟩
    rw [← action]
    change d ((φ.inv.app U ≫ φ.hom.app U) (d.symm 1)) = 1
    rw [← Modules.Hom.comp_app, φ.inv_hom_id, Modules.Hom.id_app]
    exact d.apply_symm_apply 1
  exact ⟨hu.unit, action⟩

private def frame_change {A M N : Type u} [CommRing A] [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] (e : M ≃ₗ[A] A) (d : N ≃ₗ[A] A) (a : Aˣ) : M ≃ₗ[A] N :=
  (e.trans (LinearEquiv.smulOfUnit a)).trans d.symm

private theorem frame_change_apply {A M N : Type u} [CommRing A] [AddCommGroup M]
    [AddCommGroup N] [Module A M] [Module A N] (e : M ≃ₗ[A] A) (d : N ≃ₗ[A] A)
    (a : Aˣ) (m : M) : d (frame_change e d a m) = a.val * e m :=
  d.apply_symm_apply _

theorem nonempty_iso_iff_exists_units_of_sectionsOf_equiv_lineBundle
    {R : Type u} [CommRing R] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))
    {L L' : X.Modules} (hL : Scheme.Modules.IsInvertible L) (hL' : Scheme.Modules.IsInvertible L')
    (t t' : (𝒱.cover c).A01ˣ)
    (e0 : (𝒱.sectionsOf c L).M0 ≃ₗ[(𝒱.cover c).A0] (𝒱.cover c).A0)
    (e1 : (𝒱.sectionsOf c L).M1 ≃ₗ[(𝒱.cover c).A1] (𝒱.cover c).A1)
    (e01 : (𝒱.sectionsOf c L).M01 ≃ₗ[(𝒱.cover c).A01] (𝒱.cover c).A01)
    (he0 : ∀ x, e01 ((𝒱.sectionsOf c L).r0 x) = (𝒱.cover c).ρ0 (e0 x))
    (he1 : ∀ y, e01 ((𝒱.sectionsOf c L).r1 y) = (t : (𝒱.cover c).A01) * (𝒱.cover c).ρ1 (e1 y))
    (e0' : (𝒱.sectionsOf c L').M0 ≃ₗ[(𝒱.cover c).A0] (𝒱.cover c).A0)
    (e1' : (𝒱.sectionsOf c L').M1 ≃ₗ[(𝒱.cover c).A1] (𝒱.cover c).A1)
    (e01' : (𝒱.sectionsOf c L').M01 ≃ₗ[(𝒱.cover c).A01] (𝒱.cover c).A01)
    (he0' : ∀ x, e01' ((𝒱.sectionsOf c L').r0 x) = (𝒱.cover c).ρ0 (e0' x))
    (he1' : ∀ y, e01' ((𝒱.sectionsOf c L').r1 y) = (t' : (𝒱.cover c).A01) * (𝒱.cover c).ρ1 (e1' y))
      :
    Nonempty (L ≅ L') ↔
      ∃ (a0 : (𝒱.cover c).A0ˣ) (a1 : (𝒱.cover c).A1ˣ),
        (t' : (𝒱.cover c).A01) =
          (𝒱.cover c).ρ0 (a0 : (𝒱.cover c).A0) * t * (𝒱.cover c).ρ1 ((a1⁻¹ : (𝒱.cover c).A1ˣ) :
            (𝒱.cover c).A1) := by
  constructor
  · rintro ⟨φ⟩
    obtain ⟨a, ha⟩ := frame_scalar φ 𝒱.U0 e0 e0'
    obtain ⟨b, hb⟩ := frame_scalar φ 𝒱.U1 e1 e1'
    obtain ⟨u, hu⟩ := frame_scalar φ (𝒱.U0 ⊓ 𝒱.U1) e01 e01'
    let u₀ : (𝒱.cover c).A01ˣ := u
    let a₀ : (𝒱.cover c).A0ˣ := a
    let b₀ : (𝒱.cover c).A1ˣ := b
    have first : u₀.val = (𝒱.cover c).ρ0 a₀.val := by
      let x := e0.symm 1
      have eq : φ.hom.app (𝒱.U0 ⊓ 𝒱.U1) ((𝒱.sectionsOf c L).r0 x) =
          (𝒱.sectionsOf c L').r0 (φ.hom.app 𝒱.U0 x) :=
        PresheafOfModules.naturality_apply φ.hom.val
          (homOfLE (inf_le_left : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0)).op x
      have res := congrArg e01' eq
      erw [hu, he0, he0', ha] at res
      unfold x at res
      erw [e0.apply_symm_apply, map_one, mul_one, mul_one] at res
      exact res
    have second : u₀.val * t.val = t'.val * (𝒱.cover c).ρ1 b.val := by
      let y := e1.symm 1
      have eq : φ.hom.app (𝒱.U0 ⊓ 𝒱.U1) ((𝒱.sectionsOf c L).r1 y) =
          (𝒱.sectionsOf c L').r1 (φ.hom.app 𝒱.U1 y) :=
        PresheafOfModules.naturality_apply φ.hom.val
          (homOfLE (inf_le_right : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U1)).op y
      have res := congrArg e01' eq
      erw [hu, he1, he1', hb] at res
      unfold y at res
      erw [e1.apply_symm_apply, map_one, mul_one, mul_one] at res
      exact res
    refine ⟨a, b, ?_⟩
    erw [← first, second, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  · rintro ⟨a, b, eq⟩
    let u := Units.map (𝒱.cover c).ρ0.toMonoidHom a
    have match_on_overlap : u.val * t.val = t'.val * (𝒱.cover c).ρ1 b.val := by
      rw [eq, mul_assoc _ ((𝒱.cover c).ρ1 _), ← map_mul, Units.inv_mul, map_one, mul_one]
      rfl
    refine 𝒱.nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible c L L' hL hL'
      (frame_change e0 e0' a) (frame_change e1 e1' b) (frame_change e01 e01' u) ?_ ?_
    · intro x
      apply e01'.injective
      rw [frame_change_apply, he0, he0', frame_change_apply, map_mul]
      rfl
    · intro y
      apply e01'.injective
      rw [frame_change_apply, he1, he1', frame_change_apply, map_mul,
        ← mul_assoc, match_on_overlap, mul_assoc]

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
