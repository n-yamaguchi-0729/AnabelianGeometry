/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverImage

/-! # The induced monodromy labels of a geometric covering component -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace ProCGroups

/-- Taking the geometric subgroup of the actual covering inclusion agrees
with taking the preimage of its original arithmetic image. -/
theorem geometricCover_range_eq_comap
    {A B C D Γ Λ : Type*} [Group A] [Group B] [Group C] [Group D] [Group Γ] [Group Λ]
    (f : A →* B) (i : A →* C) (j : B →* D) (v : C →* D)
    (p : C →* Λ) (q : D →* Γ) (r : Λ →* Γ)
    (hj : Function.Injective j) (hr : Function.Injective r)
    (hi : i.range = p.ker) (hB : j.range = q.ker)
    (h : v.comp i = j.comp f) (hπ : q.comp v = r.comp p) :
    f.range = v.range.comap j := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨i a, DFunLike.congr_fun h a⟩
  · rintro ⟨c, hc⟩
    have hK : q (j x) = 1 := by
      change j x ∈ q.ker
      rw [← hB]
      exact ⟨x, rfl⟩
    have hcK : c ∈ p.ker := by
      change p c = 1
      apply hr
      change (r.comp p) c = r 1
      rw [← hπ, MonoidHom.comp_apply, hc, hK, map_one]
    obtain ⟨a, ha⟩ := hi.symm ▸ hcK
    refine ⟨a, hj ?_⟩
    exact (DFunLike.congr_fun h a).symm.trans ((congrArg v ha).trans hc)

end ProCGroups

namespace ProCGroups

universe u v w

/-- The common arithmetic quotient cuts out the geometric cover by its
geometric kernel. The geometric quotient labels are surjective and
retain the actual geometric cover image. -/
theorem exists_geometricCover_quotientLabels_of_arithmetic
    {S G : Type u} [Group S] [Group G] (f : S →* G)
    {P C R : Type v} {Γ Λ : Type w} [Group P] [Group C] [Group Γ] [Group Λ] [Group R]
    (p : P →* Γ) (pA : C →* Λ) (r : Λ →* Γ) (hr : Function.Injective r)
    (v : C →* P) (m : P →* R) (π : R →* Γ) (hm : Function.Surjective m)
    (hp : p = π.comp m) (hv : p.comp v = r.comp pA)
    (H : Subgroup R) (hRange : v.range = H.comap m)
    (i : S →* C) (j : G →* P)
    (hi : i.range = pA.ker) (hj : j.range = p.ker) (hj' : Function.Injective j)
    (h : v.comp i = j.comp f) :
    ∃ q : G →* π.ker,
      Function.Surjective q ∧
      (∀ z, (q z).val = m (j z)) ∧
      f.range =
        (H.comap π.ker.subtype).comap q := by
  have hProj (z : G) : m (j z) ∈ π.ker := by
    have hz : j z ∈ p.ker := hj ▸ ⟨z, rfl⟩
    change π (m (j z)) = 1
    exact (DFunLike.congr_fun hp (j z)).symm.trans hz
  let q := (m.comp j).codRestrict π.ker hProj
  have hSurj : Function.Surjective q := by
    intro a
    obtain ⟨l, hl⟩ := hm a.val
    have hlp : l ∈ p.ker := by
      change p l = 1
      rw [hp, MonoidHom.comp_apply, hl]
      exact a.property
    obtain ⟨z, hz⟩ := hj.symm ▸ hlp
    exact ⟨z, Subtype.ext ((congrArg m hz).trans hl)⟩
  refine ⟨q, hSurj, fun _ => rfl, ?_⟩
  rw [geometricCover_range_eq_comap f i j v pA p r hj' hr hi hj h hv, hRange]
  rfl

end ProCGroups

namespace AlgebraicGeometry.FiniteEtale

universe u v

/-- The common arithmetic quotient cuts out the geometric cover by its
geometric kernel. The geometric quotient labels are surjective and
retain the actual pointed stabilizer. -/
theorem exists_geometricCover_quotientLabels
    {X : Scheme.{u}} [ConnectedSpace X] (A : FiniteEtale X)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ A.left)
    {P C Γ Λ R : Type v} [Group P] [Group C] [Group Γ] [Group Λ] [Group R]
    (p : P →* Γ) (pA : C →* Λ) (r : Λ →* Γ) (hr : Function.Injective r)
    (v : C →* P) (m : P →* R) (π : R →* Γ) (hm : Function.Surjective m)
    (hp : p = π.comp m) (hv : p.comp v = r.comp pA)
    (H : Subgroup R) (hRange : v.range = H.comap m)
    (i : π₁ᵉᵗ(y) →* C) (j : π₁ᵉᵗ(y ≫ A.hom) →* P)
    (hi : i.range = pA.ker) (hj : j.range = p.ker) (hj' : Function.Injective j)
    (h : v.comp i = j.comp (fundamentalGroupHom A.hom y).toMonoidHom) :
    ∃ q : π₁ᵉᵗ(y ≫ A.hom) →* π.ker,
      Function.Surjective q ∧
      (∀ z, (q z).val = m (j z)) ∧
      MulAction.stabilizer π₁ᵉᵗ(y ≫ A.hom) (liftedFiberPoint A y) =
        (H.comap π.ker.subtype).comap q := by
  have hProj (z : π₁ᵉᵗ(y ≫ A.hom)) : m (j z) ∈ π.ker := by
    have hz : j z ∈ p.ker := hj ▸ ⟨z, rfl⟩
    change π (m (j z)) = 1
    exact (DFunLike.congr_fun hp (j z)).symm.trans hz
  let q := (m.comp j).codRestrict π.ker hProj
  have hSurj : Function.Surjective q := by
    intro a
    obtain ⟨l, hl⟩ := hm a.val
    have hlp : l ∈ p.ker := by
      change p l = 1
      rw [hp, MonoidHom.comp_apply, hl]
      exact a.property
    obtain ⟨z, hz⟩ := hj.symm ▸ hlp
    exact ⟨z, Subtype.ext ((congrArg m hz).trans hl)⟩
  refine ⟨q, hSurj, fun _ => rfl, ?_⟩
  have hMap : pointedFundamentalGroupHom A.hom y (y ≫ A.hom) rfl =
      fundamentalGroupHom A.hom y := by
    apply ContinuousMonoidHom.ext
    intro z
    exact pointedFundamentalGroupHom_apply A.hom y (y ≫ A.hom) rfl z
  have hStab' := pointedFundamentalGroupHom_range_eq_stabilizer A y (y ≫ A.hom) rfl
  rw [hMap] at hStab'
  have hStab : (fundamentalGroupHom A.hom y).toMonoidHom.range =
      MulAction.stabilizer π₁ᵉᵗ(y ≫ A.hom) (liftedFiberPoint A y) := hStab'
  rw [← hStab, ProCGroups.geometricCover_range_eq_comap _ i j v pA p r hj' hr hi hj h hv,
    hRange]
  rfl

end AlgebraicGeometry.FiniteEtale
