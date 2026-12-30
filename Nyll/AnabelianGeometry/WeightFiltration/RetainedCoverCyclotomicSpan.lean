/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.CyclotomicCommonLiftFiniteBase

/-!
# Cyclotomic common lifts on retained coefficient quotients

The common-lift argument only needs the cyclotomic equation after passing to its coefficient
group. In particular the roots map may take values in the abelianization of a cover retained
by an ambient metabelian quotient. There is no requirement to lift that map to the full
geometric fundamental group.
-/

@[expose] public section

noncomputable section

open EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.WeightFiltration

/-- A cyclotomic equation in the retained coefficient group supplies the
intrinsic weight test over the actual finite coefficient field. -/
theorem retainedCandidate_mem_openCyclotomicSpan_over_finite_base
    (k E κ : Type*) [Field k] [Field E] [Field κ]
    [Algebra k E] [Algebra E κ] [Algebra k κ] [IsScalarTower k E κ]
    [IsAlgClosed κ] [IsSepClosure k κ] [IsSepClosure E κ]
    {P C A : Type*}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C] [T2Space C]
    [Group A]
    (p : P →ₜ* Gal(κ/k)) (q : C →ₜ* Gal(κ/E)) (hq : Function.Surjective q)
    (coverMap : C →ₜ* P) (H : OpenSubgroup P)
    (hrange : coverMap.toMonoidHom.range = (H : Subgroup P))
    (α : Gal(κ/k))
    (hlabel : ∀ γ : C,
      (q γ).restrictScalars k = α * p (coverMap γ) * α⁻¹)
    (J : ClosedSubgroup P)
    (hN : IsOpen (((Subgroup.normalizer (J : Set P)).map p.toMonoidHom :
      Subgroup Gal(κ/k)) : Set Gal(κ/k)))
    (psi : (primeToRootsSystem κ κ).inverseLimit →* A)
    (rho : Gal(κ/E) → A → A)
    (hcycl : ∀ δ : C, coverMap δ ∈ Subgroup.normalizer (J : Set P) → ∀ t,
      psi (primeToRootsCoefficientMap κ κ (p (coverMap δ)).toRingHom t) =
        rho (q δ) (psi t))
    (t : (primeToRootsSystem κ κ).inverseLimit) :
    psi t ∈ openCyclotomicSpan
      (fun σ : Gal(κ/E) => primeToRootsCoefficientMap κ κ σ.toRingHom) rho := by
  obtain ⟨K₀, hK₀⟩ := exists_open_commonLift_in_cover_and_normalizer p J H hN
  let D : OpenSubgroup C := K₀.comap (p.comp coverMap).toMonoidHom
    (p.continuous_toFun.comp coverMap.continuous_toFun)
  have hqopen : IsOpenMap q :=
    q.toMonoidHom.isOpenMap_of_sigmaCompact hq q.continuous_toFun
  let K : OpenSubgroup Gal(κ/E) :=
    ⟨(D : Subgroup C).map q.toMonoidHom, hqopen _ D.isOpen⟩
  have heq : ∀ σ ∈ K, ∀ r,
      psi (primeToRootsCoefficientMap κ κ σ.toRingHom r) = rho σ (psi r) := by
    intro σ hσ r
    obtain ⟨δ₀, hδ₀, hδ₀σ⟩ := hσ
    have hδ₀K : p (coverMap δ₀) ∈ K₀ := hδ₀
    obtain ⟨γ, hγH, hγN, hγlabel⟩ := hK₀ (p (coverMap δ₀)) hδ₀K
    have hγrange : γ ∈ coverMap.toMonoidHom.range := by
      rw [hrange]
      exact hγH
    obtain ⟨δ, hδ⟩ := hγrange
    change coverMap δ = γ at hδ
    have hsame : p (coverMap δ) = p (coverMap δ₀) :=
      (congrArg p hδ).trans hγlabel
    have hqδ : q δ = σ := by
      have hrestrict : (q δ).restrictScalars k = (q δ₀).restrictScalars k := by
        rw [hlabel δ, hlabel δ₀, hsame]
      have hqeq : q δ = q δ₀ := by
        apply AlgEquiv.ext
        intro a
        exact congrArg (fun v : Gal(κ/k) => v a) hrestrict
      exact hqeq.trans hδ₀σ
    have hcoeff : primeToRootsCoefficientMap κ κ σ.toRingHom r =
        primeToRootsCoefficientMap κ κ (p γ).toRingHom r := by
      have h := primeToRootsCoefficientMap_conjugate κ κ α.toRingEquiv
        (p γ).toRingEquiv r
      have hlabelδ : σ.restrictScalars k = α * p γ * α⁻¹ := by
        rw [← hqδ, hlabel δ, hδ]
      change primeToRootsCoefficientMap κ κ (σ.restrictScalars k).toRingHom r = _
      rw [hlabelδ]
      exact h
    have hδN : coverMap δ ∈ Subgroup.normalizer (J : Set P) := by
      rw [hδ]
      exact hγN
    calc
      psi (primeToRootsCoefficientMap κ κ σ.toRingHom r) =
          psi (primeToRootsCoefficientMap κ κ (p (coverMap δ)).toRingHom r) := by
        rw [hδ, hcoeff]
      _ = rho (q δ) (psi r) := hcycl δ hδN r
      _ = rho σ (psi r) := congrArg (fun τ => rho τ (psi r)) hqδ
  have hrangePsi : psi.range ≤
      openCyclotomicSpan
        (fun σ : Gal(κ/E) => primeToRootsCoefficientMap κ κ σ.toRingHom) rho :=
    le_iSup_of_le K (le_iSup_of_le psi (le_iSup_of_le heq le_rfl))
  exact hrangePsi ⟨t, rfl⟩

end AnabelianGeometry.WeightFiltration
