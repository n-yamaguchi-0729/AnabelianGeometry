/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.KernelTransport
import Nyll.ProCGroups.Abelian.FiniteQuotientDescent

/-!
# Recovering maps between the arithmetic quotients

An epimorphism of the total groups descends to their recognized
quotients. An isomorphism descends to an isomorphism. Both satisfy
the original square on elements, so no choice of sections remains.
-/

@[expose] public section

namespace HilbertianFields

open ProCGroups ProCGroups.FiniteGeneration

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace G]
    {Q R : Type*} [Group Q] [TopologicalSpace Q] [T2Space Q] [Group R] [TopologicalSpace R]
    (π : G →ₜ* Q) (ρ : H →ₜ* R) (hπ : Function.Surjective π)
    (hρ : Function.Surjective ρ)

include hπ hρ

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- An epimorphism respecting kernels descends uniquely to a surjection
of the quotients. -/
theorem existsUnique_surjection_of_map_ker_le
    (f : G →ₜ* H) (hf : Function.Surjective f)
    (hk : π.toMonoidHom.ker.map f.toMonoidHom ≤ ρ.toMonoidHom.ker) :
    ∃! φ : Q →ₜ* R, Function.Surjective φ ∧ ∀ x, φ (π x) = ρ (f x) := by
  have hle : π.toMonoidHom.ker ≤ (ρ.comp f).toMonoidHom.ker :=
    fun x hx => hk ⟨x, hx, rfl⟩
  obtain ⟨φ, hφ, hu⟩ := Abelian.existsUnique_continuous_factor_of_ker_le π hπ (ρ.comp f) hle
  have hs : Function.Surjective φ := by
    intro z
    obtain ⟨x, rfl⟩ := hρ.comp hf z
    exact ⟨π x, DFunLike.congr_fun hφ x⟩
  refine ⟨φ, ⟨hs, fun x ↦ DFunLike.congr_fun hφ x⟩, ?_⟩
  intro ψ hψ
  exact hu ψ (by ext x; exact hψ.2 x)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- A continuous isomorphism carrying one kernel onto the other induces
a unique continuous isomorphism of the quotients. -/
theorem existsUnique_equiv_of_map_ker_eq [T2Space R] (e : G ≃ₜ* H)
    (heq : π.toMonoidHom.ker.map e.toMulEquiv.toMonoidHom = ρ.toMonoidHom.ker) :
    ∃! φ : Q ≃ₜ* R, ∀ x, φ (π x) = ρ (e x) := by
  obtain ⟨f, ⟨hs, he⟩, -⟩ := existsUnique_surjection_of_map_ker_le π ρ hπ hρ
    e.toContinuousMonoidHom e.surjective heq.le
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    intro y hy
    obtain ⟨x, rfl⟩ := hπ y
    have hx : e x ∈ ρ.toMonoidHom.ker := (he x).symm.trans hy
    obtain ⟨z, hz, hzx⟩ := heq.ge hx
    exact (congrArg π (e.injective hzx)).symm.trans hz
  have : CompactSpace Q := hπ.compactSpace π.continuous
  let a := MulEquiv.ofBijective f ⟨hi, hs⟩
  have hc : Continuous a.toEquiv := f.continuous
  let φ : Q ≃ₜ* R := ⟨a, hc, hc.homeoOfEquivCompactToT2.continuous_invFun⟩
  refine ⟨φ, he, ?_⟩
  intro ψ hψ
  ext y
  obtain ⟨x, rfl⟩ := hπ y
  exact (hψ x).trans (he x).symm

/-- A surjection descends when the source kernel is topologically
finitely generated and the target kernel is the largest such closed
normal subgroup. The descended homomorphism is again surjective. -/
theorem existsUnique_surjection_of_isGreatest
    (hN : TopologicallyFinitelyGenerated π.toMonoidHom.ker)
    (hM : IsGreatest (finitelyGeneratedClosedNormals H) ρ.toMonoidHom.ker)
    (f : G →ₜ* H) (hf : Function.Surjective f) :
    ∃! φ : Q →ₜ* R, Function.Surjective φ ∧ ∀ x, φ (π x) = ρ (f x) :=
  existsUnique_surjection_of_map_ker_le π ρ hπ hρ f hf
    (map_le_of_isGreatest f hf.denseRange hN hM)

/-- Isomorphisms of total groups uniquely determine isomorphisms
between the quotients by their largest finitely generated closed
normal subgroups. -/
theorem existsUnique_equiv_of_isGreatest [T2Space R]
    (hN : IsGreatest (finitelyGeneratedClosedNormals G) π.toMonoidHom.ker)
    (hM : IsGreatest (finitelyGeneratedClosedNormals H) ρ.toMonoidHom.ker)
    (e : G ≃ₜ* H) :
    ∃! φ : Q ≃ₜ* R, ∀ x, φ (π x) = ρ (e x) :=
  existsUnique_equiv_of_map_ker_eq π ρ hπ hρ e (map_eq_of_isGreatest e hN hM)

end HilbertianFields
