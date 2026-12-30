/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Centralizer
public import Nyll.NeukirchUchida.OpenTranslation

/-! # Local descent from an arbitrary open subgroup -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory IntermediateField

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsSepClosure K A]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Even the centralizer of any open subgroup is trivial. -/
theorem centralizer_open (U : OpenSubgroup Gal(A/K)) (σ : A ≃+* A)
    (h : ∀ g ∈ U, ∀ x : A, σ (g x) = g (σ x)) : σ = RingEquiv.refl A := by
  obtain ⟨F, hF, hf⟩ := (krullTopology_mem_nhds_one_iff K A _).mp (U.isOpen.mem_nhds U.one_mem)
  let := finiteExtensionSpectralNormedField K F
  let := finiteExtensionSpectralValuativeRel K F
  have := finiteExtensionSpectralIsNonarchimedeanLocalField K F
  have : Algebra.IsSeparable K A := IsSepClosure.separable
  have : IsSepClosure F A := ⟨IsSepClosure.sep_closed K,
    Algebra.isSeparable_tower_top_of_isSeparable K F A⟩
  apply centralizer_eq_refl (K := F)
  intro g
  exact h (g.restrictScalars K) (hf ((mem_fixingSubgroup_iff _ _).mpr fun x hx ↦
    g.commutes (⟨x, hx⟩ : F)))

/-- Realization on one open subgroup suffices, even when it is not normal. -/
theorem realization_of_open {L B : Type*} [Field L] [Field B] [Algebra L B]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (e : B ≃+* A) (U : OpenSubgroup Gal(A/K))
    (he : ∀ g ∈ U, ∀ b : B, φ g b = e.symm (g (e b))) (g : Gal(A/K)) (b : B) :
    φ g b = e.symm (g (e b)) := by
  obtain ⟨J, σ, hc, hσ⟩ := translate_centralizes φ e U he g
  rw [centralizer_open J σ hc] at hσ
  exact e.eq_symm_apply.mpr (hσ b)

end Nyll.NeukirchUchida.Local
