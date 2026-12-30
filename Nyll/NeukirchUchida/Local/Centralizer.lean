/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Equal
public import Nyll.NeukirchUchida.Local.Mixed
public import Nyll.NeukirchUchida.FixedField
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionTopology

/-! # Rigidity on the separable closure of a nonarchimedean local field -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory IntermediateField

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsSepClosure K A]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (σ : A ≃+* A) (hσ : ∀ (g : Gal(A/K)) (u : A), σ (g u) = g (σ u))

include hσ in
/-- A lift commuting with the absolute Galois group fixes the local base,
regardless of the characteristic or perfection of the field. -/
theorem fixes_base (x : K) : σ (algebraMap K A x) = algebraMap K A x := by
  obtain ⟨τ, he, -⟩ := existsUnique_baseEquiv (ContinuousMulEquiv.refl Gal(A/K)) σ
    (fun g u ↦ σ.eq_symm_apply.mpr (hσ g u))
  rw [he]
  apply congrArg (algebraMap K A)
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with h | rfl
  · have : Fact p.Prime := ⟨h⟩
    exact equal_fixes_base σ hσ τ he p x
  have := CharP.charP_to_charZero K
  exact mixed_fixes_base σ hσ τ he x

include hσ in
/-- Trivial centralizer, obtained by applying base rigidity after a finite
separable extension equipped with the spectral norm. -/
theorem centralizer_eq_refl : σ = RingEquiv.refl A := by
  ext x
  let E := K⟮x⟯
  have : Algebra.IsSeparable K A := IsSepClosure.separable
  have : FiniteDimensional K E := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let := finiteExtensionSpectralNormedField K E
  let := finiteExtensionSpectralValuativeRel K E
  have := finiteExtensionSpectralIsNonarchimedeanLocalField K E
  have : IsSepClosure E A := ⟨IsSepClosure.sep_closed K,
    Algebra.isSeparable_tower_top_of_isSeparable K E A⟩
  exact fixes_base (K := E) σ (fun g ↦ hσ (g.restrictScalars K)) ⟨x, mem_adjoin_simple_self K x⟩

/-- A realization of a Galois isomorphism from a local field is unique,
even without an assumption on ramification groups. -/
theorem realization_unique {L B : Type*} [Field L] [Field B] [Algebra L B]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) {e f : B ≃+* A}
    (he : ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x)))
    (hf : ∀ (g : Gal(A/K)) (x : B), φ g x = f.symm (g (f x))) : e = f := by
  have hid : f.symm.trans e = RingEquiv.refl A := by
    apply centralizer_eq_refl (K := K)
    intro g u
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, ← e.eq_symm_apply,
      ← he, hf, f.apply_symm_apply]
  ext x
  simpa only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply, RingEquiv.refl_apply]
    using DFunLike.congr_fun hid (f x)

end Nyll.NeukirchUchida.Local
