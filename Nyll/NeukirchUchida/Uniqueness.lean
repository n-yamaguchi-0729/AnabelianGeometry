/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.EmbeddingRigidity
public import Nyll.NeukirchUchida.FixedField
public import Nyll.NeukirchUchida.Kummer

/-!
# Uniqueness of a realization in characteristic zero

Kummer theory detects finite valuations in number fields and rational
specializations in positive transcendence degree. Applying the resulting
base-field rigidity to finite extensions gives uniqueness on the closure.
This argument is independent of the existence theorem for number fields.
-/

public section

namespace Nyll.NeukirchUchida

open IntermediateField

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]
    (σ : A ≃+* A) (hσ : ∀ (g : Gal(A/K)) (u : A), σ (g u) = g (σ u))

variable [CharZero K] [Algebra.EssFiniteType ℚ K]

include hσ in
private lemma fixes_base (x : K) : σ (algebraMap K A x) = algebraMap K A x := by
  obtain ⟨τ, hτ, -⟩ := existsUnique_baseEquiv (ContinuousMulEquiv.refl Gal(A/K)) σ
    (fun g u ↦ σ.eq_symm_apply.mpr (hσ g u))
  have hid : RingHom.id K = τ.toRingHom := by
    apply eq_of_kummer
    intro y hy n hn
    have : NeZero n := ⟨hn⟩
    obtain ⟨a, ha, hp⟩ := kummer_centralizer σ hσ n
    obtain ⟨z, hz⟩ := hp y hy
    exact ⟨a, ha, z, (algebraMap K A).injective ((hτ y).symm.trans hz)⟩
  exact (hτ x).trans (congrArg (algebraMap K A) (DFunLike.congr_fun hid x).symm)

include hσ in
/-- The full field automorphism group of the algebraic closure contains no
nontrivial automorphism commuting with the absolute Galois group. -/
theorem centralizer_eq_refl : σ = RingEquiv.refl A := by
  ext x
  let E := K⟮x⟯
  have : Algebra.IsAlgebraic K A := IsAlgClosure.isAlgebraic
  have : FiniteDimensional K E := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : Algebra.EssFiniteType ℚ E := Algebra.EssFiniteType.comp ℚ K E
  have : IsAlgClosure E A :=
    ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) E⟩
  exact fixes_base (K := E) σ (fun g ↦ hσ (g.restrictScalars K)) ⟨x, mem_adjoin_simple_self K x⟩

/-- Two realizations coincide. Only the source of the group isomorphism needs
to come from a finitely generated field of characteristic zero. -/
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
  simpa only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply, RingEquiv.refl_apply] using
    DFunLike.congr_fun hid (f x)

end Nyll.NeukirchUchida
