/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Topology.FieldIsomorphismClosure
public import Nyll.GaloisCohomology.Topology.GaloisConjugation
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # Galois conjugation along a chosen isomorphism of closures -/

@[expose] public section

noncomputable section

namespace GaloisCohomology

universe u v w z

variable {K : Type u} {F : Type v} [Field K] [Field F] (Φ : K ≃+* F)

section SuppliedGalois

variable {Ω₁ : Type w} {Ω₂ : Type z} [Field Ω₁] [Field Ω₂]
  [Algebra K Ω₁] [Algebra F Ω₂]
  (a : Ω₁ ≃+* Ω₂)
  (ha : ∀ x : K, a (algebraMap K Ω₁ x) = algebraMap F Ω₂ (Φ x))

include ha in
/-- The inverse supplied closure map retains the inverse original
coefficient map. -/
theorem suppliedFieldIso_symm_algebraMap (x : F) :
    a.symm (algebraMap F Ω₂ x) = algebraMap K Ω₁ (Φ.symm x) := by
  apply a.injective
  rw [a.apply_symm_apply, ha, Φ.apply_symm_apply]

/-- Conjugation by the specified closure isomorphism is a continuous
isomorphism of the original Galois groups, including their Krull topology. -/
def suppliedFieldIsoGaloisEquiv : Gal(Ω₁/K) ≃ₜ* Gal(Ω₂/F) := by
  let f : Gal(Ω₁/K) ≃* Gal(Ω₂/F) :=
    { toFun := fun σ =>
        { toRingEquiv := a.symm.trans (σ.toRingEquiv.trans a)
          commutes' := fun x => by
            change a (σ (a.symm (algebraMap F Ω₂ x))) = algebraMap F Ω₂ x
            rw [suppliedFieldIso_symm_algebraMap Φ a ha, σ.commutes, ha,
              Φ.apply_symm_apply] }
      invFun := fun σ =>
        { toRingEquiv := a.trans (σ.toRingEquiv.trans a.symm)
          commutes' := fun x => by
            change a.symm (σ (a (algebraMap K Ω₁ x))) = algebraMap K Ω₁ x
            rw [ha, σ.commutes, ← ha, a.symm_apply_apply] }
      left_inv := fun σ => by
        apply AlgEquiv.ext
        intro x
        change a.symm (a (σ (a.symm (a x)))) = σ x
        rw [a.symm_apply_apply, a.symm_apply_apply]
      right_inv := fun σ => by
        apply AlgEquiv.ext
        intro x
        change a (a.symm (σ (a (a.symm x)))) = σ x
        rw [a.apply_symm_apply, a.apply_symm_apply]
      map_mul' := fun σ τ => by
        apply AlgEquiv.ext
        intro x
        change a (σ (τ (a.symm x))) =
          a (σ (a.symm (a (τ (a.symm x)))))
        rw [a.symm_apply_apply] }
  exact
    { f with
      continuous_toFun :=
        RamificationTheory.Field.absoluteGaloisGroup.semilinear_conjugation_continuous
          Φ a ha f.toMonoidHom (fun _ => rfl)
      continuous_invFun :=
        RamificationTheory.Field.absoluteGaloisGroup.semilinear_conjugation_continuous
          Φ.symm a.symm (suppliedFieldIso_symm_algebraMap Φ a ha)
          f.symm.toMonoidHom (fun _ => rfl) }

/-- The supplied Galois comparison is the literal conjugation by the
specified closure map. -/
theorem suppliedFieldIsoGaloisEquiv_apply (σ : Gal(Ω₁/K)) (x : Ω₂) :
    suppliedFieldIsoGaloisEquiv Φ a ha σ x = a (σ (a.symm x)) := rfl

end SuppliedGalois

section NativeCoordinates

variable {Ω₁ : Type w} {Ω₂ : Type z} [Field Ω₁] [Field Ω₂]
  [Algebra K Ω₁] [Algebra F Ω₂]
  (a : Ω₁ ≃+* Ω₂)
  (e₁ : SeparableClosure K ≃ₐ[K] Ω₁) (e₂ : SeparableClosure F ≃ₐ[F] Ω₂)

/-- Native-coordinate conjugation recovers the same original Galois
comparison after returning to the supplied separable closures. -/
theorem suppliedFieldIsoGaloisEquiv_nativeCoordinates
    (ha : ∀ x, a (algebraMap K Ω₁ x) = algebraMap F Ω₂ (Φ x))
    (σ : Gal(Ω₁/K)) :
    AlgEquiv.autCongr e₂
        (suppliedFieldIsoGaloisEquiv Φ (nativeClosureEquivOfSupplied a e₁ e₂)
          (nativeClosureEquivOfSupplied_algebraMap Φ a e₁ e₂ ha)
          ((AlgEquiv.autCongr e₁).symm σ)) =
      suppliedFieldIsoGaloisEquiv Φ a ha σ := by
  apply AlgEquiv.ext
  intro x
  change e₂ (e₂.symm (a (e₁ (e₁.symm (σ
    (e₁ (e₁.symm (a.symm (e₂ (e₂.symm x)))))))))) = a (σ (a.symm x))
  simp only [AlgEquiv.apply_symm_apply]

end NativeCoordinates

end GaloisCohomology
