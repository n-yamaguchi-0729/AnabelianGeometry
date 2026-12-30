/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.FunctionFields.Extensions.InvariantDivisor
public import Nyll.SchemeTheory.FunctionFields.DivisorResidueDegree
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.IntegrallyClosedValuationSubringMemIffNonunitsIff
import Nyll.ValuedFieldTheory.Valuation.Subring.Nonunits

/-! # Invariant divisorial valuations over finite fields -/

public section

universe u

open IsLocalRing

namespace AlgebraicCurve

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

private theorem stable_at_prime (g : Gal(E/k)) {C : Subalgebra k E} (τ : C ≃ₐ[k] C)
    (hτ : ∀ c : C, (τ c : E) = g c) {P : Ideal C} (hp : ∀ c, τ c ∈ P ↔ c ∈ P)
    {V : ValuationSubring E}
    (hv : ∀ x : E, x ∈ V ↔ ∃ c s : C, s ∉ P ∧ x * (s : E) = c) (x : E) :
    g x ∈ V ↔ x ∈ V := by
  rw [hv, hv]
  constructor
  · rintro ⟨c, s, hs, h⟩
    obtain ⟨a, rfl⟩ := τ.surjective c
    obtain ⟨b, rfl⟩ := τ.surjective s
    refine ⟨a, b, mt (hp b).mpr hs, g.injective ?_⟩
    rwa [map_mul, ← hτ, ← hτ]
  · rintro ⟨a, b, hb, h⟩
    refine ⟨τ a, τ b, mt (hp b).mp hb, ?_⟩
    rw [hτ, hτ, ← map_mul, h]

/-- A finite-order automorphism of a function field of positive transcendence
degree over a finite field preserves a nontrivial divisorial valuation. We may
prescribe finitely many functions to be integral at this valuation. -/
theorem exists_invariant_divisorial_valuation [Finite k] [Algebra.EssFiniteType k E]
    (g : Gal(E/k)) {n d : ℕ} (hn : 0 < n) (hg : g ^ n = 1) (hd : Algebra.trdeg k E = ↑(d + 1))
    (s : Set E) (hs : s.Finite) :
    ∃ V : ValuationSubring E, V ≠ ⊤ ∧ s ⊆ V ∧ (∀ x, g x ∈ V ↔ x ∈ V) ∧
      ∃ _ : Algebra k V, IsScalarTower k V E ∧ Algebra.EssFiniteType k (ResidueField V) ∧
        Algebra.trdeg k (ResidueField V) = d := by
  have hpos : Algebra.trdeg k E ≠ 0 := fun h ↦
    d.succ_ne_zero (Nat.cast_eq_zero.mp (hd.symm.trans h))
  obtain ⟨C, hC, he, hc, hsub, τ, hτ, P, hp, hh, hi⟩ :=
    exists_invariant_affine_divisor g hn hg hpos s hs
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  obtain ⟨V, hv, hm, hu, -, e, he'⟩ :=
    IsIntegrallyClosed.exists_valuationSubring_mem_iff_and_nonunits_iff_of_height_eq_one
      (K := E) P hh
  have hne : V ≠ ⊤ := by
    obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Ideal.ne_bot_of_height_eq_one hh)
    exact V.ne_top_of_mem_nonunits ((hu x).mpr hx)
      ((map_ne_zero_iff _ (IsFractionRing.injective C E)).mpr h0)
  let i := ((algebraMap C E).comp (algebraMap k C)).codRestrict V fun a ↦ hm (algebraMap k C a)
  let _ : Algebra k V := i.toAlgebra
  have ht : IsScalarTower k V E := IsScalarTower.of_algebraMap_eq fun a ↦
    IsScalarTower.algebraMap_apply k C E a
  let f : ResidueField V ≃ₐ[k] P.ResidueField := AlgEquiv.ofCommutes e fun a ↦
    (he' (algebraMap k C a) (hm _)).trans (IsScalarTower.algebraMap_apply k C P.ResidueField a).symm
  have : Algebra.EssFiniteType k P.ResidueField := Algebra.EssFiniteType.comp k C P.ResidueField
  exact ⟨V, hne, fun x hx ↦ hm ⟨x, hsub hx⟩, stable_at_prime g τ hτ hi hv, i.toAlgebra, ht,
    Algebra.EssFiniteType.of_surjective f.symm.toAlgHom f.symm.surjective,
    f.trdeg_eq.trans (Ideal.trdeg_residueField_of_height_eq_one P hh hd)⟩

end AlgebraicCurve
