/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.UniqueUnits

/-! # Decomposition invariance at finite Galois levels of full rank -/

public section

namespace Nyll.NeukirchUchida.Positive

open scoped Pointwise

universe u

section Comap

variable {D A : Type u} {C B : Type*} [Field D] [Field C] [Field A] [Field B]
    [Algebra D A] [Algebra C B] {U : ValuationSubring A} {W : ValuationSubring C}
    {ℓ : ℕ} {ψ : Gal(A/D) ≃ₜ* Gal(B/C)}

/-- Pull back the prime-radical condition by a map normalizing the
transported inertia group. -/
theorem FixesUnitRadicals.comap (h : FixesUnitRadicals ψ U ℓ W)
    (σ : C →+* C) (g : B →+* B)
    (hc : ∀ x, algebraMap C B (σ x) = g (algebraMap C B x))
    (hn : ∀ s ∈ U.inertiaSubgroup D, ∃ t ∈ U.inertiaSubgroup D,
      ∀ z : B, g (ψ s.val z) = ψ t.val (g z)) :
    FixesUnitRadicals ψ U ℓ (W.comap σ) := by
  intro x hx z hz s hs
  obtain ⟨t, ht, he⟩ := hn s hs
  let y := Units.map σ.toMonoidHom x
  have hy : y ∈ W.unitGroup := by
    rw [W.mem_unitGroup_iff]
    exact (W.valuation_comap_isEquiv σ).eq_one_iff_eq_one.mpr hx
  have hp : (g z) ^ ℓ = algebraMap C B y := by
    rw [← map_pow, hz]
    exact (hc x).symm
  exact g.injective ((he z).trans (h y hy (g z) hp t ht))

end Comap

variable {K L : Type*} {D A : Type u} {C B : Type*}
    [Field K] [Field L] [Field D] [Field C] [Field A] [Field B]
    [Algebra K D] [Algebra L C] [Algebra K A] [Algebra L B] [Algebra D A] [Algebra C B]
    [IsScalarTower K D A] [IsScalarTower L C B] [Normal K D] [Normal L C]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) {ψ : Gal(A/D) ≃ₜ* Gal(B/C)}
    (hψ : ∀ s, (ψ s).restrictScalars L = φ (s.restrictScalars K))
    {U : ValuationSubring A} {W : ValuationSubring C}

include hψ in
omit [Normal L C] in
/-- An element of the decomposition group normalizes the transported
inertia of every normal intermediate level. -/
theorem conjugates_level_inertia (g : U.decompositionSubgroup K)
    (s : U.decompositionSubgroup D) (hs : s ∈ U.inertiaSubgroup D) :
    ∃ t ∈ U.inertiaSubgroup D, ∀ z : B, φ g.val (ψ s.val z) = ψ t.val (φ g.val z) := by
  let s' : U.decompositionSubgroup K := ⟨s.val.restrictScalars K, s.property⟩
  let t' := g * s' * g⁻¹
  have ht (x : D) : t'.val (algebraMap D A x) = algebraMap D A x := by
    change g.val (s.val (g.val⁻¹ (algebraMap D A x))) = _
    rw [← AlgEquiv.restrictNormal_commutes g.val⁻¹ D x, s.val.commutes,
      AlgEquiv.restrictNormal_commutes, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  let t : U.decompositionSubgroup D :=
    ⟨AlgEquiv.ofCommutes t'.val.toRingEquiv ht, t'.property⟩
  have hi : (U.inertiaSubgroup K).Normal := by
    unfold ValuationSubring.inertiaSubgroup
    infer_instance
  refine ⟨t, hi.conj_mem s' hs g, fun z ↦ ?_⟩
  have he : (ψ t.val).restrictScalars L * φ g.val =
      φ g.val * (ψ s.val).restrictScalars L := by
    rw [hψ, hψ, ← map_mul, ← map_mul]
    change φ (g.val * (s.val.restrictScalars K) * g.val⁻¹ * g.val) = _
    rw [mul_assoc (g.val * _), inv_mul_cancel, mul_one]
  exact congrArg (fun r : Gal(B/L) ↦ r z) he.symm

variable [IsAlgClosure D A] [IsAlgClosure C B]
    {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : D)]
    {ζ : D} {ξ : C} {d : ℕ} {a : Fin d → Dˣ}

include hψ in
/-- For a full-rank flag at a normal level, every automorphism in
the original decomposition group acts on the matched finite field
through the decomposition group of its unique target valuation. -/
theorem FixesUnitRadicals.decomposition (l : Type*) [Field l] [Finite l] [Algebra l C]
    (hζ : IsPrimitiveRoot ζ ℓ) (hξ : IsPrimitiveRoot ξ ℓ)
    (ha : IndependentValuesMod (U.comap (algebraMap D A)) ℓ a)
    (hd : Algebra.trdeg l C ≤ d) (h : FixesUnitRadicals ψ U ℓ W)
    (g : U.decompositionSubgroup K) :
    (φ g.val).restrictNormal C ∈ W.decompositionSubgroup L := by
  let σ := (φ g.val).restrictNormal C
  have he := h.comap σ.toRingEquiv.toRingHom (φ g.val).toRingEquiv.toRingHom
    ((φ g.val).restrictNormal_commutes C) (conjugates_level_inertia φ hψ g)
  have hw : W.comap σ.toRingEquiv.toRingHom = W := he.unique l hζ hξ ha hd h
  apply (W.decompositionSubgroup L).inv_mem_iff.mp
  change σ⁻¹ • W = W
  apply SetLike.ext
  intro z
  rw [ValuationSubring.mem_inv_pointwise_smul_iff]
  exact SetLike.ext_iff.mp hw z

end Nyll.NeukirchUchida.Positive
