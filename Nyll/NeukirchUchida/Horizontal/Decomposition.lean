/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Realization
public import Nyll.NeukirchUchida.Horizontal.ResidueKummer

/-!
# Residue tests from valued decomposition groups

Given an inertia-preserving comparison of decomposition groups induced
by the ambient isomorphism, pass to the residue Galois groups. A realization
there, compatible on roots of unity, yields the residue test on all classes.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing IntermediateField KummerMap

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero L]
    [IsAlgClosure K A] [IsAlgClosure L B] (φ : Gal(A/K) ≃ₜ* Gal(B/L))
    (H : OpenSubgroup Gal(A/K))

local notation "D" => imageFixedField φ H
local notation "F" => fixedField H.toSubgroup

/-- Restriction to the original base lands in the given open subgroup. -/
theorem restrict_mem (g : Gal(A/F)) : g.restrictScalars K ∈ H := by
  have he : (F).fixingSubgroup = H.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H.toSubgroup, H.isClosed⟩
  change g.restrictScalars K ∈ H.toSubgroup
  exact he.le ((F).fixingSubgroupEquiv.symm g).property

variable (U : ValuationSubring A) (W : ValuationSubring B)

local notation "V" => U.comap (algebraMap F A)
local notation "T" => W.comap (algebraMap D B)

/-- A one-sided comparison of the decomposition actions on the extended
residue fields suffices. The embedding of the base residues is constructed
by taking invariants. -/
theorem compatible_of_residueComparison
    [NumberField (ResidueField V)]
    (δ : U.decompositionSubgroup F → W.decompositionSubgroup D)
    (hφ : ∀ g, (δ g).val.restrictScalars L = φ (g.val.restrictScalars K))
    (e : ResidueField W →+* ResidueField U)
    (he : ∀ g x, e (residueAction D W (δ g) x) = residueAction F U g (e x))
    (χ : ∀ n : ℕ, [NeZero n] → rootsOfUnity n B ≃* rootsOfUnity n A)
    (hχ : ∀ n : ℕ, [NeZero n] → Equivariant φ H (χ n))
    (hroot : ∀ n : ℕ, [NeZero n] → ∀ ζ, e (residue W (integralRoot W ζ)) =
      residue U (integralRoot U (χ n ζ))) :
    ∃ P : PlacePair D F, P.V = T ∧ P.W = V ∧ P.Compatible (kummerClasses φ H χ hχ) := by
  have := normal_residueField F U
  have : IsGalois (ResidueField V) (ResidueField U) := IsGalois.mk
  let f := algebraMap (ResidueField V) (ResidueField U)
  let p := e.comp (algebraMap (ResidueField T) (ResidueField W))
  have hf (x) : p x ∈ f.fieldRange := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    obtain ⟨g, rfl⟩ := residueAction_surjective F U σ
    rw [show p x = _ from RingHom.comp_apply _ _ _, ← he, AlgEquiv.commutes]
  let τ := f.rangeRestrictFieldEquiv.symm.toRingHom.comp (p.codRestrict f.fieldRange hf)
  have hτ (x) : p x = f (τ x) :=
    (f.rangeRestrictFieldEquiv_apply_symm_apply ⟨p x, hf x⟩).symm
  refine ⟨⟨T, V, τ⟩, rfl, rfl, ?_⟩
  intro x y a b hx hy _ _ n hn h
  have : NeZero n := ⟨hn⟩
  obtain ⟨u, v, hu, hv, hp⟩ := ((hχ n).equiv_apply_iff x y).mp h
  refine residue_quotient_pow U W δ e he τ hτ (χ n) (hroot n)
    a b (u := u) (v := v) ?_ ?_ ?_
  · rw [hx]
    exact hu
  · rw [hy]
    exact hv
  intro g
  change ∃ ζ : rootsOfUnity n B,
    (δ g).val.restrictScalars L u = ζ.val.val * u ∧
      g.val.restrictScalars K v = (χ n ζ).val.val * v
  rw [hφ]
  exact hp _ (restrict_mem H g.val)

/-- Produce a comparison pair on the given base places. This requires no
identification of the two fixed fields themselves, only a realization on the
residues of their algebraic closures. -/
theorem compatible_of_decomposition
    [NumberField (ResidueField V)]
    (δ : U.decompositionSubgroup F ≃ₜ* W.decompositionSubgroup D)
    (hδ : (U.inertiaSubgroup F).map δ.toMulEquiv.toMonoidHom = W.inertiaSubgroup D)
    (hφ : ∀ g, (δ g).val.restrictScalars L = φ (g.val.restrictScalars K))
    (e : ResidueField W ≃+* ResidueField U)
    (he : ∀ g x, residueTransport F U D W δ hδ g x = e.symm (g (e x)))
    (χ : ∀ n : ℕ, [NeZero n] → rootsOfUnity n B ≃* rootsOfUnity n A)
    (hχ : ∀ n : ℕ, [NeZero n] → Equivariant φ H (χ n))
    (hroot : ∀ n : ℕ, [NeZero n] → ∀ ζ, e (residue W (integralRoot W ζ)) =
      residue U (integralRoot U (χ n ζ))) :
    ∃ P : PlacePair D F, P.V = T ∧ P.W = V ∧ P.Compatible (kummerClasses φ H χ hχ) := by
  have ha (g : U.decompositionSubgroup F) (x) :
      e (residueAction D W (δ g) x) = residueAction F U g (e x) := by
    rw [← residueTransport_apply _ _ _ _ δ hδ, he, e.apply_symm_apply]
  exact compatible_of_residueComparison φ H U W δ hφ e.toRingHom ha χ hχ hroot

end Nyll.NeukirchUchida.Horizontal
