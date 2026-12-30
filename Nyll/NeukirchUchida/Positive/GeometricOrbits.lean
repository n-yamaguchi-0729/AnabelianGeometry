/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.GeometricLifts
public import Nyll.NeukirchUchida.Positive.FiniteRestrictions
public import Nyll.NeukirchUchida.Positive.ConstantExtension
public import Mathlib.Data.Set.Card

/-! # Geometric orbit saturation over a detecting subfield -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField Module

variable (k R : Type*) {K L A : Type*} [Field k] [Finite k] [Field R] [Field K]
    [Field L] [Infinite L] [Field A] [Algebra k K] [Algebra k A] [Algebra K A]
    [Algebra k L] [Algebra.EssFiniteType k L] [Algebra L A]
    [IsScalarTower k K A] [IsAlgClosure K A] [Algebra R K] [Algebra R A]
    [IsScalarTower R K A] [IsAlgClosure R A] [Algebra.IsSeparable R K]

/-- A single test element in the second field detects the action on the first
field. If its geometric orbit fits inside the separable degree, every
geometric automorphism fixing the first field must fix the second. -/
theorem mem_geometric_perfection_of_orbit_bound
    (p : ℕ) [Fact p.Prime] [CharP L p]
    (hc : ∀ x : algebraicClosure k K, (x : K) ∈ Set.range (algebraMap R K))
    (hd : ∀ g : Gal(A/L), (∀ z, g (algebraMap R A z) = algebraMap R A z) →
      ∀ y, g (algebraMap K A y) = algebraMap K A y)
    (hb : ∀ x : L, ∃ S : Set A, S.Finite ∧ S.ncard ≤ finrank R K ∧
      ∀ g : Gal(A/R), (∀ z : algebraicClosure k A, g z = z) → g (algebraMap L A x) ∈ S)
    (x : L) : algebraMap L A x ∈ perfectClosure (constantExtension k K A) A := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  obtain ⟨t, ht⟩ := exists_restriction_test k R (algebraMap L A) p 0
  let a := algebraMap L A (0 + t ^ p)
  have ha (g h : Gal(A/R)) (he : g a = h a) (y : K) :
      g (algebraMap K A y) = h (algebraMap K A y) := by
    let d : Gal(A/L) := AlgEquiv.ofCommutes (g.trans h.symm).toRingEquiv
      fun z ↦ h.symm_apply_eq.mpr (ht g h he z)
    exact h.symm_apply_eq.mp (hd d (g.trans h.symm).commutes y)
  obtain ⟨S, hS, hn, hm⟩ := hb (0 + t ^ p)
  have : Finite S := hS
  choose f hf hf' using fun i : K →ₐ[R] A ↦ exists_geometric_lift k hc i
  let v (i : K →ₐ[R] A) : S := ⟨f i a, hm _ (hf i)⟩
  have hv : Function.Injective v := by
    intro i j he
    apply AlgHom.ext
    intro y
    rw [← hf' i, ← hf' j]
    exact ha _ _ (congrArg Subtype.val he) _
  have hn' : Nat.card S ≤ Nat.card (K →ₐ[R] A) := by
    rw [← Field.finSepDegree_eq_of_isAlgClosed, Field.finSepDegree_eq_finrank_of_isSeparable]
    exact hn
  have he (g : Gal(A/R)) (hg : ∀ z : algebraicClosure k A, g z = z)
      (hg' : ∀ y, g (algebraMap K A y) = algebraMap K A y) :
      g a = f (IsScalarTower.toAlgHom R K A) a := by
    obtain ⟨i, hi⟩ := (hv.bijective_of_nat_card_le hn').surjective ⟨g a, hm _ hg⟩
    have hi' : f i a = g a := congrArg Subtype.val hi
    have hi'' : i = IsScalarTower.toAlgHom R K A :=
      AlgHom.ext fun y ↦ (hf' i y).symm.trans ((ha _ _ hi' y).trans (hg' y))
    exact hi'' ▸ hi'.symm
  let E := constantExtension k K A
  have : IsAlgClosure E A := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) _⟩
  apply (mem_perfection_iff_fixed _).mpr
  intro g
  let u := g.restrictScalars K
  have h (z : algebraicClosure k A) : u z = z :=
    g.commutes ⟨z, subset_adjoin K _ z.property⟩
  exact ht (u.restrictScalars R) 1
    ((he (u.restrictScalars R) h u.commutes).trans
      (he 1 (fun _ ↦ rfl) (fun _ ↦ rfl)).symm) x

end Nyll.NeukirchUchida.Positive
