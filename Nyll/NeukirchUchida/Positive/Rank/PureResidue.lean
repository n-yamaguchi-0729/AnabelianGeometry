/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.ResiduePerfection
public import Nyll.NeukirchUchida.Positive.Tame.PrincipalUnit
public import Nyll.NeukirchUchida.Positive.PerfectionGalois
public import Nyll.NeukirchUchida.Horizontal.ResidueQuotient

/-! # Residue algebraic closures over imperfect ground fields -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open scoped Horizontal

section Pure

variable {R S T : Type*} [Field R] [Field S] [Field T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [IsAlgClosure S T] {p : ℕ} [hp : Fact p.Prime] [CharP R p]

private theorem restrict_pure
    (h : ∀ x : S, ∃ (n : ℕ) (y : R), algebraMap R S y = x ^ p ^ n) :
    IsAlgClosure R T ∧ ∃ e : Gal(T/S) ≃ₜ* Gal(T/R), ∀ (g : Gal(T/S)) (x : T), e g x = g x := by
  have : Algebra.IsAlgebraic R S := by
    constructor
    intro x
    obtain ⟨n, y, hy⟩ := h x
    exact IsAlgebraic.of_pow (pow_pos hp.out.pos n) (hy ▸ isAlgebraic_algebraMap y)
  have : IsAlgClosed T := IsAlgClosure.isAlgClosed S
  have : IsAlgClosure R T := ⟨inferInstance, Algebra.IsAlgebraic.trans R S T⟩
  have : CharP T p := charP_of_injective_ringHom (algebraMap R T).injective p
  have hf (g : Gal(T/R)) (x : S) : g (algebraMap S T x) = algebraMap S T x := by
    obtain ⟨n, y, hy⟩ := h x
    apply iterateFrobenius_inj T p n
    rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← map_pow, ← hy,
      ← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]
  let e : Gal(T/S) ≃* Gal(T/R) := {
    toFun := AlgEquiv.restrictScalarsHom R
    invFun g := AlgEquiv.ofCommutes g.toRingEquiv (hf g)
    left_inv _ := by ext; rfl
    right_inv _ := by ext; rfl
    map_mul' := map_mul _ }
  have := closure_perfection S T
  have : CompactSpace Gal(T/S) := (perfectionGalois S T).toHomeomorph.compactSpace
  have hc : Continuous e.toEquiv := InfiniteGalois.restrictScalarsHom_continuous R S T
  exact ⟨inferInstance, ⟨e, hc, hc.homeoOfEquivCompactToT2.continuous_invFun⟩, fun _ _ ↦ rfl⟩

end Pure

variable (K : Type*) {A : Type*} [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]
    (U : ValuationSubring A) (p : ℕ) [Fact p.Prime] [CharP K p]

local notation "P" => perfectClosure K A
local notation "rK" => ResidueField (U.comap (algebraMap K A))
local notation "rP" => ResidueField (U.comap (algebraMap P A))
local notation "rU" => ResidueField U

include p in
/-- Reduction over the original field gives an algebraic closure
of its residue. Extending scalars to the perfection leaves the
topological residue group and the action on this closure unchanged. -/
theorem residue_perfection_galois :
    IsAlgClosure rK rU ∧ ∃ e : Gal(rU/rP) ≃ₜ* Gal(rU/rK),
      ∀ (g : Gal(rU/rP)) (x : rU), e g x = g x := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have := closure_perfection K A
  have := Horizontal.isAlgClosure_residueField (perfectClosure K A) U
  let _ : Algebra rK rP := Horizontal.residueAlgebra K (U.comap (algebraMap P A))
  have : IsScalarTower rK rP rU := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    obtain ⟨a, rfl⟩ := residue_surjective x
    rfl
  have : CharP rK p := residue_charP (U.comap (algebraMap K A))
  exact restrict_pure (R := rK) (S := rP) (T := rU) (p := p)
    (residue_powers (p := p) (K := K) U)

end Nyll.NeukirchUchida.Positive
