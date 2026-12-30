/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.SeparableLevels
public import Nyll.NeukirchUchida.FixedField
public import Nyll.NeukirchUchida.Outer

/-! # Realization on the original closures from an equivariant separable isomorphism -/

public section

namespace Nyll.NeukirchUchida.Positive

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]

local notation "S" => separableClosure K A
local notation "T" => separableClosure L B

/-- An equivariant equivalence on the separable closures identifies the
original fields and extends across the purely inseparable part
with the prescribed action. -/
theorem liftSeparables (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (f : S ≃+* T)
    (hf : ∀ s x, f (s x) = onSeparables φ s (f x)) :
    ∃ e : B ≃+* A, (∃ τ : L ≃+* K, ∀ x, e (algebraMap L B x) = algebraMap K A (τ x)) ∧
      ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x)) := by
  have hs (s : Gal(S/K)) (y : T) : onSeparables φ s y = f (s (f.symm y)) := by
    rw [hf, f.apply_symm_apply]
  obtain ⟨τ, hτ, _⟩ := existsUnique_baseEquiv (K := K) (L := L) (A := S) (B := T)
    (onSeparables φ) f.symm hs
  have : IsAlgClosure S A :=
    ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) S⟩
  have : IsAlgClosure T B :=
    ⟨IsAlgClosure.isAlgClosed L, Algebra.IsAlgebraic.tower_top (K := L) T⟩
  let e := IsAlgClosure.equivOfEquiv B A f.symm
  have he (y : T) : e (y : B) = (f.symm y : A) :=
    IsAlgClosure.equivOfEquiv_algebraMap B A f.symm y
  have hb (x : L) : e (algebraMap L B x) = algebraMap K A (τ x) := by
    change e ((algebraMap L T x : T) : B) = _
    rw [he, hτ]
    rfl
  refine ⟨e, ⟨τ, hb⟩, fun g x ↦ ?_⟩
  have hg (y : T) : e (φ g (y : B)) = g (e (y : B)) := by
    rw [← separableGalois_apply, he, ← onSeparables_apply, hs, f.symm_apply_apply,
      separableGalois_apply, he]
  have : IsPurelyInseparable T B := separableClosure.isPurelyInseparable L B
  let p := ringExpChar T
  have : ExpChar B p := expChar_of_injective_ringHom (algebraMap T B).injective p
  have : ExpChar A p := expChar_of_injective_ringHom e.injective p
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem T p x
  apply e.eq_symm_apply.mpr
  apply iterateFrobenius_inj A p n
  rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← map_pow, ← map_pow, ← map_pow,
    ← hy]
  exact hg y

end Nyll.NeukirchUchida.Positive
