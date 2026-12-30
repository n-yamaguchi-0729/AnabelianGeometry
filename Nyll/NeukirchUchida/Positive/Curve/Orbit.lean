/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.Equivalence
public import Nyll.NeukirchUchida.Horizontal.ProlongationOrbit

/-! # Descent to the set of places over the original ground field -/

public section

namespace Nyll.NeukirchUchida.Positive

open scoped Pointwise

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]
    {U V : ValuationSubring A}

/-- Even over an imperfect base the fibre of restriction from the
algebraic closure consists of a single orbit. -/
theorem closure_orbit (he : U.comap (algebraMap K A) = V.comap (algebraMap K A)) :
    ∃ g : Gal(A/K), g • U = V := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have := closure_perfection K A
  let P := perfectClosure K A
  have hv : U.comap (algebraMap P A) = V.comap (algebraMap P A) := by
    apply SetLike.ext
    intro y
    let p := ringExpChar K
    obtain ⟨n, x, hx⟩ := (mem_perfectClosure_iff_pow_mem p).mp y.property
    have : NeZero (p ^ n) := ⟨pow_ne_zero _ (expChar_pos K p).ne'⟩
    have hm (W : ValuationSubring A) : y ∈ W.comap (algebraMap P A) ↔
        x ∈ W.comap (algebraMap K A) := by
      change (y : A) ∈ W ↔ algebraMap K A x ∈ W
      rw [hx]
      exact ⟨fun hy ↦ W.pow_mem hy _, Horizontal.mem_of_pow_mem W⟩
    rw [hm, hm, he]
  obtain ⟨g, hg⟩ := Horizontal.prolong_orbit hv
  exact ⟨perfectionGalois K A g, hg⟩

variable {L B : Type*} [Field L] [Field B] [Algebra L B] [IsAlgClosure L B]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra (RatFunc k) K] [Algebra (RatFunc l) L]
    [IsScalarTower k (RatFunc k) K] [IsScalarTower l (RatFunc l) L]
    [FunctionField k K] [FunctionField l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

local notation "Places" F:max => {V : ValuationSubring F // V ≠ ⊤}

/-- The transported restriction is independent of the chosen prolongation. -/
theorem curveEquiv_comap (u v : Places A)
    (h : u.val.comap (algebraMap K A) = v.val.comap (algebraMap K A)) :
    (curveEquiv k l φ u).val.comap (algebraMap L B) =
      (curveEquiv k l φ v).val.comap (algebraMap L B) := by
  obtain ⟨g, hg⟩ := closure_orbit h
  rw [curveEquiv_smul k l φ u v g hg.symm, Horizontal.restrict_smul]

end Nyll.NeukirchUchida.Positive
