/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Parameters

/-! # The bounded commutant of a local Galois group -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField WithZero Rigidity
open scoped ValuativeRel

variable {K A : Type*} [Field K] [Field A] [Algebra K A]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The spectral norm on the full algebraic extension is ultrametric. -/
theorem ambient_ultra (K A : Type*) [Field K] [Field A] [Algebra K A]
    [Algebra.IsAlgebraic K A] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    let _ := ambientNorm K A
    IsUltrametricDist A := by
  let := localFieldNontriviallyNormedField K
  have := localFieldIsUltrametricDist K
  intro nA
  exact IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (isNonarchimedean_spectralNorm (K := K) (L := A))

/-- The bounded additive commutant over any open subgroup of the
absolute Galois group consists of scalar multiplications. -/
theorem bounded_scalar [IsSepClosure K A] :
    let _ := ambientNorm K A
    ∀ (f : A →+ A) (C : ℝ), LocallyEquivariant K f → 0 ≤ C →
      (∀ y, ‖f y‖ ≤ C * ‖y‖) → ∀ x, f x = x * f 1 := by
  intro nA f C hf hC hb x
  have : IsUltrametricDist A := ambient_ultra K A
  have : IsSepClosed A := IsSepClosure.sep_closed K
  obtain ⟨p, hp, hp'⟩ := small_prime K A
  exact scalar (K := K) (A := A) exists_parameter hp hp' hf hC hb x

end Nyll.NeukirchUchida.Local
