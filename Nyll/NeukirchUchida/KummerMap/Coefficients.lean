/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.Restriction

/-! # Kummer transport simultaneously in the field and the exponent -/

@[expose] public section

namespace Nyll.NeukirchUchida.KummerMap

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B]

/-- A single compatible choice of the roots of unity at all positive levels. -/
structure Coefficients (φ : Gal(A/K) ≃ₜ* Gal(B/L)) where
  /-- Identification of the two coefficient groups at exponent `n`. -/
  roots : ∀ n : ℕ, [NeZero n] → rootsOfUnity n B ≃* rootsOfUnity n A
  /-- The full groups have matching actions. -/
  equivariant : ∀ n : ℕ, [NeZero n] → Equivariant φ ⊤ (roots n)
  /-- Smaller groups of roots of unity inherit the same identification. -/
  coherent : ∀ {m n : ℕ} [NeZero m] [NeZero n] (d : m ∣ n), cut d (roots n) = roots m

namespace Coefficients

variable [IsGalois K A] [IsGalois L B] [IsAlgClosure K A] [IsAlgClosure L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} (c : Coefficients φ)
    (H : OpenSubgroup Gal(A/K)) (n : ℕ) [NeZero n]

/-- The multiplicative equivalence on the two corresponding finite extensions. -/
noncomputable def transport :
    Classes n (imageFixedField φ H) ≃* Classes n (fixedField H.toSubgroup) :=
  ((c.equivariant n).mono (le_top : H ≤ ⊤)).equiv

variable {H n} {J : OpenSubgroup Gal(A/K)} {m : ℕ} [NeZero m]

/-- Enlarging the field and reducing the exponent in one step commutes with
the multiplicative equivalences. Either transition may be an identity. -/
theorem restrict_reduce (d : m ∣ n) (h : J ≤ H) (x : Classes n (imageFixedField φ H)) :
    reduce d (extend n (fixedField_le (show J.toSubgroup ≤ H.toSubgroup from h))
        (c.transport H n x)) =
      c.transport J m (reduce d (extend n (fixedField_le
        (Subgroup.map_mono (show J.toSubgroup ≤ H.toSubgroup from h))) x)) := by
  let e := (c.equivariant n).mono (le_top : H ≤ ⊤)
  have he {χ ψ : rootsOfUnity m B ≃* rootsOfUnity m A} (a : Equivariant φ J χ)
      (b : Equivariant φ J ψ) (w : χ = ψ) : a.equiv = b.equiv := by
    subst ψ
    rfl
  rw [transport, e.extend_equiv h, (e.mono h).reduce_equiv d]
  exact DFunLike.congr_fun (he ((e.mono h).cut d)
    ((c.equivariant m).mono (le_top : J ≤ ⊤)) (c.coherent d)) _

end Coefficients

end Nyll.NeukirchUchida.KummerMap
