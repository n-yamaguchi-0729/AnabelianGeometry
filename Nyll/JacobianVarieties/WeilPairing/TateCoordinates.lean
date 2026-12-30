/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AbelianVarieties.Tate.Representation
public import Nyll.JacobianVarieties.WeilPairing.Divisorial

/-! # Prime-power Picard coordinates and the divisorial pairing -/

@[expose] public section

universe u v

open Function

namespace AlgebraicCurve

variable {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F]
    {ℓ : ℕ} [Fact ℓ.Prime]

local notation "T" => TateModule ℓ (Pic0 K F)

namespace Pic0

omit [Fact ℓ.Prime] in
/-- The given Tate module evaluated in the torsion group of
the degree-zero Picard group at a specified prime-power level. -/
def tateCoordinate (ℓ n : ℕ) :
    TateModule ℓ (Pic0 K F) →+ torsion K F (ℓ ^ n) where
  toFun x := ⟨x.val n, mem_torsion.mpr (TateModule.torsion x n)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The action of an adic scalar is given by its approximation
on each original Picard torsion coordinate. -/
theorem tateCoordinate_smul (n : ℕ) (x : T) (a : ℤ_[ℓ]) :
    tateCoordinate ℓ n (a • x) = a.appr n • tateCoordinate ℓ n x :=
  Subtype.ext (natCast_zsmul (x.val n) _)

/-- Semilinear action on the Tate module gives the original
semilinear action on divisor classes at each level. -/
theorem tateCoordinate_rep (n : ℕ) (x : T) (g : SemilinearAut K F) :
    tateCoordinate ℓ n (TateModule.rep ℓ (Pic0 K F) (SemilinearAut K F) g x) =
      g • tateCoordinate ℓ n x := rfl

end Pic0

namespace DivisorialWeilPairingData

variable [HasPrincipalDivisors K F] {n : ℕ} (w : DivisorialWeilPairingData K F (ℓ ^ n))

/-- The Weil value on an integral pair evaluated at a single level. -/
noncomputable def tatePair (x y : T) : Kˣ :=
  Units.mk0 (w.pair (Pic0.tateCoordinate ℓ n x) (Pic0.tateCoordinate ℓ n y))
    (w.pair_ne_zero _ _)

/-- Additivity in the second variable of a Tate-level Weil value. -/
theorem tatePair_add (x y z : T) : w.tatePair x (y + z) = w.tatePair x y * w.tatePair x z := by
  apply Units.ext
  exact (congrArg (w.pair _) (map_add (Pic0.tateCoordinate ℓ n) y z)).trans
    (w.pair_add_right _ _ _)

/-- Multiplying either argument of an original divisor pairing
by the same natural number raises the value to that power. -/
theorem pair_nsmul_values (x y : Pic0.torsion K F (ℓ ^ n)) (m : ℕ) :
    w.pair (m • x) y = w.pair x y ^ m ∧ w.pair x (m • y) = w.pair x y ^ m := by
  induction m with
  | zero =>
    rw [zero_smul, zero_smul, pow_zero]
    exact ⟨w.pair_zero_left y, w.pair_zero_right x⟩
  | succ m ih =>
    rw [succ_nsmul, succ_nsmul, w.pair_add_left, w.pair_add_right, ih.1, ih.2, pow_succ]
    exact ⟨rfl, rfl⟩

/-- The level pairing is balanced over the adic integers. -/
theorem tatePair_smul (x y : T) (a : ℤ_[ℓ]) :
    w.tatePair (a • x) y = w.tatePair x (a • y) := by
  apply Units.ext
  change w.pair (Pic0.tateCoordinate ℓ n (a • x)) _ =
    w.pair _ (Pic0.tateCoordinate ℓ n (a • y))
  rw [Pic0.tateCoordinate_smul, Pic0.tateCoordinate_smul]
  exact (w.pair_nsmul_values _ _ _).1.trans (w.pair_nsmul_values _ _ _).2.symm

/-- A weighted inverse coefficient Frobenius scales the level
pairing by exactly one copy of the field cardinality. -/
theorem tatePair_weighted_inv (x y : T) (g : SemilinearAut K F) (q : ℕ)
    (hg : ∀ c : K, SemilinearAut.baseAut g c = c ^ q) :
    let R := q • TateModule.rep ℓ (Pic0 K F) (SemilinearAut K F) g⁻¹
    w.tatePair (R x) (R y) = w.tatePair (q • x) y := by
  intro R
  let a := Pic0.tateCoordinate ℓ n x
  let b := Pic0.tateCoordinate ℓ n y
  have he := w.pair_semilinearSmul g (g⁻¹ • a) (g⁻¹ • b)
  rw [smul_inv_smul, smul_inv_smul, hg] at he
  apply Units.ext
  change w.pair (Pic0.tateCoordinate ℓ n (R x)) (Pic0.tateCoordinate ℓ n (R y)) =
    w.pair (Pic0.tateCoordinate ℓ n (q • x)) b
  unfold R
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_nsmul, map_nsmul, map_nsmul,
    Pic0.tateCoordinate_rep, Pic0.tateCoordinate_rep]
  change w.pair (q • g⁻¹ • a) (q • g⁻¹ • b) = w.pair (q • a) b
  rw [(w.pair_nsmul_values _ _ _).1, (w.pair_nsmul_values _ _ _).2,
    (w.pair_nsmul_values _ _ _).1, he]

end DivisorialWeilPairingData

end AlgebraicCurve
