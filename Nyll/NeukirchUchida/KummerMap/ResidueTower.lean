/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.Coefficients
public import Nyll.NeukirchUchida.KummerMap.ResidueRestriction

/-! # Assembling unique specializations along a tower of finite extensions -/

@[expose] public section

namespace Nyll.NeukirchUchida.KummerMap.Coefficients

open IsLocalRing IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsGalois K A] [IsGalois L B]
    [IsAlgClosure K A] [IsAlgClosure L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    (c : Coefficients φ) (U : ValuationSubring A) (W : ValuationSubring B)

local notation "F" H:max => fixedField (OpenSubgroup.toSubgroup H)
local notation "D" H:max => imageFixedField φ H
local notation "V" H:max => U.comap (algebraMap (F H) A)
local notation "T" H:max => W.comap (algebraMap (D H) B)

/-- Specialization at each level, with transition maps in the exponent and
in the finite extension. -/
def IsResidueTower
    (r : ∀ (H : OpenSubgroup Gal(A/K)) (n : ℕ), [NeZero n] →
      Classes n (ResidueField (T H)) ≃* Classes n (ResidueField (V H))) : Prop :=
  (∀ H n [NeZero n], Specializes (T H) (V H) n (c.transport H n) (r H n)) ∧
  (∀ H m n [NeZero m] [NeZero n] (d : m ∣ n) x, reduce d (r H n x) = r H m (reduce d x)) ∧
  ∀ (H J : OpenSubgroup Gal(A/K)) (h : J ≤ H) (n : ℕ) [NeZero n]
      (x : Classes n (ResidueField (T H))),
    residueExtend U n (fixedField_le (show J.toSubgroup ≤ H.toSubgroup from h)) (r H n x) =
      r J n (residueExtend W n (fixedField_le
        (Subgroup.map_mono (show J.toSubgroup ≤ H.toSubgroup from h))) x)

/-- The transition squares at the field level imply those at the residue
level because each reduction map on unit classes is surjective. -/
theorem existsUnique_residueTower
    (hs : ∀ H : OpenSubgroup Gal(A/K),
      ∃! r : ∀ n : ℕ, [NeZero n] →
          Classes n (ResidueField (T H)) ≃* Classes n (ResidueField (V H)),
        (∀ n : ℕ, [NeZero n] → Specializes (T H) (V H) n (c.transport H n) (r n)) ∧
        ∀ {m n : ℕ} [NeZero m] [NeZero n] (d : m ∣ n) x, reduce d (r n x) = r m (reduce d x))
    (hu : ∀ H n [NeZero n], (unitClasses (T H) n).map (c.transport H n).toMonoidHom ≤
      unitClasses (V H) n) : ∃! r, c.IsResidueTower U W r := by
  choose r hr using fun H ↦ (hs H).exists
  refine ⟨r, ⟨fun H ↦ (hr H).1, ?_, ?_⟩, ?_⟩
  · intro H m n _ _ d x
    exact (hr H).2 d x
  · intro H J h n _ x
    let χ := (c.equivariant n).mono (le_top : H ≤ ⊤)
    have hF : (F H) ≤ (F J) := fixedField_le (show J.toSubgroup ≤ H.toSubgroup from h)
    have hD : (D H) ≤ (D J) :=
      fixedField_le (Subgroup.map_mono (show J.toSubgroup ≤ H.toSubgroup from h))
    exact Specializes.restrict W U hD hF ((hr H).1 n) ((hr J).1 n) (χ.extend_equiv h)
      (hu H n) x
  · intro r' h
    funext H n hn
    exact (h.1 H n).unique ((hr H).1 n) (hu H n)

end Nyll.NeukirchUchida.KummerMap.Coefficients
