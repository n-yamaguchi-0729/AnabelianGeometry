/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.Coefficients
public import Nyll.NeukirchUchida.KummerMap.BaseEquiv

/-! # Coherent systems at the exponents prime to a fixed characteristic -/

@[expose] public section

namespace Nyll.NeukirchUchida.KummerMap.Coefficients

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsGalois K A] [IsGalois L B]
    [IsAlgClosure K A] [IsAlgClosure L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    (c : Coefficients φ) (p : ℕ) [hp : Fact p.Prime]

theorem neZero_of_coprime {n : ℕ} (hn : p.Coprime n) : NeZero n := by
  refine ⟨?_⟩
  rintro rfl
  exact hp.out.ne_one (by simpa only [Nat.coprime_zero_right] using hn)

/-- Classes of a fixed element transported on the ground fields. -/
noncomputable def baseSystem (x : Lˣ) (n : ℕ) (hn : p.Coprime n) : Classes n K :=
  letI := neZero_of_coprime p hn
  (c.equivariant n).baseEquiv (classOf n x)

theorem reduce_baseSystem (x : Lˣ) (m n : ℕ) (hm : p.Coprime m) (hn : p.Coprime n)
    (d : m ∣ n) : reduce d (c.baseSystem p x n hn) = c.baseSystem p x m hm := by
  have := neZero_of_coprime p hn
  have := neZero_of_coprime p hm
  obtain ⟨y, hy⟩ := classOf_surjective n (c.baseSystem p x n hn)
  rw [← hy, reduce_classOf]
  apply Eq.symm
  apply ((c.equivariant m).baseEquiv_apply_iff x y).mpr
  rw [← c.coherent d]
  exact (((c.equivariant n).baseEquiv_apply_iff x y).mp hy.symm).cut d

variable (H : OpenSubgroup Gal(A/K))

/-- Classes of a fixed element transported at a finite level. -/
noncomputable def levelSystem (x : (imageFixedField φ H)ˣ) (n : ℕ) (hn : p.Coprime n) :
    Classes n (fixedField H.toSubgroup) :=
  letI := neZero_of_coprime p hn
  c.transport H n (classOf n x)

theorem reduce_levelSystem (x : (imageFixedField φ H)ˣ)
    (m n : ℕ) (hm : p.Coprime m) (hn : p.Coprime n) (d : m ∣ n) :
    reduce d (c.levelSystem p H x n hn) = c.levelSystem p H x m hm := by
  have := neZero_of_coprime p hn
  have := neZero_of_coprime p hm
  simpa only [levelSystem, extend_refl, reduce_classOf] using
    c.restrict_reduce d (le_refl H) (classOf n x)

end Nyll.NeukirchUchida.KummerMap.Coefficients
