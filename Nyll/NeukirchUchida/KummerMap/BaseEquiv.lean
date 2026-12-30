/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.Divisibility
public import Mathlib.Algebra.Group.Units.Equiv

/-! # Kummer transport on the ground fields -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.KummerMap

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]

/-- An isomorphism of multiplicative groups descends to power classes. -/
def Classes.congr (n : ℕ) (e : Kˣ ≃* Lˣ) : Classes n K ≃* Classes n L := by
  refine QuotientGroup.congr _ _ e (le_antisymm ?_ ?_)
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨e x, (map_pow e x n).symm⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨_, ⟨x, rfl⟩, map_pow e x n⟩

@[simp]
theorem Classes.congr_classOf (n : ℕ) (e : Kˣ ≃* Lˣ) (x : Kˣ) :
    Classes.congr n e (classOf n x) = classOf n (e x) := rfl

variable [Algebra K A] [Algebra L B] [IsGalois K A] [IsGalois L B]

/-- Identify ground-field classes with classes in the fixed field of the entire group. -/
def classesAtBase (n : ℕ) {H : Subgroup Gal(A/K)} (h : H = ⊤) :
    Classes n K ≃* Classes n (fixedField H) := by
  have hs : Function.Surjective (algebraMap K (fixedField H)) := by
    intro x
    obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) x.val).mpr
      (fun g ↦ (mem_fixedField_iff _ _).mp x.property g (h.ge trivial))
    exact ⟨a, Subtype.ext ha⟩
  let e := RingEquiv.ofBijective (algebraMap K (fixedField H))
    ⟨(algebraMap K (fixedField H)).injective, hs⟩
  exact Classes.congr n (Units.mapEquiv e.toMulEquiv)

variable [IsAlgClosure K A] [IsAlgClosure L B] {n : ℕ} [NeZero n]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {χ : rootsOfUnity n B ≃* rootsOfUnity n A}

/-- Equivariance for the full group gives transport on the ground fields themselves. -/
def Equivariant.baseEquiv (hχ : Equivariant φ ⊤ χ) : Classes n L ≃* Classes n K :=
  (classesAtBase n (Subgroup.map_top_of_surjective φ.toMulEquiv.toMonoidHom
    φ.surjective)).trans
    (hχ.equiv.trans (classesAtBase (K := K) (A := A) n rfl).symm)

/-- The ground-field equivalence is characterized by the radical relation. -/
theorem Equivariant.baseEquiv_apply_iff (hχ : Equivariant φ ⊤ χ) (x : Lˣ) (y : Kˣ) :
    hχ.baseEquiv (classOf n x) = classOf n y ↔
      Rel φ ⊤ χ (algebraMap L B x) (algebraMap K A y) := by
  let H : OpenSubgroup Gal(A/K) := ⊤
  let E := imageFixedField φ H
  let F := fixedField H.toSubgroup
  rw [baseEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_eq]
  exact hχ.equiv_apply_iff (Units.map (algebraMap L E).toMonoidHom x)
    (Units.map (algebraMap K F).toMonoidHom y)

/-- The ground-field equivalences commute with reduction of the exponent. -/
theorem Equivariant.reduce_baseEquiv {m : ℕ} [NeZero m] (hχ : Equivariant φ ⊤ χ)
    (d : m ∣ n) (x : Classes n L) :
    reduce d (hχ.baseEquiv x) = (hχ.cut d).baseEquiv (reduce d x) := by
  obtain ⟨a, rfl⟩ := classOf_surjective n x
  obtain ⟨b, hb⟩ := classOf_surjective n (hχ.baseEquiv (classOf n a))
  rw [← hb, reduce_classOf, reduce_classOf]
  exact (((hχ.cut d).baseEquiv_apply_iff a b).mpr
    (((hχ.baseEquiv_apply_iff a b).mp hb.symm).cut d)).symm

end Nyll.NeukirchUchida.KummerMap
