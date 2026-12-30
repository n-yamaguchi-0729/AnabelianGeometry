/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Gram
public import Nyll.NeukirchUchida.Horizontal.SquareBasis
public import Nyll.NeukirchUchida.KummerMap.Classes

/-! # Finitely many square classes with the given section bounds -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open KummerMap SquareSystem

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [CharZero k] [CharZero F]

theorem finite_square_classes {r : ℕ} {V : Submodule k F} {s : Finset (V →ₗ[k] k)}
    [FiniteDimensional k V] (hr : 0 < r) (hs : ∀ x : V, (∀ l ∈ s, l x = 0) → x = 0) :
    Set.Finite (classOf 2 '' {a : Fˣ | Nonempty (SquareSystem r V s a.val)}) := by
  classical
  let q : Fin r := ⟨0, hr⟩
  let unit (x : F) := if h : x ≠ 0 then Units.mk0 x h else 1
  let f (B : Fin r → Fin r → V) := classOf 2 (unit (B q q).val)
  have ht := Set.finite_iUnion fun e : Fin r → s ↦ finite_normalized hr e
  apply (ht.image f).subset
  rintro _ ⟨a, ⟨S⟩, rfl⟩
  obtain ⟨e, b, hb⟩ := S.normalized a.ne_zero hs
  refine ⟨S.gram b, Set.mem_iUnion.mpr ⟨e, a.val, a.ne_zero, S, b, hb, rfl⟩, ?_⟩
  have hq : (b q).val ≠ 0 := fun h ↦ b.ne_zero q (Subtype.ext h)
  let x := Units.mk0 _ hq
  have he : unit ((S.gram b) q q).val = a * x ^ 2 := by
    apply Units.ext
    change (unit (a.val * (b q).val * (b q).val)).val = a.val * x.val ^ 2
    unfold unit
    rw [dite_eq_left (mul_ne_zero (mul_ne_zero a.ne_zero hq) hq), Units.val_mk0, mul_assoc, sq]
    rfl
  unfold f
  rw [he]
  apply (QuotientGroup.eq_iff_div_mem).mpr
  refine ⟨x, ?_⟩
  change x ^ 2 = a * x ^ 2 / a
  rw [mul_div_cancel_left]

end Nyll.NeukirchUchida.Horizontal
