/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.Divisibility

/-! # Restriction of Kummer classes to larger intermediate fields -/

@[expose] public section

namespace Nyll.NeukirchUchida.KummerMap

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {m n : ℕ}

section

variable {E F G : IntermediateField K A}

/-- Extending the field of representatives induces restriction on Kummer classes. -/
def extend (n : ℕ) (h : E ≤ F) : Classes n E →* Classes n F :=
  let f := Units.map (inclusion h).toRingHom.toMonoidHom
  QuotientGroup.map _ _ f (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (map_pow f x n).symm⟩)

@[simp]
theorem extend_classOf (n : ℕ) (h : E ≤ F) (x : Eˣ) :
    extend n h (classOf n x) =
      classOf n (Units.map (inclusion h).toRingHom.toMonoidHom x) := rfl

@[simp]
theorem extend_refl (x : Classes n E) : extend n le_rfl x = x := by
  obtain ⟨a, rfl⟩ := classOf_surjective n x
  rfl

/-- Restricting successively agrees with direct passage to the highest field. -/
theorem extend_trans (h : E ≤ F) (h' : F ≤ G) (x : Classes n E) :
    extend n h' (extend n h x) = extend n (h.trans h') x := by
  obtain ⟨a, rfl⟩ := classOf_surjective n x
  rfl

/-- Restriction and reduction of the exponent commute. -/
theorem reduce_extend (d : m ∣ n) (h : E ≤ F) (x : Classes n E) :
    reduce d (extend n h x) = extend m h (reduce d x) := by
  obtain ⟨a, rfl⟩ := classOf_surjective n x
  rfl

end

variable {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {H J : OpenSubgroup Gal(A/K)}
    {χ : rootsOfUnity n B ≃* rootsOfUnity n A}

/-- Equivariance is preserved on passing to a smaller open subgroup. -/
theorem Equivariant.mono (hχ : Equivariant φ H χ) (h : J ≤ H) :
    Equivariant φ J χ :=
  fun g hg ↦ hχ g (h hg)

/-- The same two radicals witness the relation at every higher field level. -/
theorem Rel.mono {x : B} {y : A} (hxy : Rel φ H χ x y) (h : J ≤ H) :
    Rel φ J χ x y := by
  obtain ⟨u, v, hu, hv, hp⟩ := hxy
  exact ⟨u, v, hu, hv, fun g hg ↦ hp g (h hg)⟩

/-- Kummer transport commutes with restriction along every inclusion of open subgroups. -/
theorem Equivariant.extend_equiv [IsGalois K A] [IsGalois L B]
    [IsAlgClosure K A] [IsAlgClosure L B] [NeZero n]
    (hχ : Equivariant φ H χ) (h : J ≤ H) (x : Classes n (imageFixedField φ H)) :
    extend n (fixedField_le (show J.toSubgroup ≤ H.toSubgroup from h)) (hχ.equiv x) =
      (hχ.mono h).equiv (extend n (fixedField_le
        (Subgroup.map_mono (show J.toSubgroup ≤ H.toSubgroup from h))) x) := by
  obtain ⟨a, rfl⟩ := classOf_surjective n x
  obtain ⟨b, hb⟩ := hχ.exists_unit a
  rw [(hχ.equiv_apply_iff a b).mpr hb, extend_classOf, extend_classOf]
  exact ((hχ.mono h).equiv_apply_iff _ _).mpr (hb.mono h) |>.symm

end Nyll.NeukirchUchida.KummerMap
