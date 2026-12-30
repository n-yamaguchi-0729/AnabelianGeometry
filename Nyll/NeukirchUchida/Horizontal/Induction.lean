/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.DivisorRealization
public import Nyll.NeukirchUchida.Horizontal.OpenDescent
public import Nyll.NeukirchUchida.Horizontal.IntrinsicDimension
public import Nyll.NeukirchUchida.Reduction

/-! # Induction on transcendence degree using divisor residue fields -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IntermediateField KummerMap Nyll.NeukirchUchida.Cyclotomic

universe u v w z

private theorem pointed_zero : PointedAt.{u, v, w, z} 0 := by
  intro K L A B _ _ _ _ _ _ _ _ _ _ _ _ hK hL
  rw [Nat.cast_zero] at hK hL
  have := numberField_of_trdeg_zero hK
  have := numberField_of_trdeg_zero hL
  exact pointed_numberField K L A B

private theorem realization_with_roots {K : Type u} {L : Type v} {A : Type w} {B : Type z}
    [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
    [CharZero K] [CharZero L] [Algebra.EssFiniteType ℚ K] [Algebra.EssFiniteType ℚ L]
    [IsAlgClosure K A] [IsAlgClosure L B] {d : ℕ} (φ : Gal(A/K) ≃ₜ* Gal(B/L))
    (ih : PointedAt.{u, v, w, z} d) (hK : Algebra.trdeg ℚ K = ↑(d + 1))
    (hL : Algebra.trdeg ℚ L = ↑(d + 1)) (h₄ : ∀ g : Gal(B/L), Fixes g 4) :
    ∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b)) := by
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap L B).injective
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  let j := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] B).toRingHom
  obtain ⟨i, h⟩ := exists_aligned j φ
  have hm : MatchesDivisors φ d := fun _ _ hv he ↦ h.match_divisor h₄ ih hK hL hv he
  exact hm.realization hK hL

/-- Pass to the open subgroup fixing the fourth roots of unity, use the
induction hypothesis on residues, then descend the resulting conjugation.
The bases at the open level live in the universes of the closures. -/
theorem pointed_succ {d : ℕ} (ih : PointedAt.{w, z, w, z} d) :
    PointedAt.{u, v, w, z} (d + 1) := by
  intro K L A B _ _ _ _ _ _ _ _ _ _ _ _ hK hL
  rw [pointed_iff_exists]
  intro φ
  let H := (rootStabilizer L B 4).comap φ.toMulEquiv.toMonoidHom φ.continuous
  let F := fixedField H.toSubgroup
  let D := imageFixedField φ H
  have : FiniteDimensional K F := finiteDimensional_fixedField_of_isOpen _ H.isOpen
  have : FiniteDimensional L D := finiteDimensional_fixedField_of_isOpen _ (target φ H).isOpen
  obtain ⟨_, hf, hF⟩ := finiteExtension_trdeg K F
  obtain ⟨_, he, hD⟩ := finiteExtension_trdeg L D
  have hF' : Algebra.trdeg ℚ F = ↑(d + 1) := by
    simpa only [hK, Cardinal.lift_natCast, Cardinal.lift_eq_natCast_iff] using hF
  have hD' : Algebra.trdeg ℚ D = ↑(d + 1) := by
    simpa only [hL, Cardinal.lift_natCast, Cardinal.lift_eq_natCast_iff] using hD
  have : IsAlgClosure F A := ⟨IsAlgClosure.isAlgClosed K,
    Algebra.IsAlgebraic.tower_top (K := K) F⟩
  have : IsAlgClosure D B := ⟨IsAlgClosure.isAlgClosed L,
    Algebra.IsAlgebraic.tower_top (K := L) D⟩
  have h₄ (g : Gal(B/D)) : Fixes g 4 := by
    intro t ht
    have hm : t ∈ D := by
      rw [show D = fixedField (target φ H).toSubgroup from rfl, mem_fixedField_iff]
      rintro _ ⟨s, hs, rfl⟩
      exact mem_rootStabilizer.mp (show φ s ∈ rootStabilizer L B 4 from hs) t ht
    exact g.commutes (⟨t, hm⟩ : D)
  obtain ⟨e, he⟩ := realization_with_roots (levelIso φ H) ih hF' hD' h₄
  exact ⟨e, realization_of_open φ H e he⟩

/-- Reconstruction in each finite dimension. The second application of
the induction step allows bases and closures in unrelated universes. -/
theorem pointedAt (d : ℕ) : PointedAt.{u, v, w, z} d := by
  have aux (n : ℕ) : PointedAt.{w, z, w, z} n := by
    induction n with
    | zero => exact pointed_zero
    | succ _ ih => exact pointed_succ ih
  cases d with
  | zero => exact pointed_zero
  | succ n => exact pointed_succ (aux n)

end Nyll.NeukirchUchida.Horizontal
