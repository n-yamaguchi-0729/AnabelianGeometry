/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.FlagSlices
public import Nyll.NeukirchUchida.Horizontal.OpenDescent
public import Nyll.NeukirchUchida.NumberField

/-!
# One remaining finite-rank condition in characteristic zero

At a single open level containing the fourth roots of unity on the target
side, finite multiplicative rank of the transported Kummer classes suffices.
Neither an additional family of places nor equality of dimensions is assumed.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open IntermediateField KummerMap Nyll.NeukirchUchida.Cyclotomic

variable {K L A B Ω : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero L]
    [IsAlgClosure K A] [IsAlgClosure L B]
    [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]

/-- On restriction to `U`, one choice of the constants works at every
further open level. The finitely generated subgroup may depend on the
level and the element, but must work for every exponent. -/
def FiniteRankAt (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (j : Ω →+* B)
    (U : OpenSubgroup Gal(A/K)) : Prop := by
  let F := fixedField U.toSubgroup
  let D := imageFixedField φ U
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap L B).injective
  have : IsAlgClosure F A := ⟨IsAlgClosure.isAlgClosed K,
    Algebra.IsAlgebraic.tower_top (K := K) F⟩
  have : IsAlgClosure D B := ⟨IsAlgClosure.isAlgClosed L,
    Algebra.IsAlgebraic.tower_top (K := L) D⟩
  let ψ := levelIso φ U
  exact ∃ (i : Ω →+* A) (h : Aligned ψ i j),
    ∀ (H : OpenSubgroup Gal(A/F)) (x : (imageFixedField ψ H)ˣ),
      FiniteRankReps (fun n hn ↦ kummerClasses ψ H (compareRoots i j) (h.equivariant H) n hn x)

variable [Algebra.EssFiniteType ℚ K] [Algebra.EssFiniteType ℚ L]

/-- The finite-rank condition at any one suitable level is equivalent to
realization of the specified isomorphism on the full group. -/
theorem realization_iff_finiteRankAt (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (j : Ω →+* B)
    (hd : Algebra.trdeg ℚ K ≠ 0) (U : OpenSubgroup Gal(A/K))
    (h₄ : ∀ t ∈ U, Fixes (φ t) 4) :
    (∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x))) ↔
      FiniteRankAt φ j U := by
  let F := fixedField U.toSubgroup
  let D := imageFixedField φ U
  have : FiniteDimensional K F := finiteDimensional_fixedField_of_isOpen _ U.isOpen
  have : FiniteDimensional L D := finiteDimensional_fixedField_of_isOpen _ (target φ U).isOpen
  obtain ⟨_, hf, hF⟩ := finiteExtension_trdeg K F
  obtain ⟨_, he, _⟩ := finiteExtension_trdeg L D
  have hpos : Algebra.trdeg ℚ F ≠ 0 := by
    intro h
    rw [h, Cardinal.lift_zero] at hF
    exact hd (Cardinal.lift_eq_zero.mp hF.symm)
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : IsAlgClosure F A := ⟨IsAlgClosure.isAlgClosed K,
    Algebra.IsAlgebraic.tower_top (K := K) F⟩
  have : IsAlgClosure D B := ⟨IsAlgClosure.isAlgClosed L,
    Algebra.IsAlgebraic.tower_top (K := L) D⟩
  let ψ := levelIso φ U
  constructor
  · rintro ⟨e, h⟩
    have h' (s : Gal(A/F)) (x : B) : ψ s x = e.symm (s (e x)) :=
      h (Detection.openGroupEquiv U s).val x
    exact ((realization_iff_finiteRank ψ j hpos).mp
      ⟨e, h', fun _ h'' ↦ realization_unique ψ h'' h'⟩).2
  rintro ⟨i, h, hr⟩
  have hfix (g : Gal(B/D)) : Fixes g 4 := by
    intro z hz
    have hw : z ∈ D := by
      rw [show D = fixedField (target φ U).toSubgroup from rfl, mem_fixedField_iff]
      rintro _ ⟨t, ht, rfl⟩
      exact h₄ t ht z hz
    exact g.commutes (⟨z, hw⟩ : D)
  obtain ⟨e, h', -⟩ := h.realization_of_rank hfix hpos hr
  exact ⟨e, realization_of_open φ U e h'⟩

/-- The number field theorem handles dimension zero. In every other
dimension the only remaining task is a finite-rank assertion. -/
theorem pointed_iff_finiteRank (j : Ω →+* B) :
    Pointed K L A B ↔ ∀ φ : Gal(A/K) ≃ₜ* Gal(B/L), Algebra.trdeg ℚ K ≠ 0 →
      FiniteRankAt φ j ((rootStabilizer L B 4).comap φ.toMulEquiv.toMonoidHom φ.continuous) := by
  rw [pointed_iff_exists]
  refine forall_congr' fun φ ↦ ?_
  by_cases hd : Algebra.trdeg ℚ K = 0
  · have hL := trdeg_eq_of_iso φ
    rw [hd, Cardinal.lift_zero] at hL
    have := numberField_of_trdeg_zero hd
    have := numberField_of_trdeg_zero (Cardinal.lift_eq_zero.mp hL.symm)
    exact iff_of_true (pointed_iff_exists.mp (pointed_numberField K L A B) φ)
      fun h ↦ (h hd).elim
  rw [imp_iff_right hd]
  exact realization_iff_finiteRankAt φ j hd _ fun _ ht ↦ mem_rootStabilizer.mp ht

end Nyll.NeukirchUchida.Horizontal
