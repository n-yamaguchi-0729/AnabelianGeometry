/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Approximation
public import Nyll.NeukirchUchida.Horizontal.ArithmeticRestriction
public import Nyll.NeukirchUchida.Horizontal.Prolongation

/-!
# Reconstruction from constants, decomposition groups and finite Kummer classes

The residue maps and all maps of field elements are conclusions. It is enough
to test each power class separately using a bounded set of representatives,
and to find one cofinal family of matching places on the original fields.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IsLocalRing IntermediateField KummerMap

variable {Ω K L A B : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
    [CharZero K] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (j : Ω →+* B) (e : B ≃+* A)
    (he : ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x)))

include he in
omit [CharZero K] [IsAlgClosure K A] [IsAlgClosure L B] in
/-- A realization gives matching copies of the algebraic constants. -/
theorem aligned_of_realization : Aligned φ (e.toRingHom.comp j) j := by
  intro g x
  refine ⟨constantsAction L j (φ g) x, ?_, (constantsAction_apply _ _ _ _).symm⟩
  change g (e (j x)) = e (j (constantsAction L j (φ g) x))
  rw [constantsAction_apply, he, e.apply_symm_apply]

include he in
private theorem approximate_of_realization (𝓕 : Filter (Matched φ))
    (H : OpenSubgroup Gal(A/K)) (x : (imageFixedField φ H)ˣ) :
    Approximate (aligned_of_realization φ j e he) 𝓕 H x := by
  let i := e.toRingHom.comp j
  have hh := aligned_of_realization φ j e he
  have hr (n : ℕ) [NeZero n] (ζ : rootsOfUnity n B) :
      (compareRoots i j n ζ).val.val = e ζ.val.val := by
    obtain ⟨u, rfl⟩ := (constantRoots j n).surjective ζ
    rw [compareRoots, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    rfl
  have hb : BoundedLift 𝓕 (fun P ↦ P.U.comap (algebraMap (fixedField H.toSubgroup) A))
      (fun n hn ↦ kummerClasses φ H (compareRoots i j) (hh.equivariant H) n hn x) :=
    boundedLift_of_rep (class_of_realization φ H e he _ (hh.equivariant H) hr x)
  obtain ⟨s, hs, hbd, ht⟩ := hb
  refine ⟨s, hs, hbd, fun n _ ↦ ?_⟩
  obtain ⟨y, hy, h⟩ := ht {n}
  exact ⟨y, hy, h n (Finset.mem_singleton_self _) (NeZero.ne n)⟩

/-- A criterion using no field map between the original fields or their
finite extensions. In positive dimension every base place in the family
is nontrivial, because its residue is a number field. -/
theorem realization_iff_matched [Algebra.EssFiniteType ℚ K] :
    (∃! E : B ≃+* A, ∀ (g : Gal(A/K)) (x : B), φ g x = E.symm (g (E x))) ↔
      ∃ (i : Ω →+* A) (h : Aligned φ i j) (𝓕 : Filter (Matched φ)), 𝓕.NeBot ∧
        (∀ x : K, ∀ᶠ P in 𝓕, algebraMap K A x ∈ P.U) ∧
        (∀ y : L, ∀ᶠ P in 𝓕, algebraMap L B y ∈ P.W) ∧
        ∀ (H : OpenSubgroup Gal(A/K)) (x : (imageFixedField φ H)ˣ), Approximate h 𝓕 H x := by
  constructor
  · rintro ⟨E, hE, _⟩
    obtain ⟨𝓕, h𝓕, hK, hL⟩ := matched_filter_of_realization φ E hE
    exact ⟨_, aligned_of_realization φ j E hE, 𝓕, h𝓕, hK, hL,
      approximate_of_realization φ j E hE 𝓕⟩
  rintro ⟨i, h, 𝓕, h𝓕, hK, hL, ha⟩
  exact h.realization 𝓕 hK hL fun H x ↦ (ha H x).bounded

end Nyll.NeukirchUchida.Horizontal
