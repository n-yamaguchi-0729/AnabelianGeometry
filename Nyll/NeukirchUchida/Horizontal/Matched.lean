/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.AlignedPlaces
public import Nyll.NeukirchUchida.Horizontal.FiniteResidue

/-!
# Realization from decomposition groups and bounded Kummer approximations

Only the places on the two base fields require a cofinality test. The same
prolongations, with their inclusions of decomposition groups, work in the
whole Galois tower.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IsLocalRing IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]

/-- Prolongations of two number field places with a one-sided inclusion of
their decomposition groups. -/
structure Matched (φ : Gal(A/K) ≃ₜ* Gal(B/L)) where
  /-- Place on the first algebraic closure. -/
  U : ValuationSubring A
  /-- Place on the second algebraic closure. -/
  W : ValuationSubring B
  /-- Number field residue on the first base field. -/
  [left : NumberField (ResidueField (U.comap (algebraMap K A)))]
  /-- Number field residue on the second base field. -/
  [right : NumberField (ResidueField (W.comap (algebraMap L B)))]
  /-- The comparison sends each decomposition element to a decomposition element. -/
  decomp : ∀ g ∈ U.decompositionSubgroup K, φ g ∈ W.decompositionSubgroup L

attribute [instance] Matched.left Matched.right

variable {φ : Gal(A/K) ≃ₜ* Gal(B/L)} [CharZero K] [CharZero L]
    [IsAlgClosure K A] [IsAlgClosure L B]

instance (H : OpenSubgroup Gal(A/K)) (P : Matched φ) :
    NumberField (ResidueField (P.U.comap (algebraMap (fixedField H.toSubgroup) A))) :=
  numberField_at_level K P.U H

instance (H : OpenSubgroup Gal(A/K)) (P : Matched φ) :
    NumberField (ResidueField (P.W.comap (algebraMap (imageFixedField φ H) B))) :=
  numberField_at_level L P.W (KummerMap.target φ H)

private theorem map_bound {ι κ E : Type*} [Field E] [CharZero E] (u : ι → κ)
    {F : Filter ι} {V : ι → ValuationSubring E} {W : κ → ValuationSubring E}
    [∀ i, NumberField (ResidueField (V i))] [∀ j, NumberField (ResidueField (W j))]
    {p : ∀ n : ℕ, n ≠ 0 → KummerMap.Classes n E}
    (hv : ∀ i, W (u i) = V i) (h : BoundedLift F V p) : BoundedLift (map u F) W p := by
  obtain ⟨s, hs, hb, ht⟩ := h
  refine ⟨s, hs, eventually_map.mpr ?_, ht⟩
  filter_upwards [hb] with i hi
  let bound (A : ValuationSubring E) [NumberField (ResidueField A)] :=
    ∃ B : ℝ, ∀ a : A, (a : E) ∈ Units.val '' s → Height.mulHeight₁ (residue _ a) ≤ B
  have transfer (A B : ValuationSubring E) [NumberField (ResidueField A)]
      [NumberField (ResidueField B)] (he : A = B) : bound B → bound A := by
    subst B
    exact id
  exact transfer _ _ (hv i) hi

variable {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {i : Ω →+* A} {j : Ω →+* B} (h : Aligned φ i j)

/-- A single family of matched places on the base suffices for the
realization criterion throughout the finite-level tower. -/
theorem Aligned.realization [Algebra.EssFiniteType ℚ K] (𝓕 : Filter (Matched φ)) [𝓕.NeBot]
    (hK : ∀ x : K, ∀ᶠ P in 𝓕, algebraMap K A x ∈ P.U)
    (hL : ∀ y : L, ∀ᶠ P in 𝓕, algebraMap L B y ∈ P.W)
    (hb : ∀ (H : OpenSubgroup Gal(A/K)) (x : (imageFixedField φ H)ˣ),
      BoundedLift 𝓕 (fun P ↦ P.U.comap (algebraMap (fixedField H.toSubgroup) A))
        (fun n hn ↦ kummerClasses φ H (compareRoots i j) (h.equivariant H) n hn x)) :
    ∃! e : B ≃+* A, ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x)) := by
  apply (realization_iff_kummerPlaces φ).mpr
  intro H
  choose p hp' hp hc using fun P : Matched φ ↦
    h.compatible P.U P.W H (fun g hg _ ↦ P.decomp g hg)
  refine ⟨compareRoots i j, h.equivariant H, map p 𝓕, inferInstance, ?_, ?_,
    eventually_map.mpr (Eventually.of_forall hc), fun x ↦ map_bound p hp (hb H x)⟩
  · intro x
    apply eventually_map.mpr
    filter_upwards [eventually_integral_algebraic L hL (x : B)] with P hP
    rw [hp']
    exact hP
  · intro y
    apply eventually_map.mpr
    filter_upwards [eventually_integral_algebraic K hK (y : A)] with P hP
    rw [hp]
    exact hP

end Nyll.NeukirchUchida.Horizontal
