/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Geometric
public import Nyll.NeukirchUchida.Horizontal.SliceTests

/-!
# Reconstruction from finite multiplicative rank

A fixed finite set of functions may be used with unbounded exponents, and
the representatives may be multiplied by arbitrary algebraic constants.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IntermediateField KummerMap

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero A]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}

/-- Representatives can be taken from a fixed finitely generated subgroup
up to arbitrary algebraic constants. -/
def FiniteRankReps (p : ∀ n : ℕ, n ≠ 0 → Classes n K) : Prop :=
  ∃ M : Submodule ℤ (Additive Kˣ), M.FG ∧
    ∀ n hn, ∃ (y : M) (c : (algebraicClosure ℚ K)ˣ),
      p n hn = classOf n (Units.map (algebraMap _ K).toMonoidHom c * y.val.toMul)

/-- In positive dimension the parameter tests include cofinal simultaneous
integrality on the two base fields. -/
theorem HasSlices.cofinal (h : HasSlices φ) (hd : Algebra.trdeg ℚ K ≠ 0) :
    ∃ 𝓕 : Filter (Matched φ), 𝓕.NeBot ∧
      (∀ x : K, ∀ᶠ P in 𝓕, algebraMap K A x ∈ P.U) ∧
      (∀ y : L, ∀ᶠ P in 𝓕, algebraMap L B y ∈ P.W) := by
  classical
  obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.mp hd).transcendental
  have ht' := (transcendental_algebraMap_iff (algebraMap K A).injective).mpr ht
  choose k p _ hU hW using fun s : Finset A × Finset B ↦
    (h _ ht' _ s.1.finite_toSet _ s.2.finite_toSet).exists
  refine ⟨map p atTop, inferInstance, fun x ↦ eventually_map.mpr ?_,
    fun y ↦ eventually_map.mpr ?_⟩
  · filter_upwards [eventually_ge_atTop (({algebraMap K A x}, ∅) : Finset A × Finset B)]
      with s hs
    exact hU s (hs.1 (Finset.mem_singleton_self _))
  · filter_upwards [eventually_ge_atTop ((∅, {algebraMap L B y}) : Finset A × Finset B)]
      with s hs
    exact hW s (hs.2 (Finset.mem_singleton_self _))

variable {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B] [Algebra.EssFiniteType ℚ K]

/-- A reconstruction criterion for positive transcendence degree using
matched decomposition groups and finite multiplicative rank. -/
theorem realization_iff_finiteRank (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (j : Ω →+* B)
    (hd : Algebra.trdeg ℚ K ≠ 0) :
    (∃! E : B ≃+* A, ∀ (g : Gal(A/K)) (x : B), φ g x = E.symm (g (E x))) ↔
      HasSlices φ ∧ ∃ (i : Ω →+* A) (h : Aligned φ i j),
        ∀ (H : OpenSubgroup Gal(A/K)) (x : (imageFixedField φ H)ˣ),
          FiniteRankReps (fun n hn ↦
            kummerClasses φ H (compareRoots i j) (h.equivariant H) n hn x) := by
  constructor
  · intro he
    obtain ⟨i, h, _, _, _, _, ha⟩ := (realization_iff_finiteSpan φ j).mp he
    obtain ⟨e, he, _⟩ := he
    refine ⟨slices_of_realization φ e he, i, h, fun H x ↦ ?_⟩
    let F := fixedField H.toSubgroup
    have : FiniteDimensional K F := finiteDimensional_fixedField_of_isOpen _ H.isOpen
    have : Algebra.EssFiniteType ℚ F := Algebra.EssFiniteType.comp ℚ K F
    obtain ⟨s, hs, hex⟩ := ha H x
    obtain ⟨y, hy⟩ := exists_rep_mod_constants (h.coherent H x) hs (fun n hn ↦ by
      have : NeZero n := ⟨hn⟩
      exact hex n)
    refine ⟨Submodule.span ℤ {Additive.ofMul y}, Submodule.fg_span_singleton _, fun n hn ↦ ?_⟩
    exact ⟨⟨_, Submodule.subset_span (Set.mem_singleton _)⟩, hy n hn⟩
  rintro ⟨hs, i, h, hr⟩
  obtain ⟨𝓕, h𝓕, hK, hL⟩ := hs.cofinal hd
  apply h.realization_of_geometric 𝓕 hK hL
  intro H x
  have : FiniteDimensional K (fixedField H.toSubgroup) :=
    finiteDimensional_fixedField_of_isOpen _ H.isOpen
  have : Algebra.EssFiniteType ℚ (fixedField H.toSubgroup) := Algebra.EssFiniteType.comp ℚ K _
  obtain ⟨M, hM, he⟩ := hr H x
  exact exists_rep_of_finiteRank hM (h.coherent H x) he (hs.unitTests h H x hM)

end Nyll.NeukirchUchida.Horizontal
