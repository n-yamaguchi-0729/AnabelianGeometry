/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.FieldTheory.FinitelyGeneratedExtensions
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# A genuine finite field containing the cyclic-cover cusp coordinates

Adjoin one primitive root of unity and one radical for each of the finitely many original
cusp coordinates. This constructs a finite extension, and finite generation of the field is
inherited from the base.
-/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.KummerTheory

/-- A finite set of cusp coordinates has all required cyclic radicals over one
finite extension containing the corresponding roots of unity. -/
theorem exists_finite_cyclic_cusp_field
    (K : Type) [Field K] [CharZero K] (m : ℕ) (hm : 0 < m) (E : Finset K) :
    ∃ L : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K L ∧ HasEnoughRootsOfUnity L m ∧
        ∀ a ∈ E, ∃ b : L, b ^ m = algebraMap K L a := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) m
  choose r hr using fun a : E =>
    IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) a.val) hm
  let S : Set (AlgebraicClosure K) := Set.insert ζ (Set.range r)
  let L := IntermediateField.adjoin K S
  have hζmem : ζ ∈ L := IntermediateField.subset_adjoin K S (Set.mem_insert _ _)
  have hrmem (a : E) : r a ∈ L :=
    IntermediateField.subset_adjoin K S (Set.mem_insert_of_mem _ ⟨a, rfl⟩)
  let : Fintype S := ((Set.finite_range r).insert ζ).fintype
  have hfinite : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin
      (fun _ _ => Algebra.IsIntegral.isIntegral (R := K) _)
  have hprim : IsPrimitiveRoot (⟨ζ, hζmem⟩ : L) m :=
    IsPrimitiveRoot.of_map_of_injective (f := L.subtype) hζ Subtype.val_injective
  refine ⟨L, hfinite, ⟨⟨⟨ζ, hζmem⟩, hprim⟩, rootsOfUnity.isCyclic L m⟩, ?_⟩
  intro a ha
  refine ⟨⟨r ⟨a, ha⟩, hrmem ⟨a, ha⟩⟩, ?_⟩
  apply Subtype.ext
  exact hr ⟨a, ha⟩

/-- The common finite cyclic cusp field remains finitely generated in characteristic zero. -/
theorem exists_fg_cyclic_cusp_field
    (K : Type) [Field K] [CharZero K] (hfg : Field.FG K)
    (m : ℕ) (hm : 0 < m) (E : Finset K) :
    ∃ L : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K L ∧ Field.FG L ∧ HasEnoughRootsOfUnity L m ∧
        ∀ a ∈ E, ∃ b : L, b ^ m = algebraMap K L a := by
  obtain ⟨L, hfinite, hroots, hr⟩ := exists_finite_cyclic_cusp_field K m hm E
  let : FiniteDimensional K L := hfinite
  exact ⟨L, hfinite, FieldTheory.fg_of_finiteDimensional K L hfg, hroots, hr⟩

end AnabelianGeometry.KummerTheory
