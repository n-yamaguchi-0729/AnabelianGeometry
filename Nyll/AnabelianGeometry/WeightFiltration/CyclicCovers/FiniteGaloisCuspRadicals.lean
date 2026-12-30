/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

/-!
# Finite Galois constants for the cyclic cusp cover

The finite Galois field already splitting the cusps can be enlarged within the
same algebraic closure to contain all roots of unity of the chosen order and
all radicals of finitely many specified cusp coordinates.
-/

@[expose] public section

namespace AnabelianGeometry.WeightFiltration

/-- Enlarge the given finite Galois field to contain all roots of unity of
order dividing `m` and all `m`th roots of the specified cusp coordinates. -/
theorem exists_finiteGalois_cuspRadicals
    (k κ : Type*) [Field k] [Field κ] [Algebra k κ] [IsGalois k κ] [IsAlgClosed κ]
    (E : FiniteGaloisIntermediateField k κ) (S : Finset κ) (m : ℕ) (hm : 0 < m) :
    ∃ L : FiniteGaloisIntermediateField k κ, E ≤ L ∧
      (∀ z : κ, z ^ m = 1 → z ∈ L.toIntermediateField) ∧
      ∀ a ∈ S, (∀ z : κ, z ^ m = a → z ∈ L.toIntermediateField) ∧
        ∃ z : L, (z : κ) ^ m = a := by
  classical
  let B := (insert 1 S).biUnion (fun a => Polynomial.nthRootsFinset m a)
  let _ : Finite (B : Set κ) := B.finite_toSet.to_subtype
  let R := FiniteGaloisIntermediateField.adjoin k (B : Set κ)
  let L := E ⊔ R
  have hRL : R.toIntermediateField ≤ L.toIntermediateField :=
    (FiniteGaloisIntermediateField.le_iff R L).mp le_sup_right
  have hroot (a z : κ) (ha : a ∈ insert 1 S) (hz : z ^ m = a) :
      z ∈ L.toIntermediateField :=
    hRL (FiniteGaloisIntermediateField.subset_adjoin k (B : Set κ)
      (Finset.mem_biUnion.mpr ⟨a, ha, (Polynomial.mem_nthRootsFinset hm a).mpr hz⟩))
  refine ⟨L, le_sup_left, fun z hz => hroot 1 z (Finset.mem_insert_self _ _) hz, ?_⟩
  intro a ha
  have hmem : a ∈ insert 1 S := Finset.mem_insert_of_mem ha
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq a hm
  exact ⟨fun w hw => hroot a w hmem hw, ⟨⟨z, hroot a z hmem hz⟩, hz⟩⟩

/-- The root inclusion in the chosen field supplies the roots-of-unity
instance needed to identify the cyclic deck action there. -/
theorem hasEnoughRootsOfUnity_of_cuspRadicalConstants
    (k κ : Type*) [Field k] [Field κ] [Algebra k κ]
    (L : IntermediateField k κ) (m : ℕ) [NeZero m] [HasEnoughRootsOfUnity κ m]
    (hroot : ∀ z : κ, z ^ m = 1 → z ∈ L) :
    HasEnoughRootsOfUnity L m := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot κ m
  let z : L := ⟨ζ, hroot ζ hζ.pow_eq_one⟩
  have h : IsPrimitiveRoot (algebraMap L κ z) m := hζ
  exact ⟨⟨z, h.of_map_of_injective (algebraMap L κ).injective⟩, rootsOfUnity.isCyclic L m⟩

/-- Cusp coordinates of the original finite splitting field have roots in
one Galois enlargement, with the equations in that enlargement and the
roots-of-unity instance for its cyclic covers. -/
theorem exists_finiteGalois_cuspCoordinateRadicals
    (k κ : Type*) [Field k] [Field κ] [Algebra k κ] [IsGalois k κ] [IsAlgClosed κ]
    (E : FiniteGaloisIntermediateField k κ) (S : Finset E)
    (m : ℕ) [NeZero m] [HasEnoughRootsOfUnity κ m] :
    ∃ (L : FiniteGaloisIntermediateField k κ) (hEL : E ≤ L),
      let i := IntermediateField.inclusion ((FiniteGaloisIntermediateField.le_iff E L).mp hEL)
      HasEnoughRootsOfUnity L m ∧
      (∀ z : κ, z ^ m = 1 → z ∈ L.toIntermediateField) ∧
      ∀ a ∈ S, ∃ z : L, z ^ m = i a := by
  classical
  let U := S.image (fun a : E => (a : κ))
  obtain ⟨L, hEL, hμ, hR⟩ := exists_finiteGalois_cuspRadicals k κ E U m (NeZero.pos m)
  refine ⟨L, hEL, hasEnoughRootsOfUnity_of_cuspRadicalConstants k κ L.toIntermediateField m hμ,
    hμ, ?_⟩
  intro a ha
  have haU : (a : κ) ∈ U := Finset.mem_image.mpr ⟨a, ha, rfl⟩
  obtain ⟨z, hz⟩ := (hR (a : κ) haU).2
  exact ⟨z, Subtype.ext hz⟩

end AnabelianGeometry.WeightFiltration
