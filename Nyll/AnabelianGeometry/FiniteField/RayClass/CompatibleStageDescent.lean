/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FunctionFields.GaloisEquivariantDescent

/-!
# Descent of compatible field maps from one finite Galois stage

A Galois-equivariant map at one stage determines the map on the original fields.
Compatibility in the ambient fields then forces every other compatible stage map
to restrict to that same map, without further Galois assumptions on those stages.
-/

@[expose] public section

namespace AnabelianGeometry.FiniteField

universe u₁ u₂ v₁ v₂ w₁ w₂ t

/-- Descent at one finite Galois stage gives the unique base-field map compatible
with the ambient map and with every stage map that realizes that ambient map. -/
theorem exists_unique_baseEquiv_of_compatible_galois_stage
    {K₁ : Type u₁} {K₂ : Type u₂} {G₁ : Type w₁} {G₂ : Type w₂}
    [Field K₁] [Field K₂] [Field G₁] [Field G₂]
    [Algebra K₁ G₁] [Algebra K₂ G₂]
    {ι : Type t} (L₁ : ι → Type v₁) (L₂ : ι → Type v₂)
    [∀ i, Field (L₁ i)] [∀ i, Field (L₂ i)]
    [∀ i, Algebra K₁ (L₁ i)] [∀ i, Algebra K₂ (L₂ i)]
    (inc₁ : ∀ i, L₁ i →ₐ[K₁] G₁) (inc₂ : ∀ i, L₂ i →ₐ[K₂] G₂)
    (ambient : G₁ ≃+* G₂) (i₀ : ι)
    [FiniteDimensional K₁ (L₁ i₀)] [FiniteDimensional K₂ (L₂ i₀)]
    [IsGalois K₁ (L₁ i₀)] [IsGalois K₂ (L₂ i₀)]
    (initial : L₁ i₀ ≃+* L₂ i₀)
    (deck : Gal(L₁ i₀/K₁) ≃* Gal(L₂ i₀/K₂))
    (hequiv : ∀ (σ : Gal(L₁ i₀/K₁)) (x : L₁ i₀),
      initial (σ x) = deck σ (initial x))
    (hinitial : ∀ x : L₁ i₀, ambient (inc₁ i₀ x) = inc₂ i₀ (initial x)) :
    ∃! base : K₁ ≃+* K₂,
      (∀ a : K₁, ambient (algebraMap K₁ G₁ a) = algebraMap K₂ G₂ (base a)) ∧
      ∀ (i : ι) (stage : L₁ i ≃+* L₂ i),
        (∀ x : L₁ i, ambient (inc₁ i x) = inc₂ i (stage x)) →
        ∀ a : K₁, stage (algebraMap K₁ (L₁ i) a) = algebraMap K₂ (L₂ i) (base a) := by
  obtain ⟨base, hbaseStage, _⟩ :=
    FieldTheory.exists_unique_galoisEquivariantBaseEquiv initial deck hequiv
  have hbase (a : K₁) :
      ambient (algebraMap K₁ G₁ a) = algebraMap K₂ G₂ (base a) := by
    calc
      ambient (algebraMap K₁ G₁ a) =
          ambient (inc₁ i₀ (algebraMap K₁ (L₁ i₀) a)) :=
        congrArg ambient ((inc₁ i₀).commutes a).symm
      _ = inc₂ i₀ (initial (algebraMap K₁ (L₁ i₀) a)) := hinitial _
      _ = inc₂ i₀ (algebraMap K₂ (L₂ i₀) (base a)) :=
        congrArg (inc₂ i₀) (hbaseStage a)
      _ = algebraMap K₂ G₂ (base a) := (inc₂ i₀).commutes (base a)
  refine ⟨base, ⟨hbase, ?_⟩, ?_⟩
  · intro i stage hstage a
    apply (inc₂ i).injective
    calc
      inc₂ i (stage (algebraMap K₁ (L₁ i) a)) =
          ambient (inc₁ i (algebraMap K₁ (L₁ i) a)) := (hstage _).symm
      _ = ambient (algebraMap K₁ G₁ a) := congrArg ambient ((inc₁ i).commutes a)
      _ = algebraMap K₂ G₂ (base a) := hbase a
      _ = inc₂ i (algebraMap K₂ (L₂ i) (base a)) := ((inc₂ i).commutes (base a)).symm
  · intro other hother
    apply RingEquiv.ext
    intro a
    apply (algebraMap K₂ G₂).injective
    exact (hother.1 a).symm.trans (hbase a)

end AnabelianGeometry.FiniteField
