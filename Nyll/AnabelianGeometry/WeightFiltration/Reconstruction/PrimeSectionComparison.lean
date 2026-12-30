/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NativeOnePointGenericComparison

/-! # A finite-type test for the image of an auxiliary marked section -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AnabelianGeometry.WeightFiltration

/-- A finite-type stage inside the given field carries a principal open
on which every prime-field matching of the two sections yields a matching
over the specified geometric point. -/
@[expose] def HasPrimeSectionComparison
    {K : Type} [Field K] (Ω : Type) [Field Ω] [Algebra K Ω] {B C D : Scheme}
    (a : Spec (.of K) ⟶ B) (c : C ⟶ B) (d : D ⟶ B) (m : B ⟶ C) (n : B ⟶ D) : Prop :=
  ∃ R : Subalgebra ℤ K, R.FG ∧ ∃ l : Spec (.of R) ⟶ B, Spec.algebraMap R K ≫ l = a ∧
    ∃ r : R, r ≠ 0 ∧ ∀ {p : ℕ} [Fact p.Prime] (χ : R →+* ZMod p), χ r ≠ 0 →
      let s := Spec.map (CommRingCat.ofHom χ) ≫ l
      let g := Spec.algebraMap K Ω ≫ a
      MarkedIsomorphismAt c d s (s ≫ m) (s ≫ n) →
      MarkedIsomorphismAt c d g (g ≫ m) (g ≫ n)

/-- Descend the test through a coefficient enlargement, retaining the same
parameter stage and the same nonvanishing condition. -/
theorem HasPrimeSectionComparison.of_baseChange
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {B C D B' : Scheme}
    (a : Spec (.of K) ⟶ B) (c : C ⟶ B) (d : D ⟶ B)
    (m : B ⟶ C) (n : B ⟶ D) (hm : m ≫ c = 𝟙 _) (hn : n ≫ d = 𝟙 _)
    (u : B' ⟶ B) (a' : Spec (.of K) ⟶ B') (ha : a' ≫ u = a)
    (H : HasPrimeSectionComparison Ω a' (pullback.snd c u) (pullback.snd d u)
      (baseChangeBoundarySection c u m hm) (baseChangeBoundarySection d u n hn)) :
    HasPrimeSectionComparison Ω a c d m n := by
  obtain ⟨R, hR, l, hl, r, hr, h⟩ := H
  refine ⟨R, hR, l ≫ u, by rw [← Category.assoc, hl, ha], r, hr, ?_⟩
  intro p hp χ hχ s g hW
  let s' := Spec.map (CommRingCat.ofHom χ) ≫ l
  let g' := Spec.algebraMap K Ω ≫ a'
  have hs : s' ≫ u = s := Category.assoc _ _ _
  have hg : g' ≫ u = g := by unfold g' g; rw [Category.assoc, ha]
  have hW' := (markedIsomorphismAt_baseChange_iff c d m n hm hn u s').mpr (by
    rw [hs]
    exact hW)
  have hG := (markedIsomorphismAt_baseChange_iff c d m n hm hn u g').mp (h χ hχ hW')
  rwa [hg] at hG

/-- Native parameter rings yield the finite-type test over the original
base without identifying any residue field with an algebraic closure. -/
theorem NativeMarkedParameterFamily.hasPrimeSectionComparison
    {K : Type} [Field K] [CharZero K] (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (T S : Subalgebra ℤ K) [IsFractionRing T K] (hle : T ≤ S) (hS : S.FG)
    {C D : Scheme} (c : C ⟶ Spec (.of T)) (d : D ⟶ Spec (.of T)) [IsProper c] [IsProper d]
    [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyConnected c] [GeometricallyConnected d]
    (m : Spec (.of T) ⟶ C) (n : Spec (.of T) ⟶ D) (hm : m ≫ c = 𝟙 _) (hn : n ≫ d = 𝟙 _)
    (F : NativeMarkedParameterFamily K T S Unit Unit (Subalgebra.inclusion hle).toRingHom
      c d (fun _ => m) (fun _ => n) (fun _ => hm) (fun _ => hn)) :
    HasPrimeSectionComparison Ω (Spec.algebraMap T K) c d m n := by
  have : Algebra.FiniteType ℤ S := S.fg_iff_finiteType.mp hS
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  have : IsFractionRing S K := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨a, b, _, hz⟩ := IsFractionRing.div_surjective T z
    exact ⟨Subalgebra.inclusion hle a, Subalgebra.inclusion hle b, hz.symm⟩
  let l := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom)
  have hl : Spec.algebraMap S K ≫ l = Spec.algebraMap T K := by
    unfold l
    rw [Spec.algebraMap, ← Spec.map_comp]
    rfl
  let ι := (algebraMap K Ω).comp (algebraMap S K)
  have hι : Function.Injective ι := (algebraMap K Ω).injective.comp (IsFractionRing.injective S K)
  obtain ⟨r, hr, h⟩ := F.exists_away_primeField_comparison
    (Subalgebra.inclusion hle).toRingHom c d _ _ _ _ ι hι
  refine ⟨S, hS, l, hl, r, hr, ?_⟩
  intro p hp χ hχ s g hW
  have hg : Spec.map (CommRingCat.ofHom ι) ≫ l = g := by
    unfold ι g
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    exact congrArg (fun x => Spec.algebraMap K Ω ≫ x) hl
  rw [← hg]
  exact h χ hχ hW

end AnabelianGeometry.WeightFiltration
