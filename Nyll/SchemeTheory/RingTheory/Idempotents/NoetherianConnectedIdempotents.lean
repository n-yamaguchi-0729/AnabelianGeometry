/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.Tactic.Choose
public import StacksFrontier.Topology.Noetherian.LocallyConnected
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Orthogonal idempotents of a Noetherian spectrum -/

@[expose] public section

open TopologicalSpace PrimeSpectrum

universe u

/-- The connected components of a Noetherian spectrum give a complete family of idempotents. -/
theorem IsNoetherianRing.exists_completeOrthogonalIdempotents_forall_connectedSpace_primeSpectrum
    (R : Type u) [CommRing R] [IsNoetherianRing R] :
    ∃ (m : ℕ) (e : Fin m → R), CompleteOrthogonalIdempotents e ∧
      ∀ i, ConnectedSpace (PrimeSpectrum (Localization.Away (e i))) := by
  classical
  let Components := ConnectedComponents (PrimeSpectrum R)
  let : Finite Components := NoetherianSpace.finite_connectedComponents (PrimeSpectrum R)
  let : Fintype Components := Fintype.ofFinite Components
  have hFiber (c : Components) :
      IsClopen (ConnectedComponents.mk ⁻¹' {c}) ∧ IsConnected (ConnectedComponents.mk ⁻¹' {c}) := by
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    exact ⟨isClopen_connectedComponent_of_finite_connectedComponents p,
      isConnected_connectedComponent⟩
  let U (c : Components) : Clopens (PrimeSpectrum R) := ⟨_, (hFiber c).1⟩
  let E := isIdempotentElemEquivClopens (R := R)
  let e (c : Components) : R := (E.symm (U c)).val
  have hOrth : OrthogonalIdempotents e := by
    refine ⟨fun c => (E.symm (U c)).property, fun {c d} hcd => ?_⟩
    have hInf : U c ⊓ U d = ⊥ := by
      ext p
      change (ConnectedComponents.mk p = c ∧ ConnectedComponents.mk p = d) ↔ False
      exact iff_false_intro fun h => hcd (h.1.symm.trans h.2)
    have hMul := isIdempotentElemEquivClopens_symm_inf (U c) (U d)
    rw [hInf, isIdempotentElemEquivClopens_symm_bot] at hMul
    exact (congrArg Subtype.val hMul).symm
  -- Finite unions of the pairwise disjoint clopens correspond to sums of their idempotents.
  have hSum (s : Finset Components) :
      (E.symm (s.sup U)).val = ∑ c ∈ s, e c := by
    induction s using Finset.induction_on with
    | empty =>
      change (E.symm ⊥).val = ∑ c ∈ (∅ : Finset Components), e c
      rw [Finset.sum_empty]
      exact congrArg Subtype.val (isIdempotentElemEquivClopens_symm_bot (R := R))
    | @insert c s hc ih =>
      have hProduct : e c * (∑ d ∈ s, e d) = 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun d hd => hOrth.ortho fun h => hc (h.symm ▸ hd)
      rw [Finset.sup_insert, Finset.sum_insert hc]
      calc
        (E.symm (U c ⊔ s.sup U)).val =
            e c + (E.symm (s.sup U)).val - e c * (E.symm (s.sup U)).val :=
          congrArg Subtype.val (isIdempotentElemEquivClopens_symm_sup (U c) (s.sup U))
        _ = e c + (∑ d ∈ s, e d) := by rw [ih, hProduct, sub_zero]
  have hCover : (Finset.univ : Finset Components).sup U = ⊤ := by
    apply top_unique
    intro p _
    exact Finset.le_sup (f := U) (Finset.mem_univ (ConnectedComponents.mk p)) (show
      p ∈ U (ConnectedComponents.mk p) from rfl)
  have hComplete : CompleteOrthogonalIdempotents e := by
    refine ⟨hOrth, (hSum Finset.univ).symm.trans ?_⟩
    rw [hCover]
    exact congrArg Subtype.val (isIdempotentElemEquivClopens_symm_top (R := R))
  have hConnected (c : Components) :
      ConnectedSpace (PrimeSpectrum (Localization.Away (e c))) := by
    have hOpen := basicOpen_isIdempotentElemEquivClopens_symm (R := R) (U c)
    have hRange := (localization_away_comap_range (Localization.Away (e c)) (e c)).trans
      (congrArg (fun V : Opens (PrimeSpectrum R) => (V : Set (PrimeSpectrum R))) hOpen)
    let iso := (localization_away_isOpenEmbedding (Localization.Away (e c)) (e c)).isEmbedding
      |>.toHomeomorph |>.trans (Homeomorph.setCongr hRange)
    exact iso.connectedSpace_iff.mpr (Subtype.connectedSpace (hFiber c).2)
  let index := (Fintype.equivFin Components).symm
  exact ⟨_, e ∘ index, (CompleteOrthogonalIdempotents.equiv index).mpr hComplete,
    fun i => hConnected (index i)⟩
