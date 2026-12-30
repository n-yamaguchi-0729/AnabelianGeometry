/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic.Choose
import StacksFrontier.RingTheory.Etale.ResidueFieldColimit

/-!
# Finite étale local extensions with distinct residue classes
-/

public section

open IsLocalRing

universe u

private theorem exists_separable_extension_with_distinct_values
    (k : Type u) [Field k] (n : ℕ) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (_ : Algebra.IsSeparable k K),
      Nonempty (Fin (n + 1) ↪ K) := by
  classical
  rcases finite_or_infinite k with hk | hk
  · have := hk
    obtain hz | ⟨p, hp, hchar⟩ := CharP.exists' k
    · have := hz
      exact ((not_finite_iff_infinite.mpr (inferInstance : Infinite k)) hk).elim
    have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
    let K := FiniteField.Extension k p (n + 1)
    let : Fintype K := Fintype.ofFinite K
    have hcard : Fintype.card (Fin (n + 1)) ≤ Fintype.card K := by
      rw [Fintype.card_fin, Fintype.card_eq_nat_card, FiniteField.natCard_extension]
      exact (Nat.lt_two_pow_self (n := n + 1)).le.trans (Nat.pow_le_pow_left Finite.one_lt_card _)
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
    let lift : K ≃ₐ[k] ULift.{u} K :=
      AlgEquiv.ofCommutes ULift.ringEquiv.symm fun _ => rfl
    exact ⟨ULift.{u} K, inferInstance, inferInstance, AlgEquiv.Algebra.isSeparable lift,
      ⟨f.trans lift.toEquiv.toEmbedding⟩⟩
  · have := hk
    exact ⟨k, inferInstance, inferInstance, inferInstance,
      ⟨Fin.valEmbedding.trans (Infinite.natEmbedding k)⟩⟩

/-- A finite faithfully flat étale local extension with arbitrarily
many distinct residue classes. -/
theorem IsLocalRing.exists_finite_etale_faithfullyFlat_isLocalRing_sub_mem_maximalIdeal_imp_eq
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (n : ℕ) :
    ∃ (R₀ : Type u) (_ : CommRing R₀) (_ : Algebra R R₀) (_ : Module.Finite R R₀)
      (_ : Algebra.Etale R R₀) (_ : Module.FaithfullyFlat R R₀) (_ : IsLocalRing R₀)
      (_ : IsNoetherianRing R₀) (_ : IsLocalHom (algebraMap R R₀)) (x : Fin (n + 1) → R₀),
      ∀ i j, x i - x j ∈ maximalIdeal R₀ → i = j := by
  classical
  obtain ⟨K, _, _, _, ⟨values⟩⟩ :=
    exists_separable_extension_with_distinct_values (ResidueField R) n
  obtain ⟨R', _, _, _, hlocal, stages, hdir, hcovers, hstage, ⟨e⟩⟩ :=
    exists_finiteEtale_directed_residueField_algEquiv R K
  choose x hx using fun i => residue_surjective (R := R') (e.symm (values i))
  choose T hT hmem using fun i => hcovers (x i)
  have hn : stages.Nonempty := ⟨T 0, hT 0⟩
  obtain ⟨S, hS, hbound⟩ := (Finset.univ.image T).sup_le_of_le_directed stages hn hdir
    (fun U hU => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU
      exact ⟨T i, hT i, le_rfl⟩)
  let reps (i : Fin (n + 1)) : S := by
    have hi : T i ≤ (Finset.univ.image T).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem T (Finset.mem_univ i))
    exact ⟨x i, (hi.trans hbound) (hmem i)⟩
  obtain ⟨hfin, het, hloc⟩ := hstage S hS
  have : Algebra.IsIntegral S R' := ⟨fun a => by
    obtain ⟨U, hU, ha⟩ := hcovers a
    have := (hstage U hU).1
    exact ((Algebra.IsIntegral.isIntegral (R := R) (⟨a, ha⟩ : U)).map U.val).tower_top⟩
  have : IsLocalHom (algebraMap S R') := Algebra.IsIntegral.isLocalHom S R'
  have : IsLocalHom (algebraMap R S) := by
    have : IsLocalHom ((algebraMap S R').comp (algebraMap R S)) := by
      rw [← IsScalarTower.algebraMap_eq R S R']
      exact hlocal
    exact isLocalHom_of_comp (algebraMap R S) (algebraMap S R')
  have : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : IsNoetherianRing S := isNoetherian_of_tower R inferInstance
  refine ⟨S, inferInstance, inferInstance, hfin, het, inferInstance, hloc, inferInstance,
    inferInstance, reps, ?_⟩
  intro i j hij
  have hm := map_nonunit (algebraMap S R') _ hij
  rw [map_sub] at hm
  change x i - x j ∈ maximalIdeal R' at hm
  have hres := (residue_eq_zero_iff (x i - x j)).2 hm
  rw [map_sub, hx i, hx j, sub_eq_zero] at hres
  exact values.injective (e.symm.injective hres)
