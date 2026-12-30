/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Polynomial.Quotient
public import Nyll.EtaleFundamentalGroups.Kummer.IteratedRadical.Basic
public import Nyll.EtaleFundamentalGroups.Kummer.RootCovers.Local.Basic

/-!
# Locality of finite iterated Kummer root covers

At each stage we either adjoin a positive root of a closed-point element
or use the canonical identification of a degree-one extension with the base.
The resulting ring is local and the original maximal ideal maps into its
maximal ideal.

The resulting `IsLocalRing` proofs are theorems, not global recursive instances.  Consumers install
one proof locally when needed.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

open Polynomial

universe u

/-- A degree-one root-adjunction is canonically the base algebra. -/
def adjoinRootOneAlgEquiv
    {R : Type u} [CommRing R] (a : R) :
    AdjoinRoot (X ^ 1 - C a) ≃ₐ[R] R := by
  refine (AdjoinRoot.algEquivOfEq R (X ^ 1 - C a) (X - C a) ?_).trans ?_
  · simp only [pow_one]
  · change (R[X] ⧸ Ideal.span ({X - C a} : Set R[X])) ≃ₐ[R] R
    exact Polynomial.quotientSpanXSubCAlgEquiv a

/-- The algebra map into a degree-one root-adjunction is bijective. -/
theorem algebraMap_bijective_adjoinRootOne
    {R : Type u} [CommRing R] (a : R) :
    Function.Bijective (algebraMap R (AdjoinRoot (X ^ 1 - C a))) := by
  let e := adjoinRootOneAlgEquiv a
  have he : (e.symm : R → AdjoinRoot (X ^ 1 - C a)) =
      algebraMap R (AdjoinRoot (X ^ 1 - C a)) := by
    funext x
    exact e.symm.commutes x
  rw [← he]
  exact e.symm.bijective

/-- A positive one-step root cover is local when either the radicand is in the
closed point or the root-adjunction is the trivial degree-one stage. -/
theorem isLocalRing_adjoinRoot_X_pow_sub_C_of_mem_or_eq_one
    {R : Type u} [CommRing R] [IsLocalRing R]
    {n : ℕ} (hn : 0 < n) {a : R}
    (hstage : a ∈ IsLocalRing.maximalIdeal R ∨ n = 1) :
    IsLocalRing (AdjoinRoot (X ^ n - C a)) := by
  rcases hstage with ha | rfl
  · exact isLocalRing_adjoinRoot_X_pow_sub_C hn ha
  · exact (adjoinRootOneAlgEquiv a).symm.toRingEquiv.isLocalRing

/-- A positive iterated root cover is local if every stage either adjoins a
root of a closed-point element or has exponent one. -/
theorem isLocalRing_iteratedRadical_of_mem_or_eq_one
    {A : Type u} [CommRing A] [IsLocalRing A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A)
    (hn : ∀ i, 0 < n i)
    (hstage : ∀ i, a i ∈ IsLocalRing.maximalIdeal A ∨ n i = 1) :
    IsLocalRing (iteratedRadical A r n a) := by
  induction r with
  | zero =>
      change IsLocalRing A
      infer_instance
  | succ r ih =>
      let T : CommAlgCat.{u} A :=
        iteratedRadical A r (Fin.init n) (Fin.init a)
      let : IsLocalRing T :=
        ih (Fin.init n) (Fin.init a)
          (fun i ↦ hn i.castSucc) (fun i ↦ hstage i.castSucc)
      let : Module.FaithfullyFlat A T :=
        faithfullyFlat_iteratedRadical
          (Fin.init n) (Fin.init a) (fun i ↦ hn i.castSucc)
      change IsLocalRing (AdjoinRoot
        (X ^ n (Fin.last r) - C (algebraMap A T (a (Fin.last r)))))
      apply isLocalRing_adjoinRoot_X_pow_sub_C_of_mem_or_eq_one (hn (Fin.last r))
      rcases hstage (Fin.last r) with ha | heq
      · exact Or.inl (map_nonunit (algebraMap A T) _ ha)
      · exact Or.inr heq

/-- A finite iterated positive Kummer root cover of closed-point elements is local. -/
theorem isLocalRing_iteratedRadical
    {A : Type u} [CommRing A] [IsLocalRing A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A)
    (hn : ∀ i, 0 < n i)
    (ha : ∀ i, a i ∈ IsLocalRing.maximalIdeal A) :
    IsLocalRing (iteratedRadical A r n a) :=
  isLocalRing_iteratedRadical_of_mem_or_eq_one n a hn (fun i ↦ Or.inl (ha i))

end EtaleFundamentalGroups.Kummer

end
