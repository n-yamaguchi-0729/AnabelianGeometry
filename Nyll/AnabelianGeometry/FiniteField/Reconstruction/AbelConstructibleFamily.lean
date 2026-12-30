/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCharacterProjection

/-! # Constructible conditions on families of characters -/

@[expose] public section

namespace AlgebraicCurve.Constructible

open PrimeSpectrum Topology

variable {K A B I J : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Finite Boolean combinations of equations on a family of characters.
The family need not itself be a set of geometric points of finite type. -/
inductive Family (x : I → A →ₐ[K] K) : (I → Prop) → Prop where
  /-- A coordinate vanishes. -/
  | zero (a : A) : Family x (fun i => x i a = 0)
  /-- Negation of a constructible condition. -/
  | compl {p : I → Prop} (h : Family x p) : Family x (fun i => ¬p i)
  /-- Conjunction of constructible conditions. -/
  | inter {p q : I → Prop} (h : Family x p) (h' : Family x q) : Family x (fun i => p i ∧ q i)
  /-- Disjunction of constructible conditions. -/
  | union {p q : I → Prop} (h : Family x p) (h' : Family x q) : Family x (fun i => p i ∨ q i)

namespace Family

variable {x : I → A →ₐ[K] K} {p q : I → Prop}

theorem congr (h : Family x p) (he : ∀ i, p i ↔ q i) : Family x q := by
  rw [show q = p from funext fun i => propext (he i).symm]
  exact h

theorem const (x : I → A →ₐ[K] K) (r : Prop) : Family x (fun _ => r) := by
  by_cases hr : r
  · exact (zero 0).congr fun i => iff_of_true (map_zero (x i)) hr
  · exact (zero 1).congr fun i => iff_of_false ((map_one (x i)).trans_ne one_ne_zero) hr

theorem all_finset (U : Finset J) {r : J → I → Prop}
    (h : ∀ j ∈ U, Family x (r j)) : Family x (fun i => ∀ j ∈ U, r j i) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    exact (const x True).congr fun _ =>
      iff_of_true trivial (fun _ h => (Finset.notMem_empty _ h).elim)
  | insert j U hj ih =>
    have h₁ := h j (Finset.mem_insert_self _ _)
    have h₂ := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    exact (h₁.inter h₂).congr fun i =>
      (Finset.forall_mem_insert j U (fun k => r k i)).symm

theorem all [Finite J] {r : J → I → Prop}
    (h : ∀ j, Family x (r j)) : Family x (fun i => ∀ j, r j i) := by
  let : Fintype J := Fintype.ofFinite J
  exact (all_finset Finset.univ (fun j _ => h j)).congr fun _ =>
    ⟨fun hm j => hm j (Finset.mem_univ _), fun hm j _ => hm j⟩

theorem some_finset (U : Finset J) {r : J → I → Prop}
    (h : ∀ j ∈ U, Family x (r j)) : Family x (fun i => ∃ j ∈ U, r j i) := by
  refine (all_finset U (r := fun j i => ¬r j i) (fun j hj => (h j hj).compl)).compl.congr ?_
  intro i
  constructor
  · intro hn
    by_contra he
    exact hn fun j hj hr => he ⟨j, hj, hr⟩
  · rintro ⟨j, hj, hr⟩ hn
    exact hn j hj hr

theorem exists_spectrum (h : Family x p) :
    ∃ S : Set (PrimeSpectrum A), IsConstructible S ∧
      ∀ i, p i ↔ characterPrime (x i) ∈ S := by
  induction h with
  | zero a =>
    refine ⟨(basicOpen a : Set (PrimeSpectrum A))ᶜ, isConstructible_basicOpen.compl, ?_⟩
    intro i
    change x i a = 0 ↔ ¬¬x i a = 0
    exact not_not.symm
  | compl _ ih =>
    obtain ⟨S, hS, he⟩ := ih
    exact ⟨Sᶜ, hS.compl, fun i => (he i).not⟩
  | inter _ _ ih ih' =>
    obtain ⟨S, hS, he⟩ := ih
    obtain ⟨T, hT, he'⟩ := ih'
    exact ⟨S ∩ T, hS.inter hT, fun i => and_congr (he i) (he' i)⟩
  | union _ _ ih ih' =>
    obtain ⟨S, hS, he⟩ := ih
    obtain ⟨T, hT, he'⟩ := ih'
    exact ⟨S ∪ T, hS.union hT, fun i => or_congr (he i) (he' i)⟩

theorem of_spectrum {S : Set (PrimeSpectrum A)} (hs : IsConstructible S)
    (he : ∀ i, p i ↔ characterPrime (x i) ∈ S) : Family x p := by
  obtain ⟨U, rfl⟩ := exists_constructibleSetData_iff.mpr hs
  have h (d : BasicConstructibleSetData A) :
      Family x (fun i => characterPrime (x i) ∈ d.toSet) := by
    refine ((all (fun j => Family.zero (x := x) (d.g j))).inter
      (Family.zero d.f).compl).congr ?_
    intro i
    rw [BasicConstructibleSetData.toSet, Set.mem_sdiff, mem_zeroLocus, mem_zeroLocus,
      Set.singleton_subset_iff, Set.range_subset_iff]
    exact Iff.rfl
  refine (some_finset U (fun d _ => h d)).congr ?_
  intro i
  rw [he]
  simp only [ConstructibleSetData.toSet, Set.mem_iUnion]
  constructor
  · rintro ⟨d, hd, hm⟩
    exact ⟨d, hd, hm⟩
  · rintro ⟨d, hd, hm⟩
    exact ⟨d, hd, hm⟩

variable [CommRing B] [Algebra K B]

theorem pullback (y : J → B →ₐ[K] K) (f : A →ₐ[K] B) (u : J → I)
    (hu : ∀ j, (y j).comp f = x (u j)) (h : Family x p) : Family y (fun j => p (u j)) := by
  induction h with
  | zero a =>
    refine (Family.zero (f a)).congr ?_
    intro j
    exact iff_of_eq (congrArg (fun c : K => c = 0) (DFunLike.congr_fun (hu j) a))
  | compl _ ih => exact ih.compl
  | inter _ _ ih ih' => exact ih.inter ih'
  | union _ _ ih ih' => exact ih.union ih'

/-- Projection along a finitely presented algebra. -/
theorem project [IsAlgClosed K] (f : A →ₐ[K] B) (hf : f.FinitePresentation)
    (x : I → A →ₐ[K] K) {r : (B →ₐ[K] K) → Prop} (h : Family id r) :
    Family x (fun i => ∃ y : B →ₐ[K] K, y.comp f = x i ∧ r y) := by
  obtain ⟨S, hs, he⟩ := h.exists_spectrum
  refine of_spectrum (isConstructible_comap_image (f := f.toRingHom) hf hs) ?_
  intro i
  rw [characterPrime_mem_image_iff f (AlgHom.FiniteType.of_finitePresentation hf) (x i) hs]
  exact exists_congr fun y => and_congr_right fun _ => he y

end Family

end AlgebraicCurve.Constructible
