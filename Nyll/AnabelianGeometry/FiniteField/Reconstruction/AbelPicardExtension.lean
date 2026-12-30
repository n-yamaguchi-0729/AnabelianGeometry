/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelMissingPoints
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPicardDescent

/-! # The compact curve and linear systems from the open Picard correspondence -/

public section

universe u

namespace AlgebraicCurve.Pic0

open Divisor

variable {K F L : Type u} {α : Type*} [Field K] [IsAlgClosed K]
  [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
  [Field L] [Algebra K L] [IsCurveOver K L] [Algebra.EssFiniteType K L]
  (x : α → Place K F) (y : α → Place K L)
  (hx : Function.Injective x) (hy : Function.Injective y)
  (hfin : Set.Finite (Set.range x)ᶜ) (hfin' : Set.Finite (Set.range y)ᶜ)
  (hg : 0 < genusFF K F) (hg' : genusFF K F = genusFF K L)
  (p : Place K F) (q : Place K L)

local notation "d₁" => IsCurveOver.deg_eq_one_of_isAlgClosed p
local notation "d₂" => IsCurveOver.deg_eq_one_of_isAlgClosed q

include hx hy hfin hfin' hg hg'

/-- A pointed open Picard correspondence determines the unique compact
point correspondence, including all missing places, with its full action
on linear systems. The result is independent of the characteristic. -/
theorem existsUnique_placeDifference_extension (φ : Pic0 K F ≃+ Pic0 K L)
    (hφ : ∀ i, φ (placeDifference p d₁ (x i)) = placeDifference q d₂ (y i)) :
    ∃! e : Place K F ≃ Place K L, (∀ i, e (x i) = y i) ∧
      (∀ v, φ (placeDifference p d₁ v) = placeDifference q d₂ (e v)) ∧
      (∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal) ∧
      (∀ D : Divisor K F, ell (Finsupp.domCongr e D) = ell D) ∧
      ∀ D A : Divisor K F, Finsupp.domCongr e '' {B ∈ completeLinearSystem D | A ≤ B} =
        {B ∈ completeLinearSystem (Finsupp.domCongr e D) | Finsupp.domCongr e A ≤ B} := by
  have : Infinite α := by
    have : Infinite (Place K F) := IsCurveOver.infinite_places p
    by_contra hf
    have : Finite α := Finite.of_not_infinite hf
    have hu := (Set.finite_range x).union hfin
    rw [Set.union_compl_self] at hu
    exact Set.infinite_univ hu
  let E := Modulus.zeroEquivPic0 (K := K) (F := F)
  let E' := Modulus.zeroEquivPic0 (K := K) (F := L)
  let ψ := E.trans (φ.trans E'.symm)
  have he (v : Place K F) : E ((0 : Modulus K F).classAbel p rfl d₁ v) =
      placeDifference p d₁ v :=
    Modulus.toPic0_classAbel_of_away 0 p rfl d₁ v rfl
  have he' (w : Place K L) : E' ((0 : Modulus K L).classAbel q rfl d₂ w) =
      placeDifference q d₂ w :=
    Modulus.toPic0_classAbel_of_away 0 q rfl d₂ w rfl
  have hcomp (z : (0 : Modulus K F).ClassGroupZero) : E' (ψ z) = φ (E z) :=
    E'.apply_symm_apply _
  have hi (v : Place K F) (w : Place K L) :
      ψ ((0 : Modulus K F).classAbel p rfl d₁ v) = (0 : Modulus K L).classAbel q rfl d₂ w ↔
        φ (placeDifference p d₁ v) = placeDifference q d₂ w := by
    refine E'.injective.eq_iff.symm.trans ?_
    rw [hcomp, he, he']
  obtain ⟨e, ⟨he₁, he₂, he₃⟩, hu⟩ := Modulus.existsUnique_classAbel_extension
    x y hx hy hfin' hg hg' 0 0 p rfl q rfl rfl rfl ψ (fun i => (hi _ _).mpr (hφ i)) hfin
  refine ⟨e, ⟨he₁, fun v => (hi _ _).mp (he₂ v), he₃⟩, ?_⟩
  rintro g ⟨hg₁, hg₂, hg₃⟩
  exact hu g ⟨hg₁, fun v => (hi _ _).mpr (hg₂ v), hg₃⟩

/-- Generalized Abel classes and preservation of the forgetful kernel
supply both the ordinary Picard isomorphism and the compact correspondence. -/
theorem exists_extension_of_classAbel_ker (m : Modulus K F) (n : Modulus K L)
    (hp : m p = 0) (hq : n q = 0) (hx' : ∀ i, m (x i) = 0) (hy' : ∀ i, n (y i) = 0)
    (θ : m.ClassGroupZero ≃+ n.ClassGroupZero)
    (hker : ∀ z, n.toPic0 (θ z) = 0 ↔ m.toPic0 z = 0)
    (hθ : ∀ i, θ (m.classAbel p hp d₁ (x i)) = n.classAbel q hq d₂ (y i)) :
    ∃ φ : Pic0 K F ≃+ Pic0 K L, (∀ z, φ (m.toPic0 z) = n.toPic0 (θ z)) ∧
      ∃! e : Place K F ≃ Place K L, (∀ i, e (x i) = y i) ∧
        (∀ v, φ (placeDifference p d₁ v) = placeDifference q d₂ (e v)) ∧
        (∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal) ∧
        (∀ D : Divisor K F, ell (Finsupp.domCongr e D) = ell D) ∧
        ∀ D A : Divisor K F, Finsupp.domCongr e '' {B ∈ completeLinearSystem D | A ≤ B} =
          {B ∈ completeLinearSystem (Finsupp.domCongr e D) | Finsupp.domCongr e A ≤ B} := by
  obtain ⟨φ, hqφ, hφ⟩ := m.exists_pic0Equiv_placeDifference_of_ker n θ hker
    p hp d₁ q hq d₂ x y hx' hy' hθ
  exact ⟨φ, hqφ, existsUnique_placeDifference_extension x y hx hy hfin hfin' hg hg' p q φ hφ⟩

end AlgebraicCurve.Pic0
