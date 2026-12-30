/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.MumfordTruncation
public import Nyll.AlgebraicCurves.Cohomology.Cech.BaseChange.TwoChartCechMumfordBijectiveKerMapBaseChange

public import Nyll.AlgebraicCurves.Cohomology.Cech.BaseChange.TwoChartCechMumfordBijectiveCokerMapBaseChange
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech

/-! # Descent through finite presentations of cokernels -/

@[expose] public section

universe u

open TwoChartCech TwoChartCech.Mumford
open scoped TensorProduct

namespace Module.FiniteReplacement

variable {R : Type u} [CommRing R] {X Y Z : Type u}
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

theorem onRange (f : X →ₗ[R] Y) (A : Type u) [CommRing A] [Algebra R A] :
    LinearMap.range (f.ker.subtype.baseChange A) = LinearMap.ker (f.baseChange A) ↔
      Function.Surjective (kerBaseChangeHom f A) := by
  constructor
  · intro eq y
    obtain ⟨x, hx⟩ := (show y.val ∈ LinearMap.range (f.ker.subtype.baseChange A) by
      rw [eq]
      exact y.property)
    exact ⟨x, Subtype.ext hx⟩
  · intro surj
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact (kerBaseChangeHom f A x).property
    · intro x hx
      obtain ⟨y, hy⟩ := surj ⟨x, hx⟩
      exact ⟨y, congrArg Subtype.val hy⟩

theorem onInclusion (f : X →ₗ[R] Y) (A : Type u) [CommRing A] [Algebra R A] :
    Function.Injective (f.ker.subtype.baseChange A) ↔
      Function.Injective (kerBaseChangeHom f A) :=
  ⟨fun h _ _ e => h (congrArg Subtype.val e), fun h _ _ e => h (Subtype.ext e)⟩

section Descent

variable (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) (zero : g ∘ₗ f = 0)
  [Module.Finite R (Z ⧸ LinearMap.range g)]

/-- Send a boundary to the relation with zero free coordinate. -/
private noncomputable def boundary : X →ₗ[R] K0 g :=
  kerToK0 g ∘ₗ f.codRestrict g.ker (fun x => LinearMap.congr_fun zero x)

private theorem projection : ι0 g ∘ₗ boundary f g zero = f := rfl

private theorem vanish : dK g ∘ₗ boundary f g zero = 0 := LinearMap.ext fun _ => rfl

private theorem sameKernel : LinearMap.ker (boundary f g zero) = LinearMap.ker f := by
  ext x
  constructor
  · intro h
    exact (congrArg (ι0 g) (LinearMap.mem_ker.mp h)).trans (map_zero _)
  · intro h
    exact Subtype.ext (Prod.ext (LinearMap.mem_ker.mp h) rfl)

private theorem comparison [Module.Flat R Z] (A : Type u) [CommRing A] [Algebra R A] :
    LinearMap.ker ((boundary f g zero).baseChange A) = LinearMap.ker (f.baseChange A) ∧
      (LinearMap.ker (g.baseChange A) ≤ LinearMap.range (f.baseChange A) →
        LinearMap.ker ((dK g).baseChange A) ≤
          LinearMap.range ((boundary f g zero).baseChange A)) := by
  let b := (boundary f g zero).baseChange A
  have cycle (x) : b x ∈ LinearMap.ker ((dK g).baseChange A) := by
    change (dK g).baseChange A ((boundary f g zero).baseChange A x) = 0
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, vanish, LinearMap.baseChange_zero,
      LinearMap.zero_apply]
  let t := kerMapBaseChange (dK g) g (ι0 g) (ι1 g) (comm g) A
  have inj : Function.Injective t := (bijective_kerMapBaseChange g A).1
  have first (x) : (t ⟨b x, cycle x⟩).val = (f.baseChange A) x :=
    LinearMap.congr_fun (show (ι0 g).baseChange A ∘ₗ b = f.baseChange A by
      unfold b
      rw [← LinearMap.baseChange_comp, projection]) x
  constructor
  · ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← first]
    change b x = 0 ↔ _
    constructor
    · intro e
      exact congrArg Subtype.val ((congrArg t (show (⟨b x, cycle x⟩ : LinearMap.ker
        ((dK g).baseChange A)) = 0 from Subtype.ext e)).trans (map_zero t))
    · intro e
      have et : t ⟨b x, cycle x⟩ = 0 := Subtype.ext e
      exact congrArg Subtype.val (inj (et.trans (map_zero t).symm))
  · intro exactAt y hy
    obtain ⟨x, hx⟩ := exactAt (t ⟨y, hy⟩).property
    have et : t ⟨b x, cycle x⟩ = t ⟨y, hy⟩ := Subtype.ext ((first x).trans hx)
    exact ⟨x, congrArg Subtype.val (inj et)⟩

/-- The new cokernel is an extension of a submodule of the free term by a
quotient of the original cohomology. -/
private theorem finiteCoker [IsNoetherianRing R]
    [Module.Finite R (g.ker ⧸ f.range.comap g.ker.subtype)] :
    Module.Finite R (K0 g ⧸ LinearMap.range (boundary f g zero)) := by
  let D := (boundary f g zero).range
  let q := D.liftQ (dK g) (LinearMap.range_le_ker_iff.mpr (vanish f g zero))
  let a := (f.range.comap g.ker.subtype).liftQ (D.mkQ ∘ₗ kerToK0 g) (by
    rintro x ⟨y, hy⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, Subtype.ext (Prod.ext hy rfl)⟩)
  have : Module.Finite R q.range := inferInstance
  refine Module.Finite.of_exact (f := a) (g := q.rangeRestrict) ?_ q.surjective_rangeRestrict
  intro z
  constructor
  · intro hz
    obtain ⟨w, rfl⟩ := D.mkQ_surjective z
    have hw : dK g w = 0 := congrArg Subtype.val hz
    have cycle : ι0 g w ∈ g.ker := by
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, Mumford.comm, LinearMap.comp_apply,
        hw, map_zero]
    exact ⟨Submodule.Quotient.mk ⟨ι0 g w, cycle⟩,
      congrArg D.mkQ (show kerToK0 g ⟨ι0 g w, cycle⟩ = w from Subtype.ext (Prod.ext rfl hw.symm))⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨x, rfl⟩ := (f.range.comap g.ker.subtype).mkQ_surjective v
    exact Subtype.ext rfl

end Descent

section Presentation

variable (g : X →ₗ[R] Y) [Module.Finite R (Y ⧸ g.range)]
  (A : Type u) [CommRing A] [Algebra R A]

private theorem transfer [Module.Flat R Y] :
    (LinearMap.range ((dK g).ker.subtype.baseChange A) = LinearMap.ker ((dK g).baseChange A) →
      LinearMap.range (g.ker.subtype.baseChange A) = LinearMap.ker (g.baseChange A)) ∧
    (Function.Injective ((dK g).ker.subtype.baseChange A) →
      Function.Injective (g.ker.subtype.baseChange A)) := by
  let t := kerMap (dK g) g (ι0 g) (ι1 g) (comm g)
  have ht : Function.Bijective t :=
    kerMap_bijective_of_baseChange_self _ _ _ _ _ (bijective_kerMapBaseChange g R)
  let e := (LinearEquiv.ofBijective t ht).baseChange R A _ _
  let j := kerMapBaseChange (dK g) g (ι0 g) (ι1 g) (comm g) A
  have hj : Function.Bijective j := bijective_kerMapBaseChange g A
  have sq : (kerBaseChangeHom g A : _ → _) ∘ e =
      (j : _ → _) ∘ kerBaseChangeHom (dK g) A :=
    funext fun x => (kerMapBaseChange_kerBaseChangeHom _ _ _ _ (comm g) A x).symm
  rw [onRange, onRange, onInclusion, onInclusion]
  constructor
  · intro h
    apply Function.Surjective.of_comp (g := e)
    rw [sq]
    exact hj.2.comp h
  · intro h
    apply (Function.Injective.of_comp_iff' _ e.bijective).mp
    rw [sq]
    exact hj.1.comp h

private theorem liftExact (q : Y →ₗ[R] Z)
    (ex : (q.baseChange A).ker ≤ (g.baseChange A).range) :
    ((q ∘ₗ ι1 g).baseChange A).ker ≤ ((dK g).baseChange A).range := by
  intro v hv
  rw [LinearMap.mem_ker, LinearMap.baseChange_comp, LinearMap.comp_apply] at hv
  rw [← Submodule.Quotient.mk_eq_zero]
  apply (bijective_cokerMapBaseChange g A).1
  rw [map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (ex (LinearMap.mem_ker.mpr hv))

private theorem presentPair {W : Type u} [AddCommGroup W] [Module R W]
    (f : X →ₗ[R] W) (q : Y →ₗ[R] Z)
    [Module.Flat R Y] (ker : g.ker = f.ker)
    (same : (g.baseChange A).ker = (f.baseChange A).ker) :
    ((q.baseChange A).ker ≤ (g.baseChange A).range →
      ((q ∘ₗ ι1 g).baseChange A).ker ≤ ((dK g).baseChange A).range) ∧
    (LinearMap.range ((dK g).ker.subtype.baseChange A) = LinearMap.ker ((dK g).baseChange A) →
      LinearMap.range (f.ker.subtype.baseChange A) = LinearMap.ker (f.baseChange A)) ∧
    (Function.Injective ((dK g).ker.subtype.baseChange A) →
      Function.Injective (f.ker.subtype.baseChange A)) := by
  have h := transfer g A
  rw [ker, same] at h
  exact ⟨liftExact g A q, h⟩

end Presentation

section DescentInduction

variable [IsNoetherianRing R]
  (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Flat R (C i)]
  (d : ∀ i, C i →ₗ[R] C (i + 1))

private theorem descend (square : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (finite : ∀ i, Module.Finite R ((d (i + 1)).ker ⧸ (d i).range.comap (d (i + 1)).ker.subtype))
    (n : ℕ) (last : Subsingleton (C (n + 1))) (i : ℕ) (bound : i ≤ n) :
    ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module R Y) (g : C i →ₗ[R] Y),
      Module.Flat R Y ∧ Module.Finite R (Y ⧸ g.range) ∧ g.ker = (d i).ker ∧
        ∀ (A : Type u) [CommRing A] [Algebra R A],
          (g.baseChange A).ker = ((d i).baseChange A).ker := by
  induction bound using Nat.decreasingInduction with
  | self =>
    exact ⟨C (n + 1), _, _, d n, inferInstance, Module.Finite.of_surjective (d n).range.mkQ
      (d n).range.mkQ_surjective, rfl, fun _ _ _ => rfl⟩
  | of_succ i _ ih =>
    obtain ⟨Y, grpY, modY, g, flat, fg, ker, _⟩ := ih
    have zero : g ∘ₗ d i = 0 := by
      rw [← LinearMap.range_le_ker_iff, ker]
      exact LinearMap.range_le_ker_iff.mpr (square i)
    have : Module.Finite R (g.ker ⧸ (d i).range.comap g.ker.subtype) := by
      rw [ker]
      exact finite i
    exact ⟨K0 g, _, _, boundary (d i) g zero, flat_K0 g, finiteCoker (d i) g zero,
      sameKernel (d i) g zero, fun A _ _ => (comparison (d i) g zero A).1⟩

end DescentInduction

end Module.FiniteReplacement

open Module.FiniteReplacement

private theorem finishTruncation
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Flat R (C i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1)) (hdd : d 1 ∘ₗ d 0 = 0)
    (hfin0 : Module.Finite R (d 0).ker)
    (hfin : Module.Finite R ((d 1).ker ⧸ (d 0).range.comap (d 1).ker.subtype))
    {Y : Type u} [AddCommGroup Y] [Module R Y] (g : C 1 →ₗ[R] Y)
    [Module.Flat R Y] [Module.Finite R (Y ⧸ g.range)] (cycles : g.ker = (d 1).ker)
    (fibres : ∀ (A : Type u) [CommRing A] [Algebra R A],
      (g.baseChange A).ker = ((d 1).baseChange A).ker) :
    ∃ (m₀ m₁ : ℕ) (P : Submodule R (C 0 × (Fin m₀ → R))) (ε : (Fin m₀ → R) →ₗ[R] (Fin m₁ → R)),
      Module.Finite R P ∧ Module.Flat R P ∧
      ε ∘ₗ (LinearMap.snd R (C 0) (Fin m₀ → R) ∘ₗ P.subtype) = 0 ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A],
        (LinearMap.ker ((d 1).baseChange A) ≤ LinearMap.range ((d 0).baseChange A) →
          LinearMap.ker (ε.baseChange A)
            ≤ LinearMap.range ((LinearMap.snd R (C 0) (Fin m₀ → R) ∘ₗ P.subtype).baseChange A)) ∧
        (LinearMap.range ((LinearMap.ker (LinearMap.snd R (C 0) (Fin m₀ → R) ∘ₗ
          P.subtype)).subtype.baseChange A)
            = LinearMap.ker ((LinearMap.snd R (C 0) (Fin m₀ → R) ∘ₗ P.subtype).baseChange A) →
          LinearMap.range ((LinearMap.ker (d 0)).subtype.baseChange A) = LinearMap.ker ((d
            0).baseChange A)) ∧
        (Function.Injective
            ((LinearMap.ker (LinearMap.snd R (C 0) (Fin m₀ → R) ∘ₗ P.subtype)).subtype.baseChange
              A) →
          Function.Injective ((LinearMap.ker (d 0)).subtype.baseChange A)) := by
  have zero : g ∘ₗ d 0 = 0 := by
    rw [← LinearMap.range_le_ker_iff, cycles]
    exact LinearMap.range_le_ker_iff.mpr hdd
  have : Module.Finite R (g.ker ⧸ (d 0).range.comap g.ker.subtype) := by
    rw [cycles]
    exact hfin
  let b := boundary (d 0) g zero
  have ker : b.ker = (d 0).ker := sameKernel (d 0) g zero
  have : Module.Finite R b.ker := by rw [ker]; exact hfin0
  have : Module.Finite R (K0 g ⧸ b.range) := finiteCoker (d 0) g zero
  have : Module.Flat R (K0 g) := flat_K0 g
  have base (A : Type u) [CommRing A] [Algebra R A] := comparison (d 0) g zero A
  let q := dK g ∘ₗ ι1 b
  refine ⟨rank b, rank g, K0 b, q, finite_K0 b, flat_K0 b, ?_, ?_⟩
  · change (dK g ∘ₗ ι1 b) ∘ₗ dK b = 0
    rw [LinearMap.comp_assoc, ← Mumford.comm, ← LinearMap.comp_assoc, show dK g ∘ₗ b = 0 from
      vanish (d 0) g zero, LinearMap.zero_comp]
  · intro A _ _
    have pair := presentPair b A (d 0) (dK g) ker (base A).1
    refine ⟨fun h => pair.1 ((base A).2 ?_), pair.2⟩
    rw [fibres]
    exact h

theorem Module.exists_mumfordTruncation_of_flat_complex
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Flat R (C i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1)) (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (n : ℕ) (hbdd : ∀ i, n < i → Subsingleton (C i))
    (hfin0 : Module.Finite R (LinearMap.ker (d 0)))
    (hfin : ∀ i, Module.Finite R
      (LinearMap.ker (d (i + 1)) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d (i +
        1))).subtype)) :
    ∃ (m₀ m₁ : ℕ) (P : Submodule R (C 0 × (Fin m₀ → R))) (ε : (Fin m₀ → R) →ₗ[R] (Fin m₁ → R)),
      Module.Finite R P ∧ Module.Flat R P ∧
      ε ∘ₗ (LinearMap.snd R (C 0) (Fin m₀ → R) ∘ₗ P.subtype) = 0 ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A],
        (LinearMap.ker ((d 1).baseChange A) ≤ LinearMap.range ((d 0).baseChange A) →
          LinearMap.ker (ε.baseChange A)
            ≤ LinearMap.range ((LinearMap.snd R (C 0) (Fin m₀ → R) ∘ₗ P.subtype).baseChange A)) ∧
        (LinearMap.range ((LinearMap.ker (LinearMap.snd R (C 0) (Fin m₀ → R) ∘ₗ
          P.subtype)).subtype.baseChange A)
            = LinearMap.ker ((LinearMap.snd R (C 0) (Fin m₀ → R) ∘ₗ P.subtype).baseChange A) →
          LinearMap.range ((LinearMap.ker (d 0)).subtype.baseChange A) = LinearMap.ker ((d
            0).baseChange A)) ∧
        (Function.Injective
            ((LinearMap.ker (LinearMap.snd R (C 0) (Fin m₀ → R) ∘ₗ P.subtype)).subtype.baseChange
              A) →
          Function.Injective ((LinearMap.ker (d 0)).subtype.baseChange A)) := by
  obtain ⟨Y, grpY, modY, g, flat, fg, cycles, fibres⟩ :=
    descend C d hdd hfin (n + 1) (hbdd _ (by omega)) 1 (by omega)
  exact finishTruncation R C d (hdd 0) hfin0 (hfin 0) g cycles fibres
