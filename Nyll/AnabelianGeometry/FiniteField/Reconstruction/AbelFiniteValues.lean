/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelScalarCoordinates

/-! # Finite-valued functions with constructible fibers -/

@[expose] public section

namespace AlgebraicCurve.Constructible

variable {K I A J B T U V : Type*} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] {x : I → A →ₐ[K] K} {y : J → B →ₐ[K] K}

/-- A finite partition of the parameter set by the values of a function. -/
structure FiniteValues (x : I → A →ₐ[K] K) (f : I → T) : Prop where
  /-- Only finitely many values occur. -/
  finite : (Set.range f).Finite
  /-- Each individual value is a constructible condition. -/
  fiber (t : T) : Family x (fun i => f i = t)

namespace FiniteValues

variable {f : I → T} {g : I → U}

theorem const (x : I → A →ₐ[K] K) (t : T) : FiniteValues x (fun _ => t) := by
  refine ⟨(Set.finite_singleton t).subset ?_, fun u => Family.const x (t = u)⟩
  rintro _ ⟨i, rfl⟩
  exact Set.mem_singleton _

theorem congr {u : I → T} (h : FiniteValues x f) (he : ∀ i, f i = u i) :
    FiniteValues x u :=
  funext he ▸ h

theorem subst (h : FiniteValues x f) {v : J → I} (hv : Coordinates y x v) :
    FiniteValues y (fun j => f (v j)) := by
  refine ⟨h.finite.subset ?_, fun t => (h.fiber t).subst hv⟩
  rintro _ ⟨j, rfl⟩
  exact ⟨v j, rfl⟩

theorem test (h : FiniteValues x f) (p : I → T → Prop)
    (hp : ∀ t, Family x (fun i => p i t)) : Family x (fun i => p i (f i)) := by
  classical
  refine (Family.some_finset h.finite.toFinset (fun t _ => (h.fiber t).inter (hp t))).congr ?_
  intro i
  constructor
  · rintro ⟨t, _, he, hi⟩
    exact he.symm ▸ hi
  · exact fun hi => ⟨f i, h.finite.mem_toFinset.mpr ⟨i, rfl⟩, rfl, hi⟩

theorem map (h : FiniteValues x f) (u : T → U) : FiniteValues x (fun i => u (f i)) := by
  refine ⟨(h.finite.image u).subset ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨f i, ⟨i, rfl⟩, rfl⟩
  · exact fun s => h.test (fun _ t => u t = s) (fun t => Family.const x (u t = s))

theorem combine (hf : FiniteValues x f) (hg : FiniteValues x g) (u : T → U → V) :
    FiniteValues x (fun i => u (f i) (g i)) := by
  refine ⟨((hf.finite.prod hg.finite).image (Function.uncurry u)).subset ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨(f i, g i), ⟨⟨i, rfl⟩, ⟨i, rfl⟩⟩, rfl⟩
  · intro s
    exact hf.test (fun i t => u t (g i) = s) fun t => (hg.map (u t)).fiber s

theorem rel (hf : FiniteValues x f) (hg : FiniteValues x g) (r : T → U → Prop) :
    Family x (fun i => r (f i) (g i)) :=
  hf.test (fun i t => r t (g i)) fun t =>
    hg.test (fun _ u => r t u) fun u => Family.const x (r t u)

theorem branch {p : I → Prop} {f' u : I → T} (hp : Family x p) (hf : FiniteValues x f)
    (hf' : FiniteValues x f') (h₁ : ∀ i, p i → u i = f i)
    (h₂ : ∀ i, ¬p i → u i = f' i) : FiniteValues x u := by
  refine ⟨(hf.finite.union hf'.finite).subset ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    by_cases hi : p i
    · exact Or.inl ⟨i, (h₁ i hi).symm⟩
    · exact Or.inr ⟨i, (h₂ i hi).symm⟩
  · intro t
    exact hp.branch (hf.fiber t) (hf'.fiber t)
      (fun i hi => by rw [h₁ i hi]) (fun i hi => by rw [h₂ i hi])

end FiniteValues

end AlgebraicCurve.Constructible
