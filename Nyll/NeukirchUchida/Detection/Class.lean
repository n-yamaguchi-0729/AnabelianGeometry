/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.Basic

/-!
# Detecting local groups by restriction of degree-two classes

Use inhomogeneous cochains with constant coefficients. In this form one
can transport a class between groups in different universes and extend
it from a closed subgroup to an open neighbourhood.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Detection

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] {p : ℕ}

/-- A continuous inhomogeneous two-cocycle with trivial action. -/
def Cocycle (c : G → G → ZMod p) : Prop :=
  Continuous (Function.uncurry c) ∧
  ∀ x y z, c x y + c (x * y) z = c y z + c x (y * z)

/-- The cohomology class vanishes, witnessed by a continuous primitive. -/
def Boundary (c : G → G → ZMod p) : Prop :=
  ∃ b : G → ZMod p, Continuous b ∧ ∀ x y, c x y = b x + b y - b (x * y)

/-- A nonzero class killed on all open subgroups of index divisible by `p`. -/
def HasLocalClass (p : ℕ) (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ c : G → G → ZMod p, Cocycle c ∧ ¬ Boundary c ∧
    ∀ U : OpenSubgroup G, p ∣ U.toSubgroup.index → Boundary (fun x y : U ↦ c x y)

variable {c : G → G → ZMod p}

theorem Cocycle.pull (hc : Cocycle c) (f : H →* G) (hf : Continuous f) :
    Cocycle (fun x y ↦ c (f x) (f y)) :=
  ⟨hc.1.comp (hf.prodMap hf), fun x y z ↦ by
    simpa only [map_mul] using hc.2 (f x) (f y) (f z)⟩

theorem Boundary.pull (hc : Boundary c) (f : H →* G) (hf : Continuous f) :
    Boundary (fun x y ↦ c (f x) (f y)) := by
  obtain ⟨b, hb, he⟩ := hc
  exact ⟨b ∘ f, hb.comp hf, fun x y ↦ by simp only [he, Function.comp_apply, map_mul]⟩

theorem Boundary.restrict {U V : Subgroup G} (hc : Boundary (fun x y : U ↦ c x y))
    (h : V ≤ U) : Boundary (fun x y : V ↦ c x y) :=
  hc.pull (Subgroup.inclusion h) (continuous_subtypeVal.subtype_mk _)

theorem HasLocalClass.transfer (h : HasLocalClass p G) (e : H ≃ₜ* G) :
    HasLocalClass p H := by
  obtain ⟨c, hc, hn, hv⟩ := h
  refine ⟨_, hc.pull e.toMonoidHom e.continuous, ?_, fun U hU ↦ ?_⟩
  · intro hh
    apply hn
    have ht : Boundary (fun x y ↦ c (e (e.symm x)) (e (e.symm y))) :=
      hh.pull e.symm.toMonoidHom e.symm.continuous
    simpa only [e.apply_symm_apply] using ht
  · let V : OpenSubgroup G := ⟨U.toSubgroup.map e.toMonoidHom, e.isOpenMap _ U.isOpen⟩
    have hd : p ∣ V.toSubgroup.index := by
      rw [← U.toSubgroup.index_map_equiv e.toMulEquiv] at hU
      exact hU
    let f : U →* V := (e.toMonoidHom.comp U.toSubgroup.subtype).codRestrict
      V.toSubgroup fun x ↦ ⟨x, x.property, rfl⟩
    exact (hv V hd).pull f ((e.continuous.comp continuous_subtypeVal).subtype_mk _)

end Nyll.NeukirchUchida.Detection
