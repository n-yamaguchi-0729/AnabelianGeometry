/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Detection.Class
public import Nyll.GaloisCohomology.Topology.TrivialDegreeTwoCocycles
public import Nyll.GaloisCohomology.Topology.ContinuousCrossedHom

/-! # Comparing constant two-cocycles with NYLL's continuous cohomology -/

@[expose] public section

open CategoryTheory TopRep ContinuousCohomology TopRep.TrivialDegreeTwoCocycles

namespace Nyll.NeukirchUchida.Detection

universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {p : ℕ} {R : Type} [Ring R] [TopologicalSpace R] {X : TopRep.{u} R G}
  {e : ZMod p ≃+ X} {c : G → G → ZMod p} {z : cocycles X 2}

/-- Agreement of a constant inhomogeneous cocycle with a homogeneous representative. -/
def Represents (e : ZMod p ≃+ X) (c : G → G → ZMod p) (z : cocycles X 2) : Prop :=
  ∀ x y w, cocycleValue X z x y w = e (c (x⁻¹ * y) (y⁻¹ * w))

theorem Represents.eval (h : Represents e c z) (g k : G) :
    cocycleValue X z 1 g (g * k) = e (c g k) := by
  rw [h, inv_one, one_mul, inv_mul_cancel_left]

private theorem exists_cycle [DiscreteTopology R] (a : (homogeneousCochains X).X 2)
    (ha : ((homogeneousCochains X).d 2 3).hom a = 0) :
    ∃ z : cocycles X 2, ((homogeneousCochains X).iCycles 2).hom z = a := by
  let C := homogeneousCochains X
  have hl := CrossedHom.scalarLine_comp_eq_zero a (C.d 2 3) ha
  refine ⟨C.liftCycles (CrossedHom.scalarLine a) 3 (CochainComplex.next ℕ 2) hl
    (ULift.up (1 : R)), ?_⟩
  change C.iCycles 2 _ = _
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.liftCycles_i]
  exact CrossedHom.scalarLine_one a

theorem Cocycle.exists_representative [DiscreteTopology R] (hc : Cocycle c) (e : ZMod p ≃+ X)
    (hX : ∀ g x, X.ρ g x = x) : ∃ z : cocycles X 2, Represents e c z := by
  let f : C((G × G) × G, X) := ⟨fun t ↦ e (c (t.1.1⁻¹ * t.1.2) (t.1.2⁻¹ * t.2)),
    (continuous_of_discreteTopology (f := e)).comp (hc.1.comp (show
      Continuous fun t : (G × G) × G ↦ (t.1.1⁻¹ * t.1.2, t.1.2⁻¹ * t.2) by fun_prop))⟩
  let a : (homogeneousCochains X).X 2 := ⟨f.curry.curry, by
    intro g
    refine ContinuousMap.ext fun x ↦ ContinuousMap.ext fun y ↦ ContinuousMap.ext fun w ↦ ?_
    change X.ρ g (e (c ((g⁻¹ * x)⁻¹ * (g⁻¹ * y)) ((g⁻¹ * y)⁻¹ * (g⁻¹ * w)))) =
      e (c (x⁻¹ * y) (y⁻¹ * w))
    rw [hX]
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]⟩
  have ha : ((homogeneousCochains X).d 2 3).hom a = 0 := by
    apply Subtype.ext
    ext x y w t
    rw [congrArg (fun τ ↦ τ x y w t) (TopRep.homogeneousCochains.d_apply X 2 a)]
    change e (c (y⁻¹ * w) (w⁻¹ * t)) - (e (c (x⁻¹ * w) (w⁻¹ * t)) -
      (e (c (x⁻¹ * y) (y⁻¹ * t)) - e (c (x⁻¹ * y) (y⁻¹ * w)))) = 0
    have h := congrArg e (hc.2 (x⁻¹ * y) (y⁻¹ * w) (w⁻¹ * t))
    simp only [mul_assoc, mul_inv_cancel_left, map_add] at h
    rw [sub_sub_eq_add_sub, ← add_sub_assoc, ← h, add_sub_cancel_left, sub_self]
  obtain ⟨z, hz⟩ := exists_cycle a ha
  refine ⟨z, fun x y w ↦ ?_⟩
  unfold cocycleValue
  rw [hz]
  rfl

theorem cocycle_of_cycle [LocallyCompactSpace G] [DiscreteTopology X] (e : ZMod p ≃+ X)
    (hX : ∀ g x, X.ρ g x = x) (z : cocycles X 2) :
    ∃ c : G → G → ZMod p, Cocycle c ∧ Represents e c z := by
  let c (g h : G) := e.symm (cocycleValue X z 1 g (g * h))
  have hr : Represents e c z := by
    intro x y w
    have h := degreeTwo_equivariant X z x⁻¹ x y w
    rw [hX, inv_mul_cancel] at h
    dsimp [c]
    rw [e.apply_symm_apply, mul_assoc, mul_inv_cancel_left]
    exact h
  refine ⟨c, ⟨?_, ?_⟩, hr⟩
  · let z₀ := ((homogeneousCochains X).iCycles 2).hom z
    change (TopRep.resolutionX X 3).ρ.invariants at z₀
    let f : C(G, C(G, C(G, X))) := z₀.val
    change Continuous fun x : G × G ↦ e.symm (f 1 x.1 (x.1 * x.2))
    exact continuous_of_discreteTopology.comp (by fun_prop)
  intro x y w
  apply e.injective
  have h := normalizedCocycle_cocycle X hX z x y w
  unfold normalizedCocycle at h
  simp only [hr.eval, sub_add_sub_comm] at h
  rw [map_add, map_add]
  exact sub_left_inj.mp h

theorem Represents.boundary_iff [LocallyCompactSpace G] [DiscreteTopology X]
    (hr : Represents e c z) (hX : ∀ g x, X.ρ g x = x) :
    Boundary c ↔ π X 2 z = 0 := by
  let C := homogeneousCochains X
  constructor
  · rintro ⟨b, hb, hc⟩
    let t : C(G, X) := ⟨fun g ↦ e (b 1 - b g),
      continuous_of_discreteTopology.comp (continuous_const.sub hb)⟩
    have ht (g k : G) : t (g * k) = t g + t k + normalizedCocycle X z g k := by
      have h := hr.eval 1 1
      rw [one_mul] at h
      unfold normalizedCocycle
      rw [hr.eval, h, hc, hc, one_mul]
      change e (b 1 - b (g * k)) = e (b 1 - b g) + e (b 1 - b k) + _
      simp only [map_add, map_sub]
      abel
    let q := homogeneousPrimitive X hX z t
    have hi : Function.Injective (C.iCycles 2) :=
      (ModuleCat.mono_iff_injective
        ((forget₂ (TopModuleCat R) (ModuleCat R)).map (C.iCycles 2))).mp inferInstance
    have he : (C.toCycles 1 2).hom q = z :=
      hi ((ConcreteCategory.congr_hom (C.toCycles_i 1 2) q).trans
        (homogeneousPrimitive_boundary X hX z t ht))
    rw [← he]
    exact ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ 1 2) q
  · intro hz
    obtain ⟨a, ha⟩ := exists_boundary_of_π_eq_zero X 1 z hz
    change (TopRep.resolutionX X 2).ρ.invariants at a
    let f : C(G, C(G, X)) := a.val
    refine ⟨fun g ↦ e.symm (f 1 g), continuous_of_discreteTopology.comp (f 1).continuous, ?_⟩
    intro g k
    have he := congrArg (fun τ ↦ τ g (g * k)) (a.property g)
    change X.ρ g (f (g⁻¹ * g) (g⁻¹ * (g * k))) = f g (g * k) at he
    rw [hX, inv_mul_cancel, inv_mul_cancel_left] at he
    have h := congrArg (fun τ : C.X 2 ↦ τ.val 1 g (g * k)) ha
    rw [congrArg (fun τ ↦ τ 1 g (g * k)) (TopRep.homogeneousCochains.d_apply X 1 a)] at h
    change f g (g * k) - (f 1 (g * k) - f 1 g) = cocycleValue X z 1 g (g * k) at h
    rw [← he, hr.eval, sub_sub_eq_add_sub, add_comm] at h
    apply e.injective
    rw [map_sub, map_add, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply, h]

end Nyll.NeukirchUchida.Detection
