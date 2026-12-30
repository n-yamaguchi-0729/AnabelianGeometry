/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Topologies.ProfiniteContinuousAutomorphisms
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Centralizers and faithful outer actions

An inner action on a normal subgroup can be canceled by an element of
that subgroup. Conversely a centralizing element allows correction by a
single loop in any presentation of the kernel.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Belyi

open ProCGroups ProCGroups.ContinuousAut

variable {G H J : Type*} [Group G] [Group H] [Group J]

theorem mem_of_inner [TopologicalSpace G] [IsTopologicalGroup G]
    (D : Subgroup G) [D.Normal] (hD : Subgroup.centralizer (D : Set G) ≤ D)
    (g : G) (hg : normalConjugation D g ∈ innerSubgroup D) : g ∈ D := by
  obtain ⟨b, hb⟩ := hg
  have hc : (b : G)⁻¹ * g ∈ D := by
    apply hD
    refine Subgroup.mem_centralizer_iff.mpr ?_
    intro a ha
    have he : (b : G) * a * (b : G)⁻¹ = g * a * g⁻¹ :=
      congrArg Subtype.val (DFunLike.congr_fun hb (⟨a, ha⟩ : D))
    apply mul_left_cancel (a := (b : G))
    calc
      (b : G) * (a * ((b : G)⁻¹ * g)) = (b : G) * a * (b : G)⁻¹ * g := by
        rw [mul_assoc, mul_assoc]
      _ = (b : G) * ((b : G)⁻¹ * g * a) := by
        rw [he, inv_mul_cancel_right, ← mul_assoc, mul_inv_cancel_left]
  simpa only [mul_inv_cancel_left] using D.mul_mem b.property hc

theorem inner_of_centralizer (π : G →* H) (j : J →* G) (hj : π.ker = j.range)
    (c g : G) (hc : c ∈ Subgroup.centralizer (π.ker : Set G)) (he : π g = π c) :
    ∃ b : J, ∀ a : J, g⁻¹ * j a * g = j (b⁻¹ * a * b) := by
  have hm : c⁻¹ * g ∈ j.range := by
    rw [← hj, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  obtain ⟨b, hb⟩ := hm
  refine ⟨b, fun a => ?_⟩
  have ha : j a ∈ π.ker := by rw [hj]; exact ⟨a, rfl⟩
  have he' := Subgroup.mem_centralizer_iff.mp hc (j a) ha
  have hg : g = c * j b := by rw [hb, mul_inv_cancel_left]
  rw [hg, mul_inv_rev, map_mul, map_mul, map_inv, mul_assoc (j b)⁻¹,
    mul_assoc (j b)⁻¹, mul_assoc, ← mul_assoc (j a), he', mul_assoc c, inv_mul_cancel_left,
    mul_assoc]

theorem centralizer_transport (D : Subgroup G) (E : Subgroup H) (e : G ≃* H)
    (he : ∀ g, g ∈ D ↔ e g ∈ E) (h : Subgroup.centralizer (D : Set G) ≤ D) :
    Subgroup.centralizer (E : Set H) ≤ E := by
  intro b hb
  obtain ⟨g, rfl⟩ := e.surjective b
  apply (he g).mp
  apply h
  refine Subgroup.mem_centralizer_iff.mpr ?_
  intro a ha
  apply e.injective
  rw [map_mul, map_mul]
  exact Subgroup.mem_centralizer_iff.mp hb (e a) ((he a).mp ha)

end Nyll.ModuliOfCurves.Belyi
