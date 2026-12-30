/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Finiteness.Finsupp
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechTwist
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModule
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModuleHEquivFD
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModuleHEquivPi
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModulePresentationKerIsFG
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechTwistFiniteCohomology

public import Nyll.SchemeTheory.Cohomology.Cech.LinearConnectingMap
import StacksFrontier.RingTheory.Ext.DerivedHomFiniteness

/-! # Cohomology of a homogeneous presentation -/

@[expose] public noncomputable section

namespace ProjSpaceCech.GradedModule

universe u

section

variable {R : Type u} [CommRing R] {n : ℕ} {D : GradedModule R n}
  (σ : Presentation D) (I : Finset (Fin (n + 1)))

theorem lift_section : Function.Surjective (σ.hom.secMap I) := by
  rintro ⟨x⟩
  obtain ⟨m, hm, eq⟩ := σ.surj _ x.num x.hnum
  refine ⟨secMkAt σ.F I x.denExp x.hden ⟨m, hm⟩, ?_⟩
  have e : (⟨σ.hom.toLinearMap m, σ.hom.mem_grade _ m hm⟩ :
      D.grade (∑ j, (x.denExp j : ℤ))) = ⟨x.num, x.hnum⟩ := Subtype.ext eq
  exact congrArg (secMkAt D I x.denExp x.hden) e

private theorem zero_criterion (x : Frac D I) :
    sec.mk D I x = 0 ↔
      ∃ a : Fin (n + 1) → ℕ, (∀ j ∉ I, a j = 0) ∧ monMul D a x.num = 0 := by
  change sec.mk D I x = sec.mk D I ⟨0, fun _ _ => rfl, 0, Submodule.zero_mem _⟩ ↔ _
  simp only [sec_mk_eq, Frac.Rel, add_zero, map_zero, exists_prop]

theorem exact_section : Function.Exact (σ.kerIncl.secMap I) (σ.hom.secMap I) := by
  intro z
  constructor
  · obtain ⟨x⟩ := z
    intro h
    obtain ⟨a, ha, hz⟩ := (zero_criterion (D := D) I
      ⟨x.denExp, x.hden, σ.hom.toLinearMap x.num, σ.hom.mem_grade _ _ x.hnum⟩).mp h
    have hker : monMul σ.F a x.num ∈ σ.K :=
      LinearMap.mem_ker.mpr ((σ.hom.map_monMul a x.num).trans hz)
    have hgr : monMul σ.F a x.num ∈ σ.F.grade (∑ j, ((x.denExp + a) j : ℤ)) := by
      simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]
      exact monMul_mem_grade σ.F a _ x.num x.hnum
    refine ⟨secMkAt σ.ker I (x.denExp + a) (Frac.supp_add I x.hden ha)
      ⟨monMul σ.F a x.num, hgr, hker⟩, ?_⟩
    refine (sec_mk_eq σ.F I).mpr ⟨0, fun _ _ => rfl, ?_⟩
    change monMul σ.F (0 + x.denExp) (monMul σ.F a x.num) =
      monMul σ.F (0 + (x.denExp + a)) x.num
    rw [zero_add, zero_add, monMul_add_apply]
  · rintro ⟨⟨x⟩, rfl⟩
    have e : (⟨σ.hom.toLinearMap x.num, σ.hom.mem_grade _ _ x.hnum.1⟩ :
        D.grade (∑ j, (x.denExp j : ℤ))) = 0 := Subtype.ext (LinearMap.mem_ker.mp x.hnum.2)
    exact (congrArg (secMkAt D I x.denExp x.hden) e).trans (map_zero _)

/-- The short exact sequence of Čech complexes associated to a presentation. -/
def Presentation.sequence : LinearCech.Sequence (d σ.ker) (d σ.F) (d D) where
  inc := σ.kerIncl.cochainMap
  proj := σ.hom.cochainMap
  inc_comm i := (σ.kerIncl.cochainMap_comm i).symm
  proj_comm i := (σ.hom.cochainMap_comm i).symm
  injective i := Function.Injective.piMap
    (f := fun s : Idx n i => ⇑(σ.kerIncl.secMap (Idx.img n s)))
    (fun s => σ.kerIncl.secMap_injective (fun _ _ h => h) (Idx.img n s))
  surjective i := Function.Surjective.piMap
    (f := fun s : Idx n i => ⇑(σ.hom.secMap (Idx.img n s)))
    (fun s => lift_section σ (Idx.img n s))
  row i := Stacks.CechKunneth.exact_pi (fun s : Idx n i => σ.kerIncl.secMap (Idx.img n s))
    (fun s => σ.hom.secMap (Idx.img n s)) (fun s => exact_section σ (Idx.img n s))
  left_sq := d_sq σ.ker
  mid_sq := d_sq σ.F
  right_sq := d_sq D

/-- The connecting map from the presentation to the cohomology of its kernel. -/
def Presentation.connectingHom : (i : ℕ) → H D i →ₗ[R] H σ.ker (i + 1)
  | 0 => σ.sequence.deltaZ 0
  | q + 1 => σ.sequence.delta q

theorem Presentation.ker_connectingHom_le_range (i : ℕ) :
    LinearMap.ker (σ.connectingHom i) ≤ LinearMap.range (σ.hom.HMap i) := by
  cases i with
  | zero => exact (σ.sequence.before 0).linearMap_ker_eq.le
  | succ q => exact σ.sequence.before_delta q

end

namespace Presentation

/-- The two adjacent finite cohomology modules in a presentation give finiteness in the
middle of the cohomology sequence. -/
theorem finite_H_of_ses {R : Type u} [CommRing R] [IsNoetherianRing R] {n : ℕ}
    {D : GradedModule R n} (σ : Presentation D) (i : ℕ)
    (hF : Module.Finite R (H σ.F i)) (hK : Module.Finite R (H σ.ker (i + 1))) :
    Module.Finite R (H D i) := by
  have := hF
  have := hK
  exact StacksDraft.DerivedHomFiniteness.module_finite_of_exact (σ.hom.HMap i)
    (σ.connectingHom i) (fun _ hx => σ.ker_connectingHom_le_range i hx)

/-- If the adjacent cohomology modules of a presentation vanish, the presented
module has vanishing cohomology in that degree. -/
theorem subsingleton_H_of_ses {R : Type u}
  [CommRing R] {n : ℕ} {D : ProjSpaceCech.GradedModule R n}
    (σ : ProjSpaceCech.GradedModule.Presentation D) (i : ℕ)
    (hF : Subsingleton (ProjSpaceCech.GradedModule.H σ.F i)) (hK : Subsingleton
      (ProjSpaceCech.GradedModule.H σ.ker (i + 1))) :
    Subsingleton (ProjSpaceCech.GradedModule.H D i) := by
  have := hF
  apply Function.Surjective.subsingleton (f := σ.hom.HMap i)
  intro z
  exact σ.ker_connectingHom_le_range i (LinearMap.mem_ker.mpr (hK.elim _ _))

/-- If the adjacent presentation cohomology modules vanish, the presented module's
cohomology vanishes in that positive degree. -/
theorem subsingleton_H_succ_of_subsingleton
    {R : Type u} [CommRing R] {n : ℕ} {D : GradedModule R n} (σ : Presentation D) (i : ℕ)
    (hF : Subsingleton (H σ.F (i + 1))) (hK : Subsingleton (H σ.ker (i + 1 + 1))) :
    Subsingleton (H D (i + 1)) := by
  exact σ.subsingleton_H_of_ses (i + 1) hF hK

end Presentation

theorem finite_cohomology_FD (R : Type u) [CommRing R] (n : ℕ) (d₀ : ℤ) (i : ℕ) :
    Module.Finite R (H (FD R n d₀) i) := by
  have := Twist.finite_cohomology R n d₀ i
  exact Module.Finite.of_surjective (nonempty_HEquiv_FD R n d₀ i).some.toLinearMap
    (nonempty_HEquiv_FD R n d₀ i).some.surjective

theorem finite_cohomology_pi_FD (R : Type u) [CommRing R] (n : ℕ) {ι : Type} [Fintype ι]
    (d₀ : ι → ℤ) (i : ℕ) : Module.Finite R (H (pi (fun k => FD R n (d₀ k))) i) := by
  have : ∀ k, Module.Finite R (H (FD R n (d₀ k)) i) :=
    fun k => finite_cohomology_FD R n (d₀ k) i
  exact Module.Finite.equiv (HPiEquiv (fun k => FD R n (d₀ k)) i).symm

/-- Each kernel step raises the degree. After at most n+1 steps there are no
ordered intersections left. -/
theorem finite_cohomology_of_isFG {R : Type u} [CommRing R] [IsNoetherianRing R] {n : ℕ}
    (D : GradedModule R n) (hD : IsFG D) (i : ℕ) : Module.Finite R (H D i) := by
  suffices lift : ∀ t j : ℕ, n < j + t → ∀ E : GradedModule R n, IsFG E →
      Module.Finite R (H E j) from lift (n + 1) i (by omega) D hD
  intro t
  induction t with
  | zero =>
    intro j hj E _
    have := subsingleton_cohomology_of_lt E (show n < j from hj)
    infer_instance
  | succ t ih =>
    intro j hj E hE
    obtain ⟨σ⟩ := hE
    exact σ.finite_H_of_ses j (finite_cohomology_pi_FD R n σ.d₀ j)
      (ih (j + 1) (by omega) σ.ker σ.ker_isFG)

end ProjSpaceCech.GradedModule
