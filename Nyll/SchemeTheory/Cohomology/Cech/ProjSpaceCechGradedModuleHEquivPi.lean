/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Quotient.Pi
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModule
import Mathlib.Tactic.Choose

/-!
# Finite graded products and Čech cohomology

The product decomposition persists on every chart. To reconstruct a tuple of
sections, extend each section by zero and add. Only one denominator is needed
to check the opposite composite, namely that of the input section.
-/

@[expose] public noncomputable section

namespace ProjSpaceCech.GradedModule

universe u

variable {R : Type u} [CommRing R] {n : ℕ} {ι : Type} [Fintype ι] (D : ι → GradedModule R n)

/-- Project a graded product onto one component. -/
def projectSummand (k : ι) : Hom (pi D) (D k) where
  toLinearMap := LinearMap.proj k
  mem_grade _ _ hm := hm k (Set.mem_univ k)
  xMul_comm _ := rfl

/-- The induced projection on localized sections. -/
def secPiProj (I : Finset (Fin (n + 1))) (k : ι) :
    sec (pi D) I →ₗ[R] sec (D k) I :=
  (projectSummand D k).secMap I

/-- Collect the localized section of each component. -/
def secPiFwd (I : Finset (Fin (n + 1))) :
    sec (pi D) I →ₗ[R] ∀ k, sec (D k) I :=
  LinearMap.pi (secPiProj D I)

section

variable [DecidableEq ι] (I : Finset (Fin (n + 1)))

/-- Assemble the component sections by summing the inclusions. -/
def assemble (z : ∀ k, sec (D k) I) : sec (pi D) I :=
  ∑ k, (summandInclusion D k).secMap I (z k)

theorem assemble_project : Function.LeftInverse (assemble D I) (secPiFwd D I) := by
  rintro ⟨x⟩
  let y (k : ι) : (pi D).grade (∑ j, (x.denExp j : ℤ)) :=
    ⟨(summandInclusion D k).toLinearMap (x.num k),
      (summandInclusion D k).mem_grade _ _ (x.hnum k (Set.mem_univ k))⟩
  have total : ∑ k, y k = ⟨x.num, x.hnum⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    funext j
    change (∑ k, (Pi.single k (x.num k) : ∀ k, (D k).M)) j = x.num j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · exact Pi.single_eq_same _ _
    · exact fun k _ h => Pi.single_eq_of_ne h.symm _
    · exact fun h => (h (Finset.mem_univ j)).elim
  have eq := congrArg (secMkAt (pi D) I x.denExp x.hden) total
  rw [map_sum] at eq
  exact eq

theorem project_assemble : Function.RightInverse (assemble D I) (secPiFwd D I) := by
  intro z
  funext j
  change secPiProj D I j (∑ k, (summandInclusion D k).secMap I (z k)) = z j
  rw [map_sum, Finset.sum_eq_single j]
  · generalize z j = a
    obtain ⟨x⟩ := a
    refine (sec_mk_eq (D j) I).mpr ⟨0, fun _ _ => rfl, ?_⟩
    change monMul (D j) (0 + x.denExp)
      ((Pi.single j x.num : ∀ k, (D k).M) j) = monMul (D j) (0 + x.denExp) x.num
    rw [Pi.single_eq_same]
  · intro k _ h
    generalize z k = a
    obtain ⟨x⟩ := a
    refine (sec_mk_eq (D j) I).mpr ⟨0, fun _ _ => rfl, ?_⟩
    change monMul (D j) (0 + 0) ((Pi.single k x.num : ∀ k, (D k).M) j) =
      monMul (D j) (0 + x.denExp) 0
    rw [Pi.single_eq_of_ne h.symm, map_zero, map_zero]
  · exact fun h => (h (Finset.mem_univ j)).elim

end

/-- Localization commutes with finite products. -/
def secPiEquiv (I : Finset (Fin (n + 1))) : sec (pi D) I ≃ₗ[R] ∀ k, sec (D k) I := by
  classical
  exact LinearEquiv.ofBijective (secPiFwd D I)
    ⟨(assemble_project D I).injective, (project_assemble D I).surjective⟩

/-- Componentwise decomposition of ordered cochains. -/
def cochainPiEquiv (i : ℕ) : cochain (pi D) i ≃ₗ[R] ∀ k, cochain (D k) i where
  toFun x k := (projectSummand D k).cochainMap i x
  invFun z s := (secPiEquiv D (Idx.img n s)).symm (fun k => z k s)
  left_inv x := funext fun s => (secPiEquiv D (Idx.img n s)).symm_apply_apply (x s)
  right_inv z := funext fun k => funext fun s =>
    congrFun ((secPiEquiv D (Idx.img n s)).apply_symm_apply (fun j => z j s)) k
  map_add' x y := funext fun k => map_add ((projectSummand D k).cochainMap i) x y
  map_smul' r x := funext fun k => map_smul ((projectSummand D k).cochainMap i) r x

theorem component_diff (i : ℕ) (x : cochain (pi D) i) (k : ι) :
    cochainPiEquiv D (i + 1) (d (pi D) i x) k = d (D k) i (cochainPiEquiv D i x k) :=
  (LinearMap.congr_fun ((projectSummand D k).cochainMap_comm i) x).symm

/-- Componentwise decomposition of cocycles. -/
def kerPiEquiv (i : ℕ) :
    LinearMap.ker (d (pi D) i) ≃ₗ[R] ∀ k, ↥(LinearMap.ker (d (D k) i)) := by
  refine LinearEquiv.ofBijective
    (LinearMap.pi fun k => (projectSummand D k).cochainMapKer i) ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext ((cochainPiEquiv D i).injective
      (funext fun k => congrArg Subtype.val (congrFun h k)))
  · intro z
    obtain ⟨x, hx⟩ := (cochainPiEquiv D i).surjective (fun k => (z k).val)
    refine ⟨⟨x, LinearMap.mem_ker.mpr ?_⟩, funext fun k => Subtype.ext (congrFun hx k)⟩
    apply (cochainPiEquiv D (i + 1)).injective
    rw [map_zero]
    funext k
    rw [component_diff, hx]
    exact LinearMap.mem_ker.mp (z k).property

theorem kerPiEquiv_apply_coe (i : ℕ) (x : LinearMap.ker (d (pi D) i)) (k : ι) :
    (kerPiEquiv D i x k).val = cochainPiEquiv D i x.val k := rfl

theorem kerPiEquiv_comap_range (j : ℕ) :
    ((LinearMap.range (d (pi D) j)).comap (LinearMap.ker (d (pi D) (j + 1))).subtype).map
        (kerPiEquiv D (j + 1)).toLinearMap =
      Submodule.pi Set.univ (fun k =>
        (LinearMap.range (d (D k) j)).comap (LinearMap.ker (d (D k) (j + 1))).subtype) := by
  ext z
  obtain ⟨x, rfl⟩ := (kerPiEquiv D (j + 1)).surjective z
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  constructor
  · rintro ⟨b, hb⟩ k _
    refine ⟨cochainPiEquiv D j b k, ?_⟩
    change d (D k) j (cochainPiEquiv D j b k) = cochainPiEquiv D (j + 1) x.val k
    change d (pi D) j b = x.val at hb
    rw [← component_diff, hb]
  · intro hz
    have lifts (k : ι) : ∃ b, d (D k) j b = cochainPiEquiv D (j + 1) x.val k :=
      hz k (Set.mem_univ k)
    choose b hb using lifts
    obtain ⟨a, ha⟩ := (cochainPiEquiv D j).surjective b
    refine ⟨a, (cochainPiEquiv D (j + 1)).injective ?_⟩
    funext k
    rw [component_diff, ha]
    exact hb k

/-- Cohomology of a finite product is the product of its cohomologies. -/
def HPiEquiv (i : ℕ) : H (pi D) i ≃ₗ[R] ∀ k, H (D k) i := by
  classical
  cases i with
  | zero => exact kerPiEquiv D 0
  | succ j =>
    exact (Submodule.Quotient.equiv _ _ (kerPiEquiv D (j + 1)) (kerPiEquiv_comap_range D j)).trans
      (Submodule.quotientPi (R := R) (fun k =>
        (LinearMap.range (d (D k) j)).comap (LinearMap.ker (d (D k) (j + 1))).subtype))

theorem nonempty_HEquiv_pi (i : ℕ) : Nonempty (H (pi D) i ≃ₗ[R] ∀ k, H (D k) i) :=
  ⟨HPiEquiv D i⟩

end ProjSpaceCech.GradedModule
