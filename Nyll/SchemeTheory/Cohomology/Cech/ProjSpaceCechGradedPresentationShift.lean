/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModule

/-!
# Shifting a fixed finite graded presentation

Shifting a graded module shifts the degrees of the generators in one
fixed presentation. The underlying linear map is unchanged, and the
kernel of the shifted presentation is the shift of the original kernel.
These concrete comparisons make it possible to choose a twist bound
uniformly while descending through a finite graded resolution.
-/

@[expose] public section

noncomputable section

namespace ProjSpaceCech.GradedModule

universe u

variable {R : Type u} [CommRing R] {n : ℕ} {D : GradedModule R n}

namespace Presentation

/-- The grading of the source depends on the sums of the new generator degrees
with the test degree. This works for either order of the two shifts. -/
theorem regrade (σ : Presentation D) (e : ℤ) (w : σ.J → ℤ)
    (hw : ∀ k, w k = e + σ.d₀ k) (a : ℤ) :
    (GradedModule.pi (fun k => FD R n (w k))).grade a = σ.F.grade (a + e) := by
  change Submodule.pi Set.univ (fun k => freeGrade R n (a + w k)) =
    Submodule.pi Set.univ (fun k => freeGrade R n ((a + e) + σ.d₀ k))
  simp only [hw, add_assoc]

/-- Transport a presentation along a change of generator weights. -/
def reweight (σ : Presentation D) (e : ℤ) (w : σ.J → ℤ)
    (hw : ∀ k, w k = e + σ.d₀ k) : Presentation (D.shift e) where
  J := σ.J
  fJ := σ.fJ
  d₀ := w
  hom := {
    toLinearMap := σ.hom.toLinearMap
    mem_grade := fun a m hm => σ.hom.mem_grade (a + e) m
      (show m ∈ σ.F.grade (a + e) from by rw [← σ.regrade e w hw]; exact hm)
    xMul_comm := σ.hom.xMul_comm
  }
  surj := by
    intro a m hm
    obtain ⟨x, hx, eq⟩ := σ.surj (a + e) m hm
    exact ⟨x, by rw [σ.regrade e w hw]; exact hx, eq⟩

/-- Shift a graded presentation by the given degree. -/
def shift (σ : Presentation D) (e : ℤ) : Presentation (D.shift e) :=
  σ.reweight e (fun k => e + σ.d₀ k) (fun _ => rfl)

theorem shift_ker (σ : Presentation D) (e : ℤ) :
    (σ.shift e).ker = σ.ker.shift e := by
  unfold Presentation.ker GradedModule.sub GradedModule.shift
  congr 1
  funext a
  exact congrArg (fun U : Submodule R σ.F.M => U ⊓ σ.K)
    (σ.regrade e (fun k => e + σ.d₀ k) (fun _ => rfl) a)

end Presentation

end ProjSpaceCech.GradedModule
