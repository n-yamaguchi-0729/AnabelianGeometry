/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Complex points of an affine algebra

Algebra equations cut out a closed subspace of the product of copies
of the complex plane, without any choice of algebra generators.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

open Topology Set

/-- A complex point of a ground-field algebra with fixed map on constants. -/
@[ext]
structure Point (K B : Type*) [Field K] [CommRing B] [Algebra K ℂ] [Algebra K B] where
  /-- Evaluation of functions at the point. -/
  hom : B →ₐ[K] ℂ

namespace Point

variable {K B : Type*} [Field K] [CommRing B] [Algebra K ℂ] [Algebra K B]

/-- Realize a point in a product of copies of the complex plane. -/
def coordinates (x : Point K B) : B → ℂ := x.hom

noncomputable instance : TopologicalSpace (Point K B) :=
  TopologicalSpace.induced coordinates inferInstance

/-- Polynomial relations define a closed embedding in the product. -/
theorem isClosedEmbedding_coordinates :
    IsClosedEmbedding (coordinates : Point K B → B → ℂ) := by
  refine ⟨IsEmbedding.induced (fun x y h => Point.ext (AlgHom.ext (congrFun h))), ?_⟩
  have he : range (coordinates : Point K B → B → ℂ) =
      {f : B → ℂ | f 0 = 0 ∧ f 1 = 1 ∧
        (∀ a b, f (a + b) = f a + f b) ∧ (∀ a b, f (a * b) = f a * f b) ∧
        ∀ c, f (algebraMap K B c) = algebraMap K ℂ c} := by
    ext f
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨map_zero x.hom, map_one x.hom, map_add x.hom, map_mul x.hom, x.hom.commutes⟩
    rintro ⟨h₀, h₁, ha, hm, hc⟩
    let g : B →ₐ[K] ℂ :=
      { toFun := f, map_zero' := h₀, map_one' := h₁, map_add' := ha,
        map_mul' := hm, commutes' := hc }
    exact ⟨⟨g⟩, rfl⟩
  rw [he]
  simp only [ofPred_and, ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
  · exact isClosed_eq (continuous_apply 0) continuous_const
  · exact isClosed_eq (continuous_apply 1) continuous_const
  · refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
    exact isClosed_eq (continuous_apply (a + b)) ((continuous_apply a).add (continuous_apply b))
  · refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
    exact isClosed_eq (continuous_apply (a * b)) ((continuous_apply a).mul (continuous_apply b))
  · refine isClosed_iInter fun c => ?_
    exact isClosed_eq (continuous_apply (algebraMap K B c)) continuous_const

instance : T2Space (Point K B) :=
  isClosedEmbedding_coordinates.isEmbedding.t2Space

/-- Regular functions are continuous. -/
theorem continuous_eval (b : B) : Continuous (fun x : Point K B => x.hom b) :=
  (continuous_apply b).comp isClosedEmbedding_coordinates.continuous

end Point

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
