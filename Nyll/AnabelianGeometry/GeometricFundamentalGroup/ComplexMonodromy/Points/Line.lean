/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Points.Topology
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Points.Lifting

/-!
# Parameters and fibers over the complex affine line

Restriction of a complex point to the polynomial ring is evaluation at
its parameter. Integral extensions give surjections on complex points.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Point

open Polynomial

variable {K B : Type*} [Field K] [CommRing B] [Algebra K ℂ] [Algebra K B] [Algebra K[X] B]

/-- The affine-line parameter at a point. -/
noncomputable def parameter (x : Point K B) : ℂ := x.hom (algebraMap K[X] B X)

/-- Restriction to the affine line is continuous. -/
theorem continuous_parameter : Continuous (parameter : Point K B → ℂ) :=
  continuous_eval _

variable [IsScalarTower K K[X] B]

/-- Restriction to the coefficient ring is polynomial evaluation. -/
theorem comp_algebraMap (x : Point K B) :
    x.hom.toRingHom.comp (algebraMap K[X] B) = (aeval x.parameter : K[X] →ₐ[K] ℂ).toRingHom := by
  have he : x.hom.comp (IsScalarTower.toAlgHom K K[X] B) = aeval x.parameter := by
    ext
    exact (aeval_X x.parameter).symm
  exact congrArg AlgHom.toRingHom he

/-- Applying the point to an integral equation gives a root in the
corresponding specialized fiber. -/
theorem eval₂_eq_zero (x : Point K B) {b : B} {P : K[X][X]} (h : aeval b P = 0) :
    P.eval₂ (aeval x.parameter : K[X] →ₐ[K] ℂ).toRingHom (x.hom b) = 0 := by
  rw [← comp_algebraMap]
  change P.eval₂ _ (x.hom.toRingHom b) = 0
  rw [← hom_eval₂, ← aeval_def, h, map_zero]

/-- All complex parameters lift to points of an integral extension. -/
theorem parameter_surjective [IsDomain B] [Algebra.IsIntegral K[X] B]
    (hi : Function.Injective (algebraMap K[X] B)) :
    Function.Surjective (parameter : Point K B → ℂ) := by
  intro z
  obtain ⟨p, hp⟩ := exists_ringHom_extension (aeval z : K[X] →ₐ[K] ℂ).toRingHom
    (B := B) ((RingHom.injective_iff_ker_eq_bot _ |>.mp hi).le.trans bot_le)
  let g : B →ₐ[K] ℂ :=
    { p with
      commutes' := fun c => by
        rw [IsScalarTower.algebraMap_apply K K[X] B]
        exact (DFunLike.congr_fun hp (algebraMap K K[X] c)).trans ((aeval z).commutes c) }
  exact ⟨⟨g⟩, (DFunLike.congr_fun hp X).trans (aeval_X z)⟩

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Point
