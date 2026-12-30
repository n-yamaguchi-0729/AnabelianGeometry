/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperComponents
public import Nyll.AlgebraicCurves.Models.Divisors.FrobeniusFixedCartierDegree
public import Nyll.EtaleCohomology.Classical.AdicPullback
public import Nyll.EtaleCohomology.Classical.RationalAdic
public import Nyll.EtaleCohomology.Frobenius.ComponentTrace
public import Nyll.EtaleCohomology.Frobenius.RationalAdic
public import Nyll.EtaleCohomology.Frobenius.RationalAdicH0Trace
public import Nyll.JacobianVarieties.Kummer.FrobeniusComponentTraceSum
public import Nyll.JacobianVarieties.Kummer.SmoothProperCurveH2Frobenius
public import Nyll.JacobianVarieties.Kummer.SmoothProperGeometricComponentTrace
public import Nyll.SchemeTheory.Divisors.IrreducibleComponentIsomorphism
public import Nyll.SchemeTheory.Morphisms.FrobeniusBaseChange
public import Nyll.SchemeTheory.Morphisms.FrobeniusBaseChangePoints
public import Nyll.SchemeTheory.Morphisms.FrobeniusComponentPointCount
public import Nyll.SchemeTheory.Morphisms.FrobeniusComponents
public import Nyll.SchemeTheory.RingTheory.FieldExtensions.FiniteIntermediateFieldDegree
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ConstantSheafCurveCohomological
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.LinearAlgebra.Trace

/-!
# The Qℓ Lefschetz trace formula for smooth proper curves

Let `X` be a smooth proper curve over a finite field `k`, let `K` be an
algebraic closure, and let `ℓ` be invertible in `K`. Write `X_K = X ×_k K`
and let `E` be any finite extension of `k` of degree `m`. Stacks computes
the number of points from this degree, independently of the embedding, and
`lefschetz_trace_formula_curve` proves

`#X(E) = Tr(Frob^m | H⁰) - Tr(Frob^m | H¹) + Tr(Frob^m | H²)`,

where `Hⁱ = Hⁱ(X_K, ℚℓ)`. The operator
`finiteFieldFrobeniusRationalEllAdicCohomology` is induced by the base
change of the `#k`-power scheme Frobenius. Its equality with inverse
arithmetic Frobenius is proved in `Frobenius.RationalAdic`.

No geometric connectedness or nonemptiness assumption is needed. The
proof sums the graph--diagonal intersection formula over the geometric
components fixed by Frobenius. The geometrically connected formula is a
corollary: the outer traces are `1` and `(#k)^m`.

See [Milne, *Lectures on Étale Cohomology*, §25](https://www.jmilne.org/math/CourseNotes/LEC.pdf)
and the
[Stacks Project, The Trace Formula](https://stacks.math.columbia.edu/tag/03TW).
-/

@[expose] public section

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace NeronModelInfra
open EtaleCohomology.Classical

namespace EtaleCohomology

variable (k K : Type u) [Field k] [Fintype k] [Field K] [IsAlgClosed K]
  [Algebra k K] [Algebra.IsAlgebraic k K]
  (X : Scheme.{u}) [X.Over (Spec (CommRingCat.of k))]
  [IsProper (X ↘ Spec (CommRingCat.of k))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (CommRingCat.of k))]
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))
  (E : Type u) [Field E] [Algebra k E] [FiniteDimensional k E]

local notation "m" => Module.finrank k E

local notation "Y" => pullback (C := Scheme)
  (X ↘ Spec (CommRingCat.of k)) (Spec.algebraMap k K)

include hℓ in
/-- For a smooth proper curve over a finite field, the number of points
over the degree-`m` extension is the alternating trace of `Frob^m` on its
geometric rational étale cohomology. Disconnected and empty curves are included. -/
theorem lefschetz_trace_formula_curve :
    (Nat.card (Stacks.EtaleCohomology.fieldValuedPoints (X ↘ Spec (.of k)) E) : ℚ_[ℓ]) =
      LinearMap.trace ℚ_[ℓ] _
          ((finiteFieldFrobeniusRationalEllAdicCohomology k K X ℓ 0) ^ m) -
        LinearMap.trace ℚ_[ℓ] _
          ((finiteFieldFrobeniusRationalEllAdicCohomology k K X ℓ 1) ^ m) +
        LinearMap.trace ℚ_[ℓ] _
          ((finiteFieldFrobeniusRationalEllAdicCohomology k K X ℓ 2) ^ m) := by
  have : NeZero m := ⟨Module.finrank_pos.ne'⟩
  let L := LocalClassFieldTheory.finiteResidueGaloisIntermediateFieldIn k K m
  have : Finite E := Module.finite_of_finite k
  have : Finite L := Module.finite_of_finite k
  have hL : Module.finrank k L = m :=
    LocalClassFieldTheory.finrank_finiteResidueGaloisIntermediateFieldIn k K m
  have hcount : Nat.card (Stacks.EtaleCohomology.fieldValuedPoints (X ↘ Spec (.of k)) E) =
      Nat.card (Stacks.EtaleCohomology.fieldValuedPoints (X ↘ Spec (.of k)) L) := by
    rw [Stacks.EtaleCohomology.natCard_fieldValuedPoints,
      Stacks.EtaleCohomology.natCard_fieldValuedPoints, hL]
  refine (congrArg (Nat.cast : ℕ → ℚ_[ℓ]) hcount).trans ?_
  exact (finiteFieldPointCount_eq_fixedComponentAlternatingTraceSum k K X ℓ hℓ m).trans
    (SmoothProperCurve.nativeFrobeniusRationalCohomology_alternatingTrace_geometricComponents
      k K X ℓ hℓ m).symm

include hℓ in
/-- For a geometrically connected curve, the outer traces in the
Lefschetz formula are `1` and `(#k)^m`. -/
theorem lefschetz_trace_formula_geometricallyConnected_curve
    [GeometricallyConnected (X ↘ Spec (CommRingCat.of k))] :
    (Nat.card (Stacks.EtaleCohomology.fieldValuedPoints (X ↘ Spec (.of k)) E) : ℚ_[ℓ]) =
      1 - LinearMap.trace ℚ_[ℓ] _
          ((finiteFieldFrobeniusRationalEllAdicCohomology k K X ℓ 1) ^ m) +
        (Fintype.card k : ℚ_[ℓ]) ^ m := by
  have : IsIntegral (Y) := Scheme.constantBaseChange_smoothProperCurve_isIntegral k K X
  exact (lefschetz_trace_formula_curve k K X ℓ hℓ E).trans
    (congrArg₂ (· + ·) (congrArg (· - _) (trace_rationalEllAdicH0_frobenius_pow k K X ℓ m))
      (trace_rationalEllAdicH2_frobenius_pow k K X ℓ hℓ m))

end EtaleCohomology

namespace EtaleCohomology

open CategoryTheory.Abelian Opposite AlgebraicGeometry.Scheme Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard ModuleCat.hasLimitsOfSize

/-- For every positive power of geometric Frobenius the classical inverse limit
and the Stacks constant ℓ-adic system give the same H¹ trace. Both compute it
from the point count over the same finite extension (Stacks Project, Tag 03V8).
This comparison does not choose an identification of the two vector spaces. -/
theorem trace_classicalH1_eq_stacks
    (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ)
    [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
      ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
        (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
        (SmallEtale.topology B S.obj S.property)
        (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
    [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
      HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
        (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
    [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.obj X.property)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
    [IsNoetherian X.obj] [Fact ℓ.Prime]
    {k : Type u} [Field k] [Fintype k] (f : X.obj ⟶ Spec (.of k))
    [IsCurve k f] [Smooth f] [IsProjectiveVariety k f] [GeometricallyIrreducible f]
    (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K] [Algebra.IsAlgebraic k K]
    (p r : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ r)
    (hℓp : ℓ ≠ p) (m : ℕ) (hm : m ≠ 0) :
    let _ : QuasiSeparatedSpace X.obj :=
      @AlgebraicGeometry.IsLocallyNoetherian.quasiSeparatedSpace X.obj
        (inferInstance : AlgebraicGeometry.IsNoetherian X.obj).toIsLocallyNoetherian
    let _ : X.obj.Over (Spec (.of k)) := ⟨f⟩
    LinearMap.trace ℚ_[ℓ] _
        ((finiteFieldFrobeniusRationalEllAdicCohomology k K X.obj ℓ 1) ^ m) =
      LinearMap.trace ℚ_[ℓ] _
        ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f
          (CompactificationOf.ofProper f) K p r hcard (LAdicSheaf.constantSystem B X ℓ)
          ((1 : ℕ) : ℤ)).hom ^ m) := by
  intro hqs overX
  have : NeZero m := ⟨hm⟩
  obtain ⟨E, hfin, hd⟩ := exists_intermediateField_finrank_eq k K p m
  have : Finite E := Module.finite_of_finite k
  have : SmoothOfRelativeDimension 1 f := smoothOfRelativeDimension_one_of_isCurve k f
  have : GeometricallyConnected f :=
    AlgebraicGeometry.geometricallyConnected_of_geometricallyIrreducible f
  have hunit : IsUnit (ℓ : K) := by
    have hk : IsUnit (ℓ : k) := isUnit_iff_ne_zero.mpr
      (CharP.cast_ne_zero_of_ne_of_prime k (Fact.out : ℓ.Prime) hℓp.symm)
    simpa only [map_natCast] using hk.map (algebraMap k K)
  have : IsProper (X.obj ↘ Spec (.of k)) := inferInstanceAs (IsProper f)
  have : SmoothOfRelativeDimension 1 (X.obj ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 f)
  have : GeometricallyConnected (X.obj ↘ Spec (.of k)) :=
    inferInstanceAs (GeometricallyConnected f)
  have h := lefschetz_trace_formula_geometricallyConnected_curve k K X.obj ℓ hunit E
  rw [hd] at h
  have hs := LAdicSheaf.natCast_natCard_fieldValuedPoints_eq_one_sub_trace_add
    B X ℓ f K p r hcard hℓp hm E hd
  exact sub_right_injective (add_right_cancel (h.symm.trans hs))

end EtaleCohomology
