/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FirstQuotientGeometricKernel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricAbelianGaloisAction
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# The original geometric curve in its first arithmetic quotient

The native geometric exact sequence and the first-quotient kernel
equivalence give one canonical comparison. Its action formula retains
the original arithmetic lift, so fixed-vanishing results on the actual
geometric curve apply to the same first-quotient conjugation.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open ProCGroups.Abelian

namespace AlgebraicGeometry.FiniteEtale

universe u

variable (k K : Type u) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
  (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
  (f : X ⟶ Spec (.of k))
  [ConnectedSpace (Limits.pullback (Spec.algebraMap k K) f : Scheme)]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (xi : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k K) f)

local notation "ar" => Limits.pullback.snd (Spec.algebraMap k K) f
local notation "π" => arithmeticFundamentalGroupHom k K f (xi ≫ ar)

/-- The full abelian group of the literal geometric base change is the
geometric kernel of the original first arithmetic quotient. -/
def geometricFirstKernelEquiv :
    TopologicalAbelianization (Aut (fiber xi)) ≃ₜ*
      (arithmeticFirstProjection π).toMonoidHom.ker :=
  (TopologicalAbelianization.congr (geometricFundamentalGroupKernelEquiv k K X f xi)).trans
    (arithmeticFirstGeometricEquiv π)

/-- The canonical comparison keeps the original geometric monodromy map. -/
theorem geometricFirstKernelEquiv_apply_mk (a : Aut (fiber xi)) :
    (geometricFirstKernelEquiv k K X f xi (TopologicalAbelianization.mk _ a) :
      ArithmeticFirstQuotient (π).toMonoidHom.ker) =
        arithmeticFirstMk (π).toMonoidHom.ker (fundamentalGroupHom ar xi a) := rfl

/-- The original Galois action corresponds to conjugation by the same
original arithmetic element in the first quotient. -/
theorem geometricFirstKernelEquiv_galoisAction
    (g : Aut (fiber (xi ≫ ar))) (a : TopologicalAbelianization (Aut (fiber xi))) :
    geometricFirstKernelEquiv k K X f xi
        (geometricAbelianGaloisAction k K X f xi (π g) a) =
      MulAut.conjNormal (arithmeticFirstMk (π).toMonoidHom.ker g)
        (geometricFirstKernelEquiv k K X f xi a) := by
  let E := TopologicalAbelianization.congr (geometricFundamentalGroupKernelEquiv k K X f xi)
  have h := geometricAbelianGaloisAction_lift_apply k K X f xi g a
  have hE : E (geometricAbelianGaloisAction k K X f xi (π g) a) =
      conjugationTopologicalAbelianizationContinuousAut (π).toMonoidHom.ker g (E a) :=
    (congrArg E h).trans (E.apply_symm_apply _)
  exact (congrArg (arithmeticFirstGeometricEquiv π) hE).trans
    (arithmeticFirstGeometricEquiv_conjugation π g (E a))

end AlgebraicGeometry.FiniteEtale
