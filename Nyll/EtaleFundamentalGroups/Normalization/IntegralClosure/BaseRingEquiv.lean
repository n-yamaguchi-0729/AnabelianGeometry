/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.RingHom.Etale
public import StacksFrontier.RingTheory.DiscreteValuationRing.EppUniverseDescent

/-!
# Transporting integral closure across an equivalent base ring

A commuting square of ring equivalences transports integral closures and
their etaleness. For a common ambient ring, the ambient equivalence is
the identity.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups

universe uR uS uA uB

section BaseAlgebra

variable {R : Type uR} {S : Type uS} {A : Type uA}
variable [CommRing R] [CommRing S] [CommRing A]
variable [Algebra S A]

/-- The `R`-algebra structure on the `S`-integral closure obtained by
restricting scalars along a base-ring equivalence. -/
@[reducible]
noncomputable def integralClosureBaseRingAlgebra (e : R ≃+* S) :
    Algebra R (integralClosure S A) :=
  ((algebraMap S (integralClosure S A)).comp e.toRingHom).toAlgebra

end BaseAlgebra

section VaryingAmbient

variable {R : Type uR} {S : Type uS}
variable {A : Type uA} {B : Type uB}
variable [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra S B]

/-- Simultaneously changing an equivalent base ring and an equivalent
ambient ring gives an equivalence of the corresponding normalizations.

Compatibility is required only for the two concrete structure maps.  The
intermediate `R`-algebra structures are constructed internally. -/
noncomputable def integralClosureAlgEquivOfBaseAndAmbientEquiv
    (eBase : R ≃+* S) (eAmbient : A ≃+* B)
    (h : eAmbient.toRingHom.comp (algebraMap R A) =
      (algebraMap S B).comp eBase.toRingHom) :
    let : Algebra R (integralClosure S B) :=
      integralClosureBaseRingAlgebra eBase
    integralClosure R A ≃ₐ[R] integralClosure S B := by
  intro baseAlgebra
  let e := Stacks.EppTheorem.integralClosureRingEquivOfSquare eBase eAmbient
    (fun r ↦ DFunLike.congr_fun h r)
  exact AlgEquiv.ofCommutes (e := e) fun r ↦
    Subtype.ext (DFunLike.congr_fun h r)

/-- Etaleness of a normalization is invariant under simultaneous compatible
equivalences of its base and ambient rings. -/
theorem integralClosure_etale_of_baseAndAmbientEquiv
    (eBase : R ≃+* S) (eAmbient : A ≃+* B)
    (h : eAmbient.toRingHom.comp (algebraMap R A) =
      (algebraMap S B).comp eBase.toRingHom)
    (hEtale : Algebra.Etale S (integralClosure S B)) :
    Algebra.Etale R (integralClosure R A) := by
  let : Algebra R (integralClosure S B) :=
    integralClosureBaseRingAlgebra eBase
  let : Algebra.Etale S (integralClosure S B) := hEtale
  let : Algebra R S := eBase.toRingHom.toAlgebra
  let eBaseAlg : R ≃ₐ[R] S :=
    AlgEquiv.ofCommutes (e := eBase) fun _ ↦ rfl
  let : Algebra.Etale R S := Algebra.Etale.of_equiv eBaseAlg
  let : IsScalarTower R S (integralClosure S B) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra.Etale R (integralClosure S B) :=
    Algebra.Etale.comp R S (integralClosure S B)
  exact Algebra.Etale.of_equiv
    (integralClosureAlgEquivOfBaseAndAmbientEquiv
      eBase eAmbient h).symm

end VaryingAmbient

end EtaleFundamentalGroups

end
