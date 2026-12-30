/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Topology.FiniteFieldAbelian
public import Mathlib.FieldTheory.Galois.Basic

/-! # Ring automorphisms centralize the Galois group over finite constants -/

public section

namespace GaloisCohomology

variable (k κ : Type*) [Field k] [Finite k] [Field κ] [Algebra k κ]

/-- An arbitrary ring automorphism of an algebraic closure of a finite
field commutes with every original base Galois automorphism. The proof
uses the common prime field; it does not assume that the ring automorphism
fixes the given finite base field pointwise. -/
theorem ringEquiv_commutes_galois_of_finite_base [IsAlgClosure k κ]
    (σ : κ ≃+* κ) (γ : Gal(κ/k)) (x : κ) : σ (γ x) = γ (σ x) := by
  let p := ringChar k
  let : Fact p.Prime := ⟨CharP.prime_ringChar k⟩
  let : Fintype k := Fintype.ofFinite k
  let : Algebra (ZMod p) k := ZMod.algebra k p
  let : Algebra (ZMod p) κ :=
    ((algebraMap k κ).comp (algebraMap (ZMod p) k)).toAlgebra
  have : IsScalarTower (ZMod p) k κ := IsScalarTower.of_algebraMap_eq' rfl
  have : IsAlgClosure (ZMod p) κ :=
    ⟨(inferInstance : IsAlgClosure k κ).isAlgClosed, Algebra.IsAlgebraic.trans (ZMod p) k κ⟩
  have : IsGalois (ZMod p) κ := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  let σp : κ ≃ₐ[ZMod p] κ :=
    AlgEquiv.ofCommutes σ fun z => RingHom.congr_fun
      (Subsingleton.elim (σ.toRingHom.comp (algebraMap (ZMod p) κ))
        (algebraMap (ZMod p) κ)) z
  exact congrArg (fun δ : Gal(κ/ZMod p) => δ x)
    (galois_mul_comm_of_finite_base (ZMod p) κ σp (γ.restrictScalars (ZMod p)))

end GaloisCohomology
