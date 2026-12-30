/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.Algebra.PointSpecializationNaturality

/-! # Comparison of residues of integral affine points -/

@[expose] public section

namespace SchemeTheory

universe u v w

variable {H R S T : Type u} {K : Type v} {L : Type w}
variable [CommRing H] [CommRing R] [IsIntegrallyClosed R] [CommRing S] [IsIntegrallyClosed S]
variable [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra S L]
variable [IsFractionRing S L]
variable [Algebra H R] [Algebra H S] [Algebra H K] [Algebra H L]
variable [IsScalarTower H R K] [IsScalarTower H S L]
variable [CommRing T] [Algebra H T] [Algebra.IsIntegral H T]

variable [IsLocalRing R] [IsLocalRing S]

/-- The reduction of a rational integral point of the target can be checked after
local scalar extension by comparing with a geometric point of the source. -/
theorem integralPointLift_residue_eq_of_comp
    {Q : Type u} [CommRing Q] [Algebra H Q] [Algebra.IsIntegral H Q]
    (j : R →ₐ[H] S) [IsLocalHom j.toRingHom] (k : K →ₐ[H] L)
    (hjk : ∀ r : R, algebraMap S L (j r) = k (algebraMap R K r))
    (q : Q →ₐ[H] T) (x : T →ₐ[H] L) (y : Q →ₐ[H] K)
    (hxy : k.comp y = x.comp q)
    (e : T →ₐ[H] R)
    (hx : ∀ a : T, IsLocalRing.residue S (integralPointLift H S L T x a) =
      IsLocalRing.residue S (j (e a))) (b : Q) :
    IsLocalRing.residue R (integralPointLift H R K Q y b) =
      IsLocalRing.residue R (e (q b)) := by
  have hlift : j.comp (integralPointLift H R K Q y) =
      (integralPointLift H S L T x).comp q := by
    rw [← integralPointLift_map H R S K L Q j k (fun r ↦ (hjk r).symm), hxy,
      integralPointLift_naturality]
  apply (IsLocalRing.ResidueField.map j.toRingHom).injective
  rw [IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue]
  change IsLocalRing.residue S ((j.comp (integralPointLift H R K Q y)) b) =
    IsLocalRing.residue S (j (e (q b)))
  rw [hlift, AlgHom.comp_apply]
  exact hx (q b)

end SchemeTheory
