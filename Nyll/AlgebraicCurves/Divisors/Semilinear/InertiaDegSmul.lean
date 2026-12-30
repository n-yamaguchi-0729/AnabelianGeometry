/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Divisors.Semilinear.RestrictSmul

/-! # Invariance of the inertia degree under semilinear transport -/

@[expose] public section

namespace AlgebraicCurve.SemilinearAut

theorem restriction_square {K F L : Type*} [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] {g : SemilinearAut K F} {h : SemilinearAut K L}
    {i j : F →ₐ[K] L} (hi : i.toRingHom.IsIntegral) (hj : j.toRingHom.IsIntegral)
    (square : ∀ x, h • i x = j (g • x)) (w : Place K L) :
    (h • w).restrictAlong j hj = g • w.restrictAlong i hi := by
  apply Place.toValuationSubring_injective
  rw [smul_toValuationSubring]
  exact comap_square (i := i.toRingHom) (j := j.toRingHom) (g := g) (h := h) square w

/-- Compare residue extensions on representatives of the restricted valuation ring. -/
theorem inertia_square {K F L : Type*} [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] {g : SemilinearAut K F} {h : SemilinearAut K L}
    {i j : F →ₐ[K] L} (hi : i.toRingHom.IsIntegral) (hj : j.toRingHom.IsIntegral)
    (square : ∀ x, h • i x = j (g • x)) (w : Place K L) :
    (h • w).inertiaDegAlong j hj = w.inertiaDegAlong i hi := by
  let A := w.toValuationSubring
  let B := (h • w).toValuationSubring
  let a := A.comapHom i.toRingHom
  let b := B.comapHom j.toRingHom
  have : IsLocalHom a := A.isLocalHom_comapHom i.toRingHom
  have : IsLocalHom b := B.isLocalHom_comapHom j.toRingHom
  let e := Place.restrictRingIso (toRingAut g) (A.comap i.toRingHom)
    (B.comap j.toRingHom) (fun x => by
      change j (g • x) ∈ (h • w).toValuationSubring ↔ i x ∈ w.toValuationSubring
      rw [← square, smul_toValuationSubring]
      exact mem_translated_ring h _ _)
  let t : A ≃+* B := smulValuationSubringEquiv h A
  let : Algebra (IsLocalRing.ResidueField (A.comap i.toRingHom)) (IsLocalRing.ResidueField A) :=
    (IsLocalRing.ResidueField.map a).toAlgebra
  let : Algebra (IsLocalRing.ResidueField (B.comap j.toRingHom)) (IsLocalRing.ResidueField B) :=
    (IsLocalRing.ResidueField.map b).toAlgebra
  refine (Algebra.finrank_eq_of_equiv_equiv (IsLocalRing.ResidueField.mapEquiv e)
    (IsLocalRing.ResidueField.mapEquiv t) ?_).symm
  apply RingHom.ext
  intro c
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
  change IsLocalRing.ResidueField.map b (IsLocalRing.ResidueField.mapEquiv e
    (IsLocalRing.residue _ r)) = IsLocalRing.ResidueField.mapEquiv t
      (IsLocalRing.ResidueField.map a (IsLocalRing.residue _ r))
  have commute : b (e r) = t (a r) := Subtype.ext (square (r : F)).symm
  simp only [IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue]
  exact congrArg (IsLocalRing.residue B) commute

theorem inertiaDeg_smul {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F']
    {g : SemilinearAut K F} {g' : SemilinearAut K F'}
    (hgg' : IntertwinesAlong (algebraMap F F') g g') (w : Place K F') :
    (g' • w).inertiaDeg F = w.inertiaDeg F := by
  let i := IsScalarTower.toAlgHom K F F'
  have hi : i.toRingHom.IsIntegral := fun z => Algebra.IsIntegral.isIntegral (R := F) z
  exact inertia_square (i := i) (j := i) (g := g) (h := g') hi hi hgg' w

end AlgebraicCurve.SemilinearAut

namespace AlgebraicCurves.Divisors.Semilinear.Proofs.SemilinearAut_inertiaDeg_smul

/-- Compatibility name for the exported semilinear action theorem. -/
alias solution := AlgebraicCurve.SemilinearAut.inertiaDeg_smul

end AlgebraicCurves.Divisors.Semilinear.Proofs.SemilinearAut_inertiaDeg_smul
