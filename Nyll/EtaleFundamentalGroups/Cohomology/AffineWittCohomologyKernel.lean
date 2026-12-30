/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.AffineWittClasses
public import Nyll.EtaleFundamentalGroups.Cohomology.AffineWittCohomology
public import Nyll.EtaleFundamentalGroups.Cohomology.AffineWittPrimaryTorsion

/-!
# Actual affine cohomology relations and Witt reduction

The existing exact native character presentation detects equality in the original derived
H¹. Its primitive lies in the original normal affine section ring. This is the relation
needed on the overlap of the proper two-chart cover; no etale–coherent comparison is
assumed.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups.Cohomology

variable (X : Scheme) [IsAffine X] [IsIntegral X] [IsNormalIntegral X]
  (Ω : Type) [Field Ω] [Algebra X.functionField Ω]
  [IsSepClosed Ω] [IsSepClosure X.functionField Ω]
  (p m : ℕ) [Fact p.Prime] [Nontrivial Γ(X, ⊤)]
  [CharP Γ(X, ⊤) p] [CharP Ω p] [NeZero (p ^ m)]

local notation "xi" => Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)) ≫
  X.fromSpecStalk (genericPoint X)

/-- An actual derived affine Witt class vanishes exactly when its original
coefficient has a Frobenius primitive in the original affine ring. -/
theorem affineWittCohomologyClass_eq_zero_iff
    (a : TruncatedWittVector p m Γ(X, ⊤)) :
    affineWittCohomologyClass X Ω p m a = 0 ↔
      ∃ b : TruncatedWittVector p m Γ(X, ⊤),
        TruncatedWittVector.map (frobenius Γ(X, ⊤) p) b - b = a := by
  let A := affineWittCoefficient p m
  let : TopologicalSpace (Multiplicative A) := ⊥
  have : DiscreteTopology (Multiplicative A) := ⟨rfl⟩
  rw [← affineWittCharacter_eq_one_iff X Ω p m a]
  constructor
  · intro ha
    have hz := (h1Character_eq_one_iff A xi
      (affineWittCohomologyClass X Ω p m a)).mpr ha
    apply ContinuousMonoidHom.ext
    intro γ
    exact (h1Character_affineWittCohomologyClass X Ω p m a γ).symm.trans
      (DFunLike.congr_fun hz γ)
  · intro ha
    apply (h1Character_eq_one_iff A xi _).mp
    apply ContinuousMonoidHom.ext
    intro γ
    exact (h1Character_affineWittCohomologyClass X Ω p m a γ).trans
      (DFunLike.congr_fun ha γ)

/-- Equality of actual affine H¹ classes gives the original overlap Witt relation. -/
theorem affineWittCohomologyClass_eq_iff
    (a b : TruncatedWittVector p m Γ(X, ⊤)) :
    affineWittCohomologyClass X Ω p m a = affineWittCohomologyClass X Ω p m b ↔
      ∃ c : TruncatedWittVector p m Γ(X, ⊤),
        TruncatedWittVector.map (frobenius Γ(X, ⊤) p) c - c = a - b := by
  rw [← sub_eq_zero, ← affineWittCohomologyClass_sub,
    affineWittCohomologyClass_eq_zero_iff X Ω p m]

/-- Native Witt truncation is precisely coefficient reduction on the
original derived cohomology class. -/
theorem affineWittCohomologyClass_truncate {n : ℕ} [NeZero (p ^ n)]
    (h : m ≤ n) (a : TruncatedWittVector p n Γ(X, ⊤)) :
    affineWittCohomologyClass X Ω p m (TruncatedWittVector.truncate h a) =
      Sheaf.H.map.{0} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{0}).map
        (AddCommGrpCat.ofHom
          (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))).toAddMonoidHom)) 1
          (affineWittCohomologyClass X Ω p n a) := by
  let A := affineWittCoefficient p n
  let B := affineWittCoefficient p m
  let : TopologicalSpace (Multiplicative A) := ⊥
  have : DiscreteTopology (Multiplicative A) := ⟨rfl⟩
  let : TopologicalSpace (Multiplicative B) := ⊥
  have : DiscreteTopology (Multiplicative B) := ⟨rfl⟩
  let α : A ⟶ B := AddCommGrpCat.ofHom
    (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))).toAddMonoidHom
  apply h1Character_injective B xi
  apply ContinuousMonoidHom.ext
  intro γ
  have hn := congrArg (fun χ => χ γ)
    (h1Character_naturality α xi (affineWittCohomologyClass X Ω p n a))
  refine (h1Character_affineWittCohomologyClass X Ω p m
    (TruncatedWittVector.truncate h a) γ).trans ?_
  refine Eq.trans ?_ hn
  apply Multiplicative.toAdd.injective
  exact (affineWittCharacter_truncate X Ω p h a γ).trans
    (congrArg (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)))
      (congrArg Multiplicative.toAdd
        (h1Character_affineWittCohomologyClass X Ω p n a γ).symm))

end EtaleFundamentalGroups.Cohomology
