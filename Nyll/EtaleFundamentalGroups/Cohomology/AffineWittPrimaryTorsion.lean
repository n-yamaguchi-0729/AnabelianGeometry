/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.PrimePowerCharacterLifts
public import Nyll.GaloisCohomology.ArtinSchreier.WittTruncation
public import Nyll.EtaleFundamentalGroups.Cohomology.AffineWittCharacters
public import Nyll.ProCGroups.Abelian.MaximalAbelianProP

/-! # Characteristic-primary torsion in the affine fundamental group -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open ArtinSchreierWittTheory

namespace EtaleFundamentalGroups.Cohomology

universe u

variable (X : Scheme.{u}) [IsAffine X] [IsIntegral X] [IsNormalIntegral X]
  (Ω : Type u) [Field Ω] [Algebra X.functionField Ω]
  [IsSepClosed Ω] [IsSepClosure X.functionField Ω]
  (p : ℕ) [Fact p.Prime] [Nontrivial Γ(X, ⊤)]
  [CharP Γ(X, ⊤) p] [CharP Ω p]

local notation "xi" => Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)) ≫
  X.fromSpecStalk (genericPoint X)
local notation "phi" => FiniteEtale.fieldSourceAbsoluteGaloisHom
  X.functionField Ω (X.fromSpecStalk (genericPoint X))

/-- Native affine Witt characters commute with arbitrary finite truncation. -/
theorem affineWittCharacter_truncate {m n : ℕ} (h : m ≤ n)
    (a : TruncatedWittVector p n Γ(X, ⊤)) (γ : Aut (FiniteEtale.fiber xi)) :
    (affineWittCharacter X Ω p m (TruncatedWittVector.truncate h a) γ).toAdd =
      ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))
        ((affineWittCharacter X Ω p n a γ).toAdd) := by
  obtain ⟨r, hr, hχ⟩ := affineWittCharacter_spec X Ω p n a
  have hr' :
      TruncatedWittVector.map (frobenius Ω p) (TruncatedWittVector.truncate h r) -
        TruncatedWittVector.truncate h r =
      TruncatedWittVector.map (algebraMap X.functionField Ω)
        (affineWittGenericCoefficient X p m (TruncatedWittVector.truncate h a)) := by
    have heq := congrArg (TruncatedWittVector.truncate h) hr
    simpa only [map_sub, TruncatedWittVector.truncate_map,
      affineWittGenericCoefficient] using heq
  have hχ' := affineWittCharacter_generic X Ω p m
    (TruncatedWittVector.truncate h a) (TruncatedWittVector.truncate h r) hr'
  obtain ⟨σ, rfl⟩ := FiniteEtale.genericFieldAction_surjective X Ω γ
  change (affineWittCharacter X Ω p m (TruncatedWittVector.truncate h a)
    (phi σ)).toAdd = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))
      ((affineWittCharacter X Ω p n a (phi σ)).toAdd)
  have hlarge : affineWittCharacter X Ω p n a (phi σ) =
      rootCharacter p n Ω (affineWittGenericCoefficient X p n a) r hr σ :=
    congrArg (fun f : Gal(Ω/X.functionField) →ₜ* Multiplicative (ZMod (p ^ n)) =>
      f σ) hχ
  have hsmall : affineWittCharacter X Ω p m (TruncatedWittVector.truncate h a)
      (phi σ) = rootCharacter p m Ω
        (affineWittGenericCoefficient X p m (TruncatedWittVector.truncate h a))
        (TruncatedWittVector.truncate h r) hr' σ :=
    congrArg (fun f : Gal(Ω/X.functionField) →ₜ* Multiplicative (ZMod (p ^ m)) =>
      f σ) hχ'
  rw [hsmall, hlarge]
  apply constantCast_injective p m Ω
  rw [rootCharacter_cast, ← truncate_constantCast h Ω, rootCharacter_cast,
    map_sub, TruncatedWittVector.truncate_map]

/-- Every actual affine p-power character lifts to every larger p-power level. -/
theorem exists_affine_primePower_character_lift {m n : ℕ} (h : m ≤ n)
    (χ : Aut (FiniteEtale.fiber xi) →ₜ* Multiplicative (ZMod (p ^ m))) :
    ∃ ψ : Aut (FiniteEtale.fiber xi) →ₜ* Multiplicative (ZMod (p ^ n)),
      ∀ γ, ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (ψ γ).toAdd =
        (χ γ).toAdd := by
  obtain ⟨a, rfl⟩ := affineWittCharacter_surjective X Ω p m χ
  obtain ⟨b, hb⟩ := TruncatedWittVector.truncate_surjective h a
  refine ⟨affineWittCharacter X Ω p n b, fun γ => ?_⟩
  rw [← affineWittCharacter_truncate X Ω p h b γ, hb]

end EtaleFundamentalGroups.Cohomology

namespace EtaleFundamentalGroups.Cohomology

open ProCGroups ProCGroups.Abelian ProCGroups.ProC

/-- The actual affine maximal abelian pro-p quotient has no p-torsion in
characteristic p. Every lifting input comes from its original Witt covers. -/
theorem affine_abelianProP_eq_one_of_pow_prime
    (X : Scheme) [IsAffine X] [IsIntegral X] [IsNormalIntegral X]
    (Ω : Type) [Field Ω] [Algebra X.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure X.functionField Ω]
    (p : ℕ) [Fact p.Prime] [Nontrivial Γ(X, ⊤)]
    [CharP Γ(X, ⊤) p] [CharP Ω p]
    (a : AbelianProPQuotient p (Aut (FiniteEtale.fiber
      (Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)) ≫
        X.fromSpecStalk (genericPoint X)))))
    (ha : a ^ p = 1) : a = 1 := by
  let xi := Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)) ≫
    X.fromSpecStalk (genericPoint X)
  let G := Aut (FiniteEtale.fiber xi)
  apply eq_one_of_prime_pow_of_character_lifts
    (AbelianProPQuotient.hasOpenNormalBasisInClass p G) _ a ha
  intro n χ
  obtain ⟨ψ, hψ⟩ := exists_affine_primePower_character_lift X Ω p
    (Nat.le_succ n) (χ.comp (AbelianProPQuotient.mk p G))
  refine ⟨AbelianProPQuotient.liftPrimePowerCharacter p (n + 1) ψ, fun q => ?_⟩
  obtain ⟨g, rfl⟩ := AbelianProPQuotient.surjective_mk p G q
  exact hψ g

end EtaleFundamentalGroups.Cohomology
