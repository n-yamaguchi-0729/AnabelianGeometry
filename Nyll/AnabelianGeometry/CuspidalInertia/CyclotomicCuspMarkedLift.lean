module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.CuspidalInertia.CyclotomicType
public import Nyll.ProCGroups.Topologies.Conjugation

/-! # Compatible lifts in the candidate and cusp normalizers -/

@[expose] public section

open ProCGroups ProCGroups.Completion ProCGroups.ProC

namespace AnabelianGeometry.CuspidalInertia

/-- The action on all prime-power roots determines the literal p-adic
cyclotomic scalar of an arithmetic Frobenius. -/
theorem cyclotomicCharacter_eq_natCast_of_root_powers
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (p : ℕ) [Fact p.Prime] (σ : K ≃+* K) (q : ℕ)
    (h : ∀ (n : ℕ) (z : K), z ^ (p ^ n) = 1 → σ z = z ^ q) :
    (cyclotomicCharacter K p σ : ℤ_[p]) = (q : ℤ_[p]) := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  let : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (p ^ n)
  let ζ : Kˣ := (hz.isUnit (NeZero.ne _)).unit
  have hζ : IsPrimitiveRoot ζ (p ^ n) := hz.isUnit_unit (NeZero.ne _)
  let a : ZMod (p ^ n) := (cyclotomicCharacter K p σ : ℤ_[p]).toZModPow n
  have hroot : (ζ : K) ^ (p ^ n) = 1 := congrArg Units.val hζ.pow_eq_one
  have he : ζ ^ a.val = ζ ^ q := Units.ext
    ((cyclotomicCharacter.spec p σ (ζ : K) hroot).symm.trans (h n ζ hroot))
  have hmod : a.val ≡ q [MOD p ^ n] := by
    have heq := pow_eq_pow_iff_modEq.mp he
    rwa [IsPrimitiveRoot.iff_orderOf.mp hζ] at heq
  change a = PadicInt.toZModPow n (q : ℤ_[p])
  rw [map_natCast, ← ZMod.natCast_zmod_val a]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [TopologicalSpace Gal(K/k)]
variable (π : E →ₜ* Gal(K/k))
variable [CompactSpace π.toMonoidHom.ker] [T2Space π.toMonoidHom.ker]
  [TotallyDisconnectedSpace π.toMonoidHom.ker]

/-- The two cyclotomic normalizers have a common open Galois image. A
label in this intersection has lifts with the same cyclotomic scalar, and
the correction from the candidate lift to the cusp lift is geometric. -/
theorem cyclotomicNormalizers_open_common_image_and_marked_lifts
    (p : ℕ) [Fact p.Prime]
    (hG : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) π.toMonoidHom.ker)
    (I J : ClosedSubgroup π.toMonoidHom.ker)
    (hI : IsCyclotomicType p π hG I) (hJ : IsCyclotomicType p π hG J) :
    let G := π.toMonoidHom.ker
    let N (L : ClosedSubgroup G) := Subgroup.normalizer ((L.toSubgroup.map G.subtype) : Set E)
    let U := (N I).map π.toMonoidHom ⊓ (N J).map π.toMonoidHom
    IsOpen (U : Set Gal(K/k)) ∧
      ∀ σ ∈ U, ∃ (h d : E) (a : G),
        h ∈ N I ∧ d ∈ N J ∧ π h = σ ∧ π d = σ ∧ (a : E) = d * h⁻¹ ∧
        let e := ProCGroups.Subgroup.conjNormalContinuousMulEquiv G h
        let c := ProCGroups.Subgroup.conjNormalContinuousMulEquiv G d
        let χ := Multiplicative.ofAdd (cyclotomicCharacter K p σ.toRingEquiv : ℤ_[p])
        (∀ z ∈ I, e z = padicPowerHom p hG z χ) ∧
          (∀ x ∈ J, c x = padicPowerHom p hG x χ) ∧
          (∀ x : G, a * e x * a⁻¹ = c x) := by
  intro G N U
  refine ⟨hI.1.inter hJ.1, ?_⟩
  rintro σ ⟨⟨h, hh, hσ⟩, ⟨d, hd, dσ⟩⟩
  change π h = σ at hσ
  change π d = σ at dσ
  have ha : d * h⁻¹ ∈ G := by
    change π (d * h⁻¹) = 1
    rw [map_mul, map_inv, hσ, dσ, mul_inv_cancel]
  let a : G := ⟨d * h⁻¹, ha⟩
  refine ⟨h, d, a, hh, hd, hσ, dσ, rfl, ?_, ?_, ?_⟩
  · intro z hz
    apply Subtype.ext
    change h * (z : E) * h⁻¹ = _
    rw [← hσ]
    exact hI.2 h hh z hz
  · intro x hx
    apply Subtype.ext
    change d * (x : E) * d⁻¹ = _
    rw [← dσ]
    exact hJ.2 d hd x hx
  · intro x
    apply Subtype.ext
    change (d * h⁻¹) * (h * (x : E) * h⁻¹) * (d * h⁻¹)⁻¹ = d * (x : E) * d⁻¹
    group

end AnabelianGeometry.CuspidalInertia
