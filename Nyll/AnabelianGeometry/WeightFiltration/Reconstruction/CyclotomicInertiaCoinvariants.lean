/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.KummerTheory.AdicKummerClass
public import Nyll.EtaleFundamentalGroups.StrictHenselian.NormalizationInertiaCyclotomicNontrivial

/-! # Inertia-invariant forms on the original cyclotomic Tate module -/

public section

open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.StrictHenselian
open AnabelianGeometry.KummerTheory

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] normalizationInertiaImageAction

private theorem unitTorsion_card {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Nat.card (Submodule.torsionBy ℤ (Additive Lˣ) ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ 1 := by
  let m := p ^ n
  have hm : m ≠ 0 := pow_ne_zero n (Fact.out : p.Prime).ne_zero
  let : NeZero m := ⟨hm⟩
  let : NeZero (m : L) := ⟨Nat.cast_ne_zero.mpr hm⟩
  let e : (Submodule.torsionBy ℤ (Additive Lˣ) (m : ℤ)) ≃ rootsOfUnity m L :=
    { toFun := fun x => ⟨x.val.toMul, (mem_rootsOfUnity m _).mpr (by
        have h := congrArg Additive.toMul ((Submodule.mem_torsionBy_iff _ _).mp x.property)
        rwa [toMul_zsmul, zpow_natCast] at h)⟩
      invFun := fun x => ⟨Additive.ofMul x.val, (Submodule.mem_torsionBy_iff _ _).mpr (by
        apply Additive.toMul.injective
        rw [toMul_zsmul, zpow_natCast]
        exact (mem_rootsOfUnity m _).mp x.property)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  exact (Nat.card_congr e).trans ((HasEnoughRootsOfUnity.natCard_rootsOfUnity L m).trans
    (pow_one m).symm)


/-- A linear form on the cyclotomic Tate module vanishes if it is invariant
under an automorphism moving a primitive root at one prime-power level. -/
theorem cyclotomicTateHom_eq_zero_of_primitiveRoot_moved
    {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero L] [IsAlgClosed L]
    (p : ℕ) [Fact p.Prime] (n : ℕ) (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (n + 1)))
    (g : Gal(L/K)) (hmove : g ζ ≠ ζ)
    (F : TateModule p (Additive Lˣ) →ₗ[ℤ_[p]] ℤ_[p])
    (hF : F.comp (TateModule.rep p (Additive Lˣ) Gal(L/K) g) = F) : F = 0 := by
  have hp : p.Prime := Fact.out
  let m := p ^ (n + 1)
  let : NeZero m := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (m : L) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne m)⟩
  let V := TateModule p (Additive Lˣ)
  let T : Module.End ℤ_[p] V := TateModule.rep p (Additive Lˣ) Gal(L/K) g
  have hT : T ≠ 1 := by
    intro heq
    have hfix := (TateModule.rep_eq_one_iff_forall_torsionBy 1 (unitTorsion_card p) g).mp heq
    let z : Lˣ := Units.mk0 ζ (hζ.ne_zero (NeZero.ne m))
    have hz : Additive.ofMul z ∈ Submodule.torsionBy ℤ (Additive Lˣ) ((p ^ (n + 1) : ℕ) : ℤ) := by
      apply (Submodule.mem_torsionBy_iff _ _).mpr
      apply Additive.toMul.injective
      rw [toMul_zsmul, zpow_natCast]
      exact Units.ext hζ.pow_eq_one
    exact hmove (congrArg (fun x : Additive Lˣ => (x.toMul : L)) (hfix (n + 1) _ hz))
  obtain ⟨b⟩ := TateModule.nonempty_basis_of_card_torsionBy p 1 (unitTorsion_card (L := L) p)
  have hb (x : V) : b.repr x 0 • b 0 = x := by
    simpa only [Fin.sum_univ_one] using b.sum_repr x
  let a := b.repr (T (b 0)) 0
  have ha₀ : T (b 0) = a • b 0 := (hb (T (b 0))).symm
  have ha : a ≠ 1 := by
    intro heq
    apply hT
    apply LinearMap.ext
    intro x
    change T x = x
    calc
      T x = T (b.repr x 0 • b 0) := congrArg T (hb x).symm
      _ = x := by rw [map_smul, ha₀, heq, one_smul, hb]
  have hval : a * F (b 0) = F (b 0) := by
    have hv := LinearMap.congr_fun hF (b 0)
    change F (T (b 0)) = F (b 0) at hv
    rwa [ha₀, map_smul, smul_eq_mul] at hv
  have hzero : F (b 0) = 0 := by
    have hmul : (a - 1) * F (b 0) = 0 := by rw [sub_mul, one_mul, hval, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr ha)
  apply LinearMap.ext
  intro x
  change F x = 0
  calc
    F x = F (b.repr x 0 • b 0) := congrArg F (hb x).symm
    _ = 0 := by rw [map_smul, hzero, smul_zero]

/-- An inertia-invariant p-adic linear functional on the actual cyclotomic
Tate module vanishes. This applies to the characteristic-primary cusp
terms at mixed-characteristic good reduction. -/
theorem inertiaInvariant_cyclotomicTateHom_eq_zero
    (A K L : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Field L] [CharZero L] [IsAlgClosed L] [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsGalois K L]
    (Q : Ideal (integralClosure A L)) [Q.IsMaximal]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField A) p]
    (F : TateModule p (Additive Lˣ) →ₗ[ℤ_[p]] ℤ_[p])
    (hF : ∀ g ∈ Q.inertia Gal(L/K), F.comp (TateModule.rep p (Additive Lˣ) Gal(L/K) g) = F) :
    F = 0 := by
  obtain ⟨n, hn⟩ := exists_primePower_level_moved_by_normalization_inertia A K L Q p
  have hp : p.Prime := Fact.out
  let m := p ^ (n + 1)
  let : NeZero m := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (m : L) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne m)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L m
  obtain ⟨g, hg, hmove⟩ := hn ζ hζ
  exact cyclotomicTateHom_eq_zero_of_primitiveRoot_moved p n ζ hζ g hmove F (hF g hg)

end AnabelianGeometry.WeightFiltration
