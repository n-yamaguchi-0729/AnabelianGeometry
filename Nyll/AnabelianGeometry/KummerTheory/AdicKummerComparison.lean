/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.KummerTheory.AdicKummerKernel

/-!
# Actual continuous Kummer comparison from a compatible principal witness

The witness is an element of the original Tate module, so its finite torsion coordinates
already satisfy the transition equations. An explicit continuous homogeneous boundary gives
equality of the original continuous H¹ classes. The separate radical-change construction
records the compatibility required when geometric sections supply a different sequence of
radicals.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopRep ContRepresentation

namespace AnabelianGeometry.KummerTheory

open _root_.KummerTheory

private theorem sub_smul_add_normal_form
    {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (u : R) (a b c d : V) :
    (a + b) - u • (c + d) = (a - u • c) + (b - u • d) := by
  rw [smul_add]
  abel

private theorem sub_smul_boundary_normal_form
    {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (u : R) (a b c d t : V) :
    (a - u • b + t) - (c - u • d + t) = (a - c) - u • (b - d) := by
  rw [smul_sub]
  abel

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K]

/-- A compatible Tate-valued principal witness gives equality in actual continuous H¹. -/
theorem adicKummerClass_eq_smul_of_principal
    (a b : Kˣ) (u : ℤ_[p]) (t : TateModule p (Additive (AlgebraicClosure K)ˣ))
    (ht : ∀ g : Gal(AlgebraicClosure K/K),
      adicKummerCocycle p K a g - u • adicKummerCocycle p K b g =
        (TateModule.topRep p (Additive (AlgebraicClosure K)ˣ)
          Gal(AlgebraicClosure K/K)).ρ g t - t) :
    adicKummerClass p K a = u • adicKummerClass p K b := by
  let A := TateModule.topRep p (Additive (AlgebraicClosure K)ˣ) Gal(AlgebraicClosure K/K)
  let C := homogeneousCochains A
  let c : Gal(AlgebraicClosure K/K) → A :=
    fun g => adicKummerCocycle p K a g - u • adicKummerCocycle p K b g
  have hccont : Continuous c :=
    (adicKummerCocycle_continuous p K a).sub
      ((adicKummerCocycle_continuous p K b).const_smul u)
  have hcmul (g h : Gal(AlgebraicClosure K/K)) : c (g * h) = c g + A.ρ g (c h) := by
    change adicKummerCocycle p K a (g * h) - u • adicKummerCocycle p K b (g * h) =
      (adicKummerCocycle p K a g - u • adicKummerCocycle p K b g) +
        A.ρ g (adicKummerCocycle p K a h - u • adicKummerCocycle p K b h)
    rw [adicKummerCocycle_mul, adicKummerCocycle_mul, map_sub, map_smul]
    exact sub_smul_add_normal_form u _ _ _ _
  have hgt (g : Gal(AlgebraicClosure K/K)) : A.ρ g t = c g + t :=
    sub_eq_iff_eq_add.mp (ht g).symm
  let B : C.X 0 :=
    ⟨⟨fun g => c g + t, hccont.add continuous_const⟩, by
      intro g
      apply ContinuousMap.ext
      intro h
      change A.ρ g (c (g⁻¹ * h) + t) = c h + t
      rw [map_add, hgt]
      have hc := hcmul g (g⁻¹ * h)
      rw [mul_inv_cancel_left] at hc
      rw [hc]
      abel⟩
  let z : ContinuousCohomology.cocycles A 1 :=
    adicKummerCycle p K a - u • adicKummerCycle p K b
  have hi : (C.iCycles 1).hom z =
      adicKummerCochain p K a - u • adicKummerCochain p K b := by
    change (C.iCycles 1).hom (adicKummerCycle p K a - u • adicKummerCycle p K b) = _
    rw [map_sub, map_smul]
    have ha : (C.iCycles 1).hom (adicKummerCycle p K a) = adicKummerCochain p K a :=
      ContinuousCohomology.iCycles_cocycleOfElement A 1 (adicKummerCochain p K a)
        (adicKummerCochain_mem_cycles p K a)
    have hb : (C.iCycles 1).hom (adicKummerCycle p K b) = adicKummerCochain p K b :=
      ContinuousCohomology.iCycles_cocycleOfElement A 1 (adicKummerCochain p K b)
        (adicKummerCochain_mem_cycles p K b)
    exact congrArg₂ (fun x y : C.X 1 => x - u • y) ha hb
  have hb : (C.d 0 1).hom B = (C.iCycles 1).hom z := by
    rw [hi]
    apply Subtype.ext
    apply ContinuousMap.ext
    intro g
    apply ContinuousMap.ext
    intro h
    have hd := congrArg (fun v => v g h) (homogeneousCochains.d_apply A 0 B)
    rw [hd]
    simp only [d_succ, d_zero, TopRep.hom_sub, ContIntertwiningMap.sub_apply,
      coind₁ι_toFun, coind₁Map_toFun, ConcreteCategory.hom_ofHom,
      ContinuousMap.sub_apply]
    change (c h + t) - (c g + t) =
      (adicKummerCocycle p K a h - adicKummerCocycle p K a g) -
        u • (adicKummerCocycle p K b h - adicKummerCocycle p K b g)
    dsimp only [c]
    exact sub_smul_boundary_normal_form u _ _ _ _ _
  have hz := ContinuousCohomology.class_eq_zero_of_boundary A z B hb
  change ContinuousCohomology.π A 1
      (adicKummerCycle p K a - u • adicKummerCycle p K b) = 0 at hz
  rw [map_sub, map_smul] at hz
  exact sub_eq_zero.mp hz

omit [CharZero K] in
/-- Ratios between the chosen radicals and another compatible radical sequence form
an actual Tate-module element, rather than unrelated finite coboundary witnesses. -/
def adicKummerRootChange
    (a : Kˣ) (r : ℕ → (AlgebraicClosure K)ˣ)
    (hrpow : ∀ n, r n ^ (p ^ n) = Units.map (algebraMap K (AlgebraicClosure K)).toMonoidHom a)
    (hrcompat : ∀ n, r (n + 1) ^ p = r n) :
    TateModule p (Additive (AlgebraicClosure K)ˣ) :=
  ⟨fun n => Additive.ofMul (adicKummerRoots p K a n / r n), by
    intro n
    constructor
    · apply Additive.toMul.injective
      rw [toMul_zsmul, zpow_natCast]
      change (adicKummerRoots p K a n / r n) ^ (p ^ n) = 1
      rw [div_pow, adicKummerRoots_pow, hrpow, div_self']
    · apply Additive.toMul.injective
      rw [toMul_zsmul, zpow_natCast]
      change (adicKummerRoots p K a (n + 1) / r (n + 1)) ^ p =
        adicKummerRoots p K a n / r n
      rw [div_pow, adicKummerRoots_succ_pow, hrcompat]⟩

omit [CharZero K] in
/-- The compatible radical-change witness has its literal original ratio at every level. -/
@[simp] theorem adicKummerRootChange_coordinate
    (a : Kˣ) (r : ℕ → (AlgebraicClosure K)ˣ)
    (hrpow : ∀ n, r n ^ (p ^ n) = Units.map (algebraMap K (AlgebraicClosure K)).toMonoidHom a)
    (hrcompat : ∀ n, r (n + 1) ^ p = r n) (n : ℕ) :
    ((adicKummerRootChange p K a r hrpow hrcompat).val n).toMul =
      adicKummerRoots p K a n / r n := rfl

omit [CharZero K] in
/-- The radical-change boundary compares the actual chosen root quotients to the
original alternative radicals without making any independent finite-level choice. -/
theorem adicKummerRootChange_quotient
    (a : Kˣ) (r : ℕ → (AlgebraicClosure K)ˣ)
    (hrpow : ∀ n, r n ^ (p ^ n) = Units.map (algebraMap K (AlgebraicClosure K)).toMonoidHom a)
    (hrcompat : ∀ n, r (n + 1) ^ p = r n)
    (g : Gal(AlgebraicClosure K/K)) (n : ℕ) :
    rootQuotient (((adicKummerRootChange p K a r hrpow hrcompat).val n).toMul) g =
      rootQuotient (adicKummerRoots p K a n) g / rootQuotient (r n) g := by
  rw [adicKummerRootChange_coordinate, rootQuotient_div]

end AnabelianGeometry.KummerTheory
