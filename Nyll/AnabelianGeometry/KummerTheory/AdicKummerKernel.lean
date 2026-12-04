/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.KummerTheory.AdicKummerRigidity

/-!
# The kernel of the original continuous adic Kummer map

Coherent radicals in the base field make the original Tate-valued cocycle principal. Such
radicals are constructed explicitly for prime-to-p roots of unity. The converse follows from
the proved finite power-class separation.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopRep ContRepresentation

namespace ContinuousCohomology

/-- An explicit continuous boundary has zero cohomology class. -/
theorem class_eq_zero_of_boundary
    {R G : Type} [CommRing R] [TopologicalSpace R]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : TopRep.{0} R G) (z : cocycles A 1) (b : (homogeneousCochains A).X 0)
    (hb : ((homogeneousCochains A).d 0 1).hom b =
      ((homogeneousCochains A).iCycles 1).hom z) : π A 1 z = 0 := by
  let C := homogeneousCochains A
  have hz : z = (C.toCycles 0 1).hom b := by
    let F := forget₂ (TopModuleCat R) (ModuleCat R)
    apply (ModuleCat.mono_iff_injective (F.map (C.iCycles 1))).mp inferInstance
    change (C.iCycles 1).hom z = (C.iCycles 1).hom ((C.toCycles 0 1).hom b)
    exact hb.symm.trans ((ConcreteCategory.congr_hom (C.toCycles_i 0 1) b).symm)
  rw [hz]
  exact ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ 0 1) b

end ContinuousCohomology

namespace AnabelianGeometry.KummerTheory

open _root_.KummerTheory

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K]

/-- A principal original Tate-valued Kummer cocycle has zero continuous H¹ class. -/
theorem adicKummerClass_eq_zero_of_principal
    (a : Kˣ) (t : TateModule p (Additive (AlgebraicClosure K)ˣ))
    (ht : ∀ g : Gal(AlgebraicClosure K/K),
      adicKummerCocycle p K a g =
        (TateModule.topRep p (Additive (AlgebraicClosure K)ˣ)
          Gal(AlgebraicClosure K/K)).ρ g t - t) :
    adicKummerClass p K a = 0 := by
  let A := TateModule.topRep p (Additive (AlgebraicClosure K)ˣ) Gal(AlgebraicClosure K/K)
  let C := homogeneousCochains A
  let c : Gal(AlgebraicClosure K/K) → A := adicKummerCocycle p K a
  have hgt (g : Gal(AlgebraicClosure K/K)) : A.ρ g t = c g + t :=
    (sub_eq_iff_eq_add.mp (ht g).symm)
  let b : C.X 0 :=
    ⟨⟨fun g => c g + t, (adicKummerCocycle_continuous p K a).add continuous_const⟩, by
      intro g
      apply ContinuousMap.ext
      intro h
      change A.ρ g (c (g⁻¹ * h) + t) = c h + t
      rw [map_add, hgt]
      have hc := adicKummerCocycle_mul p K a g (g⁻¹ * h)
      rw [mul_inv_cancel_left] at hc
      change c h = c g + A.ρ g (c (g⁻¹ * h)) at hc
      rw [hc]
      abel⟩
  have hb : (C.d 0 1).hom b = adicKummerCochain p K a := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro g
    apply ContinuousMap.ext
    intro h
    have hd := congrArg (fun z => z g h) (homogeneousCochains.d_apply A 0 b)
    rw [hd]
    simp only [d_succ, d_zero, TopRep.hom_sub, ContIntertwiningMap.sub_apply,
      coind₁ι_toFun, coind₁Map_toFun, ConcreteCategory.hom_ofHom,
      ContinuousMap.sub_apply]
    change (c h + t) - (c g + t) = c h - c g
    abel
  apply ContinuousCohomology.class_eq_zero_of_boundary A (adicKummerCycle p K a) b
  rw [adicKummerCycle, ContinuousCohomology.iCycles_cocycleOfElement]
  exact hb

/-- Coherent base-field radicals give an explicit principal witness for the actual Kummer map. -/
theorem adicKummerClass_eq_zero_of_coherent_base_roots
    (a : Kˣ) (b : ℕ → Kˣ) (hb0 : b 0 = a) (hb : ∀ n, b (n + 1) ^ p = b n) :
    adicKummerClass p K a = 0 := by
  let f := Units.map (algebraMap K (AlgebraicClosure K)).toMonoidHom
  have hbn (n : ℕ) : b n ^ (p ^ n) = a := by
    induction n with
    | zero => rw [pow_zero, pow_one, hb0]
    | succ n ih => rw [pow_succ, mul_comm (p ^ n) p, pow_mul, hb, ih]
  let t : TateModule p (Additive (AlgebraicClosure K)ˣ) :=
    ⟨fun n => Additive.ofMul (adicKummerRoots p K a n / f (b n)), by
      intro n
      constructor
      · apply Additive.toMul.injective
        rw [toMul_zsmul, zpow_natCast]
        change (adicKummerRoots p K a n / f (b n)) ^ (p ^ n) = 1
        rw [div_pow, adicKummerRoots_pow, ← map_pow, hbn, div_self']
      · apply Additive.toMul.injective
        rw [toMul_zsmul, zpow_natCast]
        change (adicKummerRoots p K a (n + 1) / f (b (n + 1))) ^ p =
          adicKummerRoots p K a n / f (b n)
        rw [div_pow, adicKummerRoots_succ_pow, ← map_pow, hb]⟩
  apply adicKummerClass_eq_zero_of_principal p K a t
  intro g
  apply Subtype.ext
  funext n
  change rootQuotient (adicKummerRoots p K a n) g =
    rootQuotient (adicKummerRoots p K a n / f (b n)) g
  have hbase : rootQuotient (f (b n)) g = 1 := by
    apply (rootQuotient_eq_one_iff (f (b n)) g).mpr
    apply Units.ext
    exact g.commutes (b n : K)
  rw [rootQuotient_div, hbase, div_one]

/-- A prime-to-p root of unity has compatible p-power radicals in the base field itself. -/
theorem adicKummerClass_eq_zero_of_coprime_order (a : Kˣ)
    (ha : p.Coprime (orderOf a)) : adicKummerClass p K a = 0 := by
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime ha
  apply adicKummerClass_eq_zero_of_coherent_base_roots p K a (fun n => a ^ (k ^ n))
  · rw [pow_zero, pow_one]
  · intro n
    rw [pow_succ, mul_comm (k ^ n) k, pow_mul,
      pow_right_comm (a ^ k) (k ^ n) p, pow_right_comm a k p, hk]

/-- The identity unit has zero class for the original continuous Kummer construction. -/
theorem adicKummerClass_one : adicKummerClass p K 1 = 0 :=
  adicKummerClass_eq_zero_of_coprime_order p K 1 (by
    rw [orderOf_one]
    exact Nat.coprime_one_right p)

/-- The actual adic Kummer kernel is exactly the prime-to-p roots of unity. -/
theorem adicKummerClass_eq_zero_iff (hfg : Field.FG K) (a : Kˣ) :
    adicKummerClass p K a = 0 ↔ IsOfFinOrder a ∧ p.Coprime (orderOf a) := by
  constructor
  · intro h
    have heq : adicKummerClass p K a = adicKummerClass p K 1 :=
      h.trans (adicKummerClass_one p K).symm
    simpa only [div_one] using primeToOrder_div_of_adicKummerClass_eq p K hfg a 1 heq
  · intro h
    exact adicKummerClass_eq_zero_of_coprime_order p K a h.2

end AnabelianGeometry.KummerTheory
