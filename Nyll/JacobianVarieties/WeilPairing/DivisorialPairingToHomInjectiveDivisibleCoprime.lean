/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Maps.MapSupport
public import Nyll.AlgebraicCurves.Divisors.Principal.HasPrincipalDivisorsFiniteDimensional
public import Nyll.AlgebraicCurves.Divisors.Semilinear.PushforwardSmul
public import Nyll.AlgebraicCurves.FunctionFields.Constants.MemRangeAlgebraMapIsAlgebraic
public import Nyll.AlgebraicCurves.Places.Restriction.RestrictEq
public import Nyll.JacobianVarieties.Pic0.OrdEqMulPowNeNeZero
public import Nyll.JacobianVarieties.WeilPairing.NormDescentEvaluation
public import Nyll.JacobianVarieties.Pic0.TorsionBijectiveInjective
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Trivial characters force Kummer roots to descend

For each automorphism above the base, divide the displacement of a point
on the cover in its Picard group. Choose the resulting representative off
all fibres meeting the original divisor. Its norm supplies a test character,
which recovers the action on the root at degree one.
-/

public section

namespace AlgebraicCurve.DivisorialWeilPairingData

section Detection

variable {K F L : Type*} [Field K] [IsAlgClosed K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F]
    [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L] [FiniteDimensional (RatFunc K) L]
    [HasPrincipalDivisors K F] [HasPrincipalDivisors K L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    {n : ℕ} [NeZero n]

omit [IsAlgClosed K] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
  [FiniteDimensional (RatFunc K) F] [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L]
  [FiniteDimensional (RatFunc K) L] [HasPrincipalDivisors K F] [FiniteDimensional F L] [NeZero n] in
/-- A division class on the cover with support avoiding the prescribed fibres. -/
private theorem divideDisplacement
    (divide : ∀ x : Pic0 K L, ∃ y, (n : ℤ) • y = x)
    (t : SemilinearAut K L) (C : Divisor K L) (D : Divisor K F) :
    ∃ B : Divisor K L, Disjoint D.support (Divisor.pushforward F B).support ∧
      (t • C - C + (n : ℤ) • B).IsPrincipal := by
  classical
  let A : Divisor.degZero (K := K) (F := L) :=
    ⟨t • C - C, Divisor.mem_degZero.mpr (by
      rw [map_sub, SemilinearAut.degree_smul, sub_self])⟩
  obtain ⟨x, hx⟩ := divide (-Pic0.mk A)
  obtain ⟨B, hB, away⟩ :=
    Pic0.exists_mk_eq_forall_notMem_support x (D.support.biUnion fun v => v.fiber L)
  refine ⟨B.val, Finset.disjoint_left.mpr ?_, ?_⟩
  · intro v hv h
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp
      (Divisor.support_pushforward_subset (F := F) B.val h)
    exact away w hw (Finset.mem_biUnion.mpr ⟨_, hv, Place.mem_fiber.mpr rfl⟩)
  · apply (Pic0.mk_eq_zero_iff (A + (n : ℤ) • B)).mp
    rw [Pic0.mk_add, ← Pic0.zsmul_mk, hB, hx, add_neg_cancel]

private theorem fixedRoot
    (e : DivisorialWeilPairingData K F n)
    (divide : ∀ x : Pic0 K L, ∃ y, (n : ℤ) • y = x)
    {x : Pic0.torsion K F n} (kernel : e.toHom x = 0)
    (D : Divisor.degZero (K := K) (F := F)) (hD : Pic0.mk D = x.val)
    (w : Place K L) {f : F} (hf : f ≠ 0)
    (ord : ∀ v : Place K F, v.ord f = (n : ℤ) * D.val v)
    {r : L} (root : r ^ n = algebraMap F L f) (σ : L ≃ₐ[F] L) : σ r = r := by
  have nonzero : algebraMap F L f ≠ 0 := (_root_.map_ne_zero (algebraMap F L)).mpr hf
  have hr : r ≠ 0 := fun hz => nonzero (root.symm.trans
    ((congrArg (· ^ n) hz).trans (zero_pow (NeZero.ne n))))
  have integral : IsIntegral K (σ r / r) := by
    apply IsIntegral.of_pow (NeZero.pos n)
    rw [div_pow, ← map_pow, root, σ.commutes, div_self nonzero]
    exact isIntegral_one
  obtain ⟨ζ, hz⟩ := mem_range_algebraMap_of_isAlgebraic integral.isAlgebraic
  have eigen : σ r = algebraMap K L ζ * r := (div_eq_iff hr).mp hz.symm
  let C : Divisor K L := Finsupp.single w 1
  let t := SemilinearAut.ofAlgAut (σ.symm.restrictScalars K)
  obtain ⟨B, disjoint, u, hu, divu⟩ := divideDisplacement divide t C D.val
  have fixed : SemilinearAut.IntertwinesAlong (algebraMap F L) (1 : SemilinearAut K F) t := by
    intro a
    rw [one_smul]
    exact σ.symm.commutes a
  have orders (v : Place K F) :
      v.ord (Algebra.norm F u) = (n : ℤ) * Divisor.pushforward F B v := by
    rw [← Divisor.pushforwardNormFormula_of_finiteSeparable (K := K) (F := F)
      u hu _ divu v, map_add, map_sub, SemilinearAut.pushforward_smul fixed,
      one_smul, sub_self, zero_add, map_zsmul, smul_apply, smul_eq_mul]
  let d : WeilDatum K F n :=
    ⟨⟨D.val, Units.mk0 f hf, ord, fun v _ => v.isRational_of_isAlgClosed⟩,
      ⟨Divisor.pushforward F B, Units.mk0 (Algebra.norm F u) (Algebra.norm_ne_zero_iff.mpr hu),
        orders, fun v _ => v.isRational_of_isAlgClosed⟩, disjoint⟩
  have value := d.pairing_eq_rootAction_degree root hu σ eigen B C rfl rfl
    (fun v => (divu v).symm)
  have deg : Divisor.degree C = 1 := by
    rw [show C = Finsupp.single w 1 from rfl, Divisor.degree_single,
      Place.deg_eq_one_of_isRational w.isRational_of_isAlgClosed, Nat.cast_one, mul_one]
  have left : d.classLeft = x := Subtype.ext hD
  have trivial : e.pair x d.classRight = 1 := by
    rw [← e.toHom_apply_apply, kernel]; rfl
  rw [← left, e.compatible, value, deg, zpow_neg_one, inv_eq_one] at trivial
  rw [eigen, trivial, map_one, one_mul]

end Detection

open Polynomial in
theorem toHom_injective_of_divisible_coprime_of_isAlgClosed.{u, v}
    {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F]
    [HasPrincipalDivisors K F] {n : ℕ} [NeZero n] (hn : (n : K) ≠ 0)
    (hdiv : ∀ (L' : Type v) [Field L'] [Algebra K L'] [Algebra (RatFunc K) L']
      [IsScalarTower K (RatFunc K) L'] [FiniteDimensional (RatFunc K) L'],
      ∀ (m : ℤ), (m : K) ≠ 0 → ∀ x : Pic0 K L', ∃ y, m • y = x)
    (e : DivisorialWeilPairingData K F n) : Function.Injective e.toHom := by
  refine (injective_iff_map_eq_zero e.toHom).mpr fun x hx => ?_
  by_contra ne
  have nz : x.val ≠ 0 := fun h => ne (Subtype.ext h)
  obtain ⟨D, f, rep, hf, ord, noRoot⟩ :=
    Pic0.exists_ord_eq_mul_and_forall_pow_ne_of_ne_zero (NeZero.ne n) x.property nz
  have active : D.val ≠ 0 := fun h => nz (rep.symm.trans
    ((congrArg Pic0.mk (Subtype.ext h : D = 0)).trans Pic0.mk_zero))
  obtain ⟨v, _⟩ := Finsupp.support_nonempty_iff.mpr active
  let L := (X ^ n - C f).SplittingField
  have hnF : (n : F) ≠ 0 := by
    simpa only [map_natCast] using ((_root_.map_ne_zero (algebraMap K F)).mpr hn)
  have : IsGalois F L := IsGalois.of_separable_splitting_field (separable_X_pow_sub_C f hnF hf)
  have : IsScalarTower K (RatFunc K) L := IsScalarTower.to₁₂₄ K (RatFunc K) F L
  have : FiniteDimensional (RatFunc K) L := Module.Finite.trans F L
  have : HasPrincipalDivisors K L :=
    hasPrincipalDivisors_of_finiteDimensional_of_isSeparable_of_hasPrincipalDivisors K F L
  obtain ⟨w, _⟩ := Place.exists_restrict_eq (M := L) v
  let r : L := rootOfSplitsXPowSubC (NeZero.pos n) f L
  have root : r ^ n = algebraMap F L f := rootOfSplitsXPowSubC_pow (n := n) f L
  have fixed : ∀ σ : L ≃ₐ[F] L, σ r = r :=
    fixedRoot e (hdiv L (n : ℤ) (by exact_mod_cast hn)) hx D rep w hf ord root
  obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed r).mpr fixed
  apply noRoot a
  apply (algebraMap F L).injective
  rw [map_pow, ha, root]

/-- For finite torsion and enough roots of unity, it suffices to test the kernel. -/
theorem perfect_iff_injective {K F : Type*} [Field K] [Field F] [Algebra K F]
    [HasPrincipalDivisors K F] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]
    [Finite (Pic0.torsion K F n)] (e : DivisorialWeilPairingData K F n) :
    e.Perfect ↔ Function.Injective e.toHom :=
  ⟨fun perfect => perfect.1, Pic0.torsion.bijective_of_injective e.toHom⟩

theorem perfect_of_divisible_coprime_of_isAlgClosed.{u, v}
    {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F]
    [HasPrincipalDivisors K F] {n : ℕ} [NeZero n] (hn : (n : K) ≠ 0)
    (hdiv : ∀ (L' : Type v) [Field L'] [Algebra K L'] [Algebra (RatFunc K) L']
      [IsScalarTower K (RatFunc K) L'] [FiniteDimensional (RatFunc K) L'],
      ∀ (m : ℤ), (m : K) ≠ 0 → ∀ x : Pic0 K L', ∃ y, m • y = x)
    [Finite (Pic0.torsion K F n)]
    (e : DivisorialWeilPairingData K F n) : e.Perfect := by
  have : NeZero (n : K) := ⟨hn⟩
  rw [e.perfect_iff_injective]
  exact e.toHom_injective_of_divisible_coprime_of_isAlgClosed hn hdiv

end AlgebraicCurve.DivisorialWeilPairingData
