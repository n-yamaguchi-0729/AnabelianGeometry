/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Tate.RestrictedComparison
public import Nyll.AnabelianGeometry.WeightFiltration.PicardFrobeniusWeights

/-!
# Divisible subgroups with cyclotomic Frobenius

A prime-to-characteristic torsion point divisible within the cyclotomic
subgroup lifts to a Tate vector with the same Frobenius eigenvalue. For a
Jacobian this forces the point to vanish. This rules out any contribution
of a split torus to the ordinary Jacobian under an equivariant abstract map.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.RelPicard AlgebraicGeometry.SmoothProperCurve
open NeronModelInfra GoodReductionJacobian ProCGroups

namespace AnabelianGeometry.FiniteField

private theorem exists_tate_family_in_range_of_divisible
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (n : ℕ) (x : A) (hx : n • x = 0)
    (hs : Function.Surjective fun a : A => n • a) :
    ∃ t : TateModule n B, TateModule.proj n B 1 t = f x ∧
      ∀ m, ∃ a : A, TateModule.proj n B m t = f a := by
  choose r hr using hs
  let u : ℕ → A
    | 0 => 0
    | i + 1 => r^[i] x
  have hu (i : ℕ) : n • u (i + 1) = u i := by
    cases i with
    | zero => exact hx
    | succ i =>
      change n • r^[i + 1] x = r^[i] x
      rw [Function.iterate_succ_apply']
      exact hr _
  let t : TateModule n B := ⟨fun i => f (u i), by
    apply (tate_levels _).mpr
    refine Stacks.AbelianGroup.mem_tateSubgroup.mpr ⟨f.map_zero, ?_⟩
    intro i
    exact (map_nsmul f n (u (i + 1))).symm.trans (congrArg f (hu i))⟩
  exact ⟨t, rfl, fun i => ⟨u i, rfl⟩⟩

/-- A homomorphism to the represented Jacobian from a divisible torsion
group of order prime to the characteristic vanishes if its image is acted
on by a positive power of Frobenius through the cyclotomic scalar. -/
theorem representedJacobian_eq_zero_of_divisible_frobenius_pow_scalar
    (k Ω : Type) [Field k] [Fintype k] [Field Ω] [IsAlgClosed Ω]
    [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
    {C : Scheme} (c : C ⟶ Spec (CommRingCat.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c)
    (D : RelativePic0Designation k c)
    (hD : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    [Smooth D.toBase] [IsProper D.toBase] [GeometricallyConnected D.toBase]
    (r : ℕ) (hr : r ≠ 0) {A : Type*} [AddCommGroup A]
    (htor : ∀ a : A, ∃ n : ℕ+, IsUnit ((n : ℕ) : k) ∧ (n : ℕ) • a = 0)
    (hdiv : ∀ n : ℕ+, Function.Surjective fun a : A => (n : ℕ) • a) :
    let G := RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) hD
    let hc : G.IsCommutative :=
      RepresentsRelSubPic.relativeGroupLaw_isCommutative (P := algEquivZeroGroupCut c ε) hD
    ∀ f : A →+ G.AlgPoints hc Ω,
      (∀ a, RelativeGroupLaw.AlgPoints.map (L := G) (hc := hc)
        (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω ^ r).toAlgHom (f a) =
          Fintype.card k ^ r • f a) → f = 0 := by
  intro G hc f hF
  apply AddMonoidHom.ext
  intro a
  change f a = 0
  obtain ⟨n, hn, ha⟩ := htor a
  by_cases h : (n : ℕ) = 1
  · rw [h, one_smul] at ha
    rw [ha, map_zero]
  have htwo : 2 ≤ (n : ℕ) := Nat.succ_le_iff.mpr (lt_of_le_of_ne n.property (Ne.symm h))
  obtain ⟨t, ht, htf⟩ := exists_tate_family_in_range_of_divisible f n a ha (hdiv n)
  let I := Submonoid.powers n
  have hI (i : I) : IsUnit ((i.val : ℕ) : k) := by
    obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff i.val n).mp i.property
    rw [← hm]
    exact (Nat.cast_pow (α := k) (n : ℕ) m).symm ▸ hn.pow m
  let e := TateModule.restrictedEquiv n (G.AlgPoints hc Ω) htwo
  have he : e t = 0 := by
    apply representedJacobian_restrictedTate_eq_zero_of_frobenius_pow_scalar
      k Ω c ε D hD I hI r hr
    intro i
    apply Subtype.ext
    change RelativeGroupLaw.AlgPoints.map (L := G) (hc := hc)
        (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω ^ r).toAlgHom
        (TateModule.proj (n : ℕ) _ (Submonoid.log i) t) =
      Fintype.card k ^ r • TateModule.proj (n : ℕ) _ (Submonoid.log i) t
    obtain ⟨z, hz⟩ := htf (Submonoid.log i)
    rw [hz, hF]
  have hz : t = 0 := e.injective (he.trans e.map_zero.symm)
  rw [← ht, hz, map_zero]

end AnabelianGeometry.FiniteField
