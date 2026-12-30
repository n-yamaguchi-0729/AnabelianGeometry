/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.ProCGroups.ProC.MaximalQuotients.ArithmeticCyclicCharacters

/-!
# Finite Kummer cocycles on the original arithmetic metabelian quotient

The coefficient action is retained through the original arithmetic projection. A continuous
cocycle with finite abelian p-primary coefficients kills the geometric residual core and the
geometric second derived subgroup. Thus its original values are available on the actual
quotient, even when the roots of unity do not lie in the base field. No full
fundamental-group lift is required.
-/

@[expose] public section
noncomputable section

namespace ProCGroups.ProC

open FiniteStepSolvableQuotients Abelian.MixedAbelianProSigma

universe u v w

section Descent

variable {P : Type u} [Group P] [TopologicalSpace P]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {C : Type w} [CommGroup C] [TopologicalSpace C] [MulDistribMulAction Γ C]

/-- A cocycle trivial on a geometric normal subgroup descends continuously,
with its original arithmetic coefficient action and representative values. -/
theorem exists_continuous_cocycle_quotient
    (π : P →ₜ* Γ) (N : Subgroup P) [N.Normal]
    (hN : N ≤ π.toMonoidHom.ker)
    (f : C(P, C)) (hf : ∀ x y, f (x * y) = (π x • f y) * f x)
    (hkill : ∀ x ∈ N, f x = 1) :
    ∃ g : C(P ⧸ N, C),
      (∀ x : P, g (QuotientGroup.mk' N x) = f x) ∧
      ∀ x y, g (x * y) =
        ((QuotientGroup.liftₜ N π hN) x • g y) * g x := by
  let g : P ⧸ N → C := Quotient.lift f (by
    intro x y hxy
    have hmem : x⁻¹ * y ∈ N := QuotientGroup.leftRel_apply.mp hxy
    have h := hf x (x⁻¹ * y)
    rw [mul_inv_cancel_left, hkill _ hmem, smul_one, one_mul] at h
    exact h.symm)
  have hg : Continuous g := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
    f.continuous
  refine ⟨⟨g, hg⟩, fun _ => rfl, ?_⟩
  intro x y
  refine QuotientGroup.induction_on x (fun a => ?_)
  refine QuotientGroup.induction_on y (fun b => ?_)
  exact hf a b

/-- On the actual geometric kernel the crossed cocycle is an ordinary
continuous character into the same coefficient group. -/
def geometricCocycleCharacter
    (π : P →ₜ* Γ) (f : C(P, C))
    (hf : ∀ x y, f (x * y) = (π x • f y) * f x) :
    π.toMonoidHom.ker →ₜ* C where
  toFun x := f x.val
  map_one' := by
    have h := hf 1 1
    have hπ : π 1 = 1 := π.map_one
    rw [one_mul, hπ, one_smul] at h
    exact mul_eq_left.mp h.symm
  map_mul' x y := by
    have h := hf x.val y.val
    have hx : π x.val = 1 := x.property
    rw [hx, one_smul, mul_comm] at h
    exact h
  continuous_toFun := f.continuous.comp continuous_subtypeVal

end Descent

section Arithmetic

variable (p : ℕ) [Fact p.Prime]
variable {P : Type u} {C : Type w} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [T2Space P] [CommGroup C] [TopologicalSpace C] [DiscreteTopology C] [Finite C]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [MulDistribMulAction Γ C]

/-- Original finite p-primary Kummer cocycles descend through the actual
geometrically pro-p quotient, with no residual-kernel premise. -/
theorem exists_arithmeticProP_cocycle
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
    (n : ℕ) (hpow : ∀ z : C, z ^ (p ^ n) = 1)
    (f : C(P, C)) (hf : ∀ x y, f (x * y) = (π x • f y) * f x) :
    ∃ g : C(ArithmeticProPQuotient p π.toMonoidHom.ker, C),
      (∀ x, g (arithmeticProPMk p π.toMonoidHom.ker x) = f x) ∧
      ∀ x y, g (x * y) = (arithmeticProPProjection p π x • g y) * g x := by
  let χ := geometricCocycleCharacter π f hf
  have hC : FiniteGroupClass.pGroup p C :=
    ⟨inferInstance, isPGroup_iff_pow_pow_eq_one.mpr (fun z => ⟨n, hpow z⟩)⟩
  let K := χ.toMonoidHom.ker
  have hclosed : IsClosed (K : Set π.toMonoidHom.ker) :=
    isClosed_singleton.preimage χ.continuous
  let : T2Space (π.toMonoidHom.ker ⧸ K) := by
    have : IsClosed (K : Set π.toMonoidHom.ker) := hclosed
    infer_instance
  let : Finite (π.toMonoidHom.ker ⧸ K) := Finite.of_injective
    (QuotientGroup.kerLift χ.toMonoidHom) (QuotientGroup.kerLift_injective χ.toMonoidHom)
  have hK : FiniteGroupClass.pGroup p (π.toMonoidHom.ker ⧸ K) :=
    ⟨inferInstance, hC.2.of_injective (QuotientGroup.kerLift χ.toMonoidHom)
      (QuotientGroup.kerLift_injective χ.toMonoidHom)⟩
  have hbasis : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      (π.toMonoidHom.ker ⧸ K) :=
    HasOpenNormalBasisInClass.of_finite_discrete
      (FiniteGroupClass.pGroup_formation p).quotientClosed hK
  have hcore := proCResidualCore_le_of_proCQuotient K hclosed hbasis
  exact exists_continuous_cocycle_quotient π (arithmeticProPKernel p π.toMonoidHom.ker)
    (arithmeticProPKernel_le p π.toMonoidHom.ker) f hf
    (by
      rintro x ⟨d, hd, hdx⟩
      have hvalue : f d.val = 1 := hcore hd
      exact (congrArg f hdx).symm.trans hvalue)

/-- Every original continuous finite p-primary Kummer cocycle is defined on the
actual arithmetic pro-p metabelian group, with its full Galois coefficient action. -/
theorem exists_arithmeticProPMetabelian_cocycle
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
    (n : ℕ) (hpow : ∀ z : C, z ^ (p ^ n) = 1)
    (f : C(P, C)) (hf : ∀ x y, f (x * y) = (π x • f y) * f x) :
    ∃ g : C(ArithmeticProPMetabelianQuotient p π, C),
      (∀ x, g (arithmeticMetabelianMk
        (arithmeticProPProjection p π).toMonoidHom.ker
          (arithmeticProPMk p π.toMonoidHom.ker x)) = f x) ∧
      ∀ x y, g (x * y) = (arithmeticProPMetabelianProjection p π x • g y) * g x := by
  obtain ⟨g, hgf, hg⟩ := exists_arithmeticProP_cocycle p π n hpow f hf
  let q := arithmeticProPProjection p π
  let χ := geometricCocycleCharacter q g hg
  have hkill (x) (hx : x ∈ arithmeticSecondDerived q.toMonoidHom.ker) : g x = 1 := by
    obtain ⟨d, hd, hdx⟩ := hx
    have h := topDerived_map_le χ 2 ⟨d, hd, rfl⟩
    rw [topDerivedTop_eq_bot_of_commGroup (G := C) (m := 2) (by decide)] at h
    have hvalue : g d.val = 1 := h
    exact (congrArg g hdx).symm.trans hvalue
  obtain ⟨a, ha, hcross⟩ := exists_continuous_cocycle_quotient q
    (arithmeticSecondDerived q.toMonoidHom.ker)
      (arithmeticSecondDerived_le q.toMonoidHom.ker) g hg hkill
  exact ⟨a, fun x => (ha _).trans (hgf x), hcross⟩

end Arithmetic
end ProCGroups.ProC
