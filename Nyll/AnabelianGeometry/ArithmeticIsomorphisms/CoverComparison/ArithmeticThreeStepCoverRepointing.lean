/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.NativeThreeStepCoverRepointing
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.GeometricBasePoint

/-! # Arithmetic labels of normal covers at a new geometric point -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open ProCGroups.FiniteStepSolvableQuotients

namespace AlgebraicGeometry.FiniteEtale

attribute [local instance] threeStepKernelCompact
  threeStepOpenSubgroupTopologicalGroup threeStepOpenSubgroupCompact

universe u

/-- At a chosen geometric point of a normal covering scheme, the original
arithmetic and three-step labels can be retained using a correction from the
ambient arithmetic group. Normality preserves the literal covering subgroup. -/
theorem exists_arithmetic_threeStep_normalCover_repointing
    (k κ : Type u) [Field k] [Field κ]
    [Algebra k κ] [IsSepClosure k κ]
    {S : Scheme.{u}} [ConnectedSpace S]
    (c : S ⟶ Spec (.of k)) [GeometricallyConnected c] {Ω Ω' : Type u} [Field Ω] [Field Ω']
    [IsSepClosed Ω] [IsSepClosed Ω']
    (xi : Spec (.of Ω) ⟶ S) (A : FiniteEtale S) [IsConnected A]
    (y : (fiber xi).obj A) (x : Spec (.of Ω') ⟶ A.left) :
    let π₀ : π₁ᵉᵗ(xi) →ₜ* Gal(κ/k) := arithmeticFundamentalGroupHom k κ c xi
    ∀ (H : OpenSubgroup (ArithmeticThreeStepQuotient π₀.toMonoidHom.ker))
      [H.toSubgroup.Normal]
      (_ : arithmeticFirstKernel (arithmeticThreeStepProjection
        (P := π₁ᵉᵗ(xi)) (Γ := Gal(κ/k)) π₀).toMonoidHom.ker ≤ H.toSubgroup)
      (_ : MulAction.stabilizer π₁ᵉᵗ(xi) y =
        (threeStepCoverPreimage (P := π₁ᵉᵗ(xi)) (Γ := Gal(κ/k)) π₀ H).toSubgroup),
    let πn : π₁ᵉᵗ(x ≫ A.hom) →ₜ* Gal(κ/k) :=
      arithmeticFundamentalGroupHom k κ c (x ≫ A.hom)
    ∃ s : fiber (x ≫ A.hom) ≅ fiber xi,
      (∀ g : π₁ᵉᵗ(x ≫ A.hom), π₀ (continuousConjAut s g) = πn g) ∧
      ∃ β : ArithmeticThreeStepQuotient πn.toMonoidHom.ker ≃ₜ*
          ArithmeticThreeStepQuotient π₀.toMonoidHom.ker,
        (∀ g : π₁ᵉᵗ(x ≫ A.hom), β (arithmeticThreeStepMk πn.toMonoidHom.ker g) =
          arithmeticThreeStepMk π₀.toMonoidHom.ker (continuousConjAut s g)) ∧
        (∀ g : ArithmeticThreeStepQuotient πn.toMonoidHom.ker,
          arithmeticThreeStepProjection (P := π₁ᵉᵗ(xi)) (Γ := Gal(κ/k)) π₀ (β g) =
            arithmeticThreeStepProjection (P := π₁ᵉᵗ(x ≫ A.hom)) (Γ := Gal(κ/k)) πn g) ∧
        let Hn := preimageOpenSubgroup (ContinuousMonoidHom.toContinuousMonoidHom β) H
        Hn.toSubgroup.Normal ∧
        arithmeticFirstKernel (arithmeticThreeStepProjection
          (P := π₁ᵉᵗ(x ≫ A.hom)) (Γ := Gal(κ/k)) πn).toMonoidHom.ker ≤
          Hn.toSubgroup ∧
        ∃ e : π₁ᵉᵗ(x) ≃ₜ* threeStepCoverPreimage
            (P := π₁ᵉᵗ(x ≫ A.hom)) (Γ := Gal(κ/k)) πn Hn,
          ∀ g : π₁ᵉᵗ(x), (e g : π₁ᵉᵗ(x ≫ A.hom)) = fundamentalGroupHom A.hom x g := by
  intro π₀ H hNormal hfirst hy πn
  have : Algebra.IsSeparable k κ := IsSepClosure.separable
  have : Algebra.IsIntegral k κ := ⟨Algebra.IsSeparable.isIntegral k⟩
  have : T2Space Gal(κ/k) := krullTopology_t2 (K := k) (L := κ)
  let N : Subgroup π₁ᵉᵗ(xi) := (threeStepCoverPreimage π₀ H).toSubgroup
  obtain ⟨t, en, hen⟩ := exists_cover_repointing_subgroup_equiv xi A y N hy x
  obtain ⟨s, hb⟩ := AnabelianGeometry.ArithmeticIsomorphisms.exists_arithmetic_preserving_fiberIso
    k κ c (x ≫ A.hom) xi
  let b : π₁ᵉᵗ(x ≫ A.hom) ≃ₜ* π₁ᵉᵗ(xi) := continuousConjAut s
  let z : π₁ᵉᵗ(xi) := Aut.of (t.symm ≪≫ s)
  have hconj (g : π₁ᵉᵗ(x ≫ A.hom)) :
      b g = MulAut.conj z (continuousConjAut t g) :=
    continuousConjAut_eq_conj t s g
  have hNNormal : N.Normal := hNormal.comap (arithmeticThreeStepMk π₀.ker).toMonoidHom
  have hNormalConj (g : π₁ᵉᵗ(xi)) : MulAut.conj z g ∈ N ↔ g ∈ N := by
    constructor
    · intro h
      have hr := hNNormal.conj_mem' (MulAut.conj z g) h z
      simpa only [MulAut.conj_apply, mul_assoc, inv_mul_cancel_left, inv_mul_cancel,
        mul_one] using hr
    · intro h
      exact hNNormal.conj_mem g h z
  have hComap : N.comap b.toMulEquiv.toMonoidHom =
      N.comap (continuousConjAut t).toMulEquiv.toMonoidHom := by
    ext g
    change b g ∈ N ↔ continuousConjAut t g ∈ N
    rw [hconj]
    exact hNormalConj _
  let e : π₁ᵉᵗ(x) ≃ₜ* N.comap b.toMulEquiv.toMonoidHom :=
    en.trans (subgroupEquivOfMem (ContinuousMulEquiv.refl _) _ _ fun g => by
      change g ∈ N.comap (continuousConjAut t).toMulEquiv.toMonoidHom ↔
        g ∈ N.comap b.toMulEquiv.toMonoidHom
      rw [hComap])
  have he (g : π₁ᵉᵗ(x)) : (e g : π₁ᵉᵗ(x ≫ A.hom)) = fundamentalGroupHom A.hom x g :=
    hen g
  let β : ArithmeticThreeStepQuotient πn.toMonoidHom.ker ≃ₜ*
      ArithmeticThreeStepQuotient π₀.toMonoidHom.ker := arithmeticThreeStepCongr πn π₀ b hb
  have hβ (g : ArithmeticThreeStepQuotient πn.toMonoidHom.ker) :
      arithmeticThreeStepProjection π₀ (β g) =
      arithmeticThreeStepProjection πn g := arithmeticThreeStepCongr_over_base πn π₀ b hb g
  let Hn := preimageOpenSubgroup (ContinuousMonoidHom.toContinuousMonoidHom β) H
  have hfirstn : arithmeticFirstKernel (arithmeticThreeStepProjection πn).toMonoidHom.ker ≤
      Hn.toSubgroup := by
    have hβsymm (g : ArithmeticThreeStepQuotient π₀.toMonoidHom.ker) :
        arithmeticThreeStepProjection πn (β.symm g) =
        arithmeticThreeStepProjection π₀ g := by
      exact (hβ (β.symm g)).symm.trans
        (congrArg (arithmeticThreeStepProjection π₀) (β.apply_symm_apply g))
    exact transportThreeStepCover_first π₀ πn β.symm hβsymm H hfirst
  let Nn : Subgroup π₁ᵉᵗ(x ≫ A.hom) := N.comap b.toMulEquiv.toMonoidHom
  have hNn : (threeStepCoverPreimage πn Hn).toSubgroup = Nn :=
    threeStepCoverPreimage_arithmeticThreeStepCongr πn π₀ b hb H
  refine ⟨s, hb, β, arithmeticThreeStepCongr_apply_mk πn π₀ b hb,
    hβ, ?_, hfirstn, ?_⟩
  · exact (inferInstance : H.toSubgroup.Normal).comap β.toMulEquiv.toMonoidHom
  · change ∃ e : π₁ᵉᵗ(x) ≃ₜ* (threeStepCoverPreimage πn Hn).toSubgroup,
      ∀ g : π₁ᵉᵗ(x), (e g : π₁ᵉᵗ(x ≫ A.hom)) = fundamentalGroupHom A.hom x g
    rw [hNn]
    exact ⟨e, he⟩

end AlgebraicGeometry.FiniteEtale
