/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.NormalLocalArithmeticDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.NormalLocalArithmeticInertiaKernel
public import Nyll.ProCGroups.Abelian.ArithmeticMetabelianMixedQuotient

/-! # The rational cusp normalizer in the full arithmetic metabelian group -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.FiniteEtale SchemeTheory
open ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Inertia

attribute [local instance] normalizationCommAlgGaloisAction

/-- A geometric subgroup obtained by restriction to a normal subgroup is
preserved by the original arithmetic conjugation. -/
theorem map_conjNormal_eq_comap_of_mem_normalizer
    {P : Type*} [Group P] (D : Subgroup P) [D.Normal] (I : Subgroup P) {a : P}
    (ha : a ∈ Subgroup.normalizer I.carrier) :
    (I.comap D.subtype).map (MulAut.conjNormal a).toMonoidHom = I.comap D.subtype := by
  ext x
  change x ∈ (I.comap D.subtype).map (MulAut.conjNormal a).toMonoidHom ↔ (x : P) ∈ I
  rw [Subgroup.mem_map_equiv]
  obtain ⟨y, rfl⟩ := (MulAut.conjNormal a (H := D)).surjective x
  rw [MulEquiv.symm_apply_apply]
  change (y : P) ∈ I ↔ (a * (y : P) * a⁻¹) ∈ I
  exact (Subgroup.mem_set_normalizer_iff.mp ha) (y : P)

/-- If one representative of an arithmetic label normalizes inertia,
every representative of that label preserves its geometric conjugacy
class. The geometric conjugator is the quotient of the representatives. -/
theorem map_conjNormal_eq_conjugate_of_same_label
    {P Γ : Type*} [Group P] [Group Γ] (p : P →* Γ) (I : Subgroup p.ker)
    {a b : P} (hab : p a = p b)
    (hb : I.map (MulAut.conjNormal b).toMonoidHom = I) :
    ∃ c : p.ker, I.map (MulAut.conjNormal a).toMonoidHom = I.map (MulAut.conj c).toMonoidHom := by
  let c : p.ker := ⟨a * b⁻¹, by
    change p (a * b⁻¹) = 1
    rw [map_mul, map_inv, hab, mul_inv_cancel]⟩
  refine ⟨c, ?_⟩
  have h : (MulAut.conjNormal a : MulAut p.ker).toMonoidHom =
      (MulAut.conj c).toMonoidHom.comp (MulAut.conjNormal b).toMonoidHom := by
    apply MonoidHom.ext
    intro y
    apply Subtype.ext
    change a * (y : P) * a⁻¹ = (a * b⁻¹) * (b * (y : P) * b⁻¹) * (a * b⁻¹)⁻¹
    group
  rw [h, ← Subgroup.map_map, hb]

/-- The full geometric metabelian image of inertia at a rational
normalization cusp is preserved by an arithmetic representative of
every prescribed original Galois label. -/
theorem rationalCusp_metabelian_normalizer_full_image
    (k A F κ Ω : Type)
    [Field k] [CommRing A] [IsLocalRing A] [IsIntegrallyClosed A]
    [Field F] [Field κ] [Field Ω]
    [Algebra k A] [Algebra k F] [Algebra k κ] [Algebra k Ω]
    [Algebra A F] [IsFractionRing A F]
    [Algebra F Ω] [Algebra A Ω] [Algebra κ Ω]
    [IsScalarTower A F Ω] [IsScalarTower k A Ω]
    [IsScalarTower k F Ω] [IsScalarTower k κ Ω]
    [IsGalois F Ω] [IsAlgClosed κ] [IsAlgClosure k κ]
    [IsSepClosure k κ] [IsSepClosure F Ω] [IsSepClosed Ω]
    (Q : Ideal (normalizationCommAlgCat A Ω)) [Q.IsMaximal]
    (r : A →ₐ[k] k) (hr : RingHom.ker r.toRingHom = IsLocalRing.maximalIdeal A)
    {X : Scheme} [IsIntegral X]
    (f : X ⟶ Spec (.of k)) (j : Spec (.of F) ⟶ X)
    (hbase : (ξ F Ω ≫ j) ≫ f = ξ k Ω) :
    let q := fieldSourceAbsoluteGaloisHom F Ω j
    let I := (Q.inertia Gal(Ω/F)).map q.toMonoidHom
    let π := arithmeticFundamentalGroupHom k κ f (ξ F Ω ≫ j)
    let m := arithmeticMetabelianMk π.toMonoidHom.ker
    let πₘ := arithmeticMetabelianProjection π
    let Iₘ := I.map m.toMonoidHom
    let J := Iₘ.comap πₘ.toMonoidHom.ker.subtype
    J.map πₘ.toMonoidHom.ker.subtype = Iₘ ∧
      ∀ τ : Gal(κ/k), ∃ γ : ArithmeticMetabelianQuotient π.toMonoidHom.ker,
        πₘ γ = τ ∧ J.map (MulAut.conjNormal γ).toMonoidHom = J := by
  intro q I π m πₘ Iₘ J
  have hData := normalLocal_arithmetic_quotient_decomposition_inf_ker_eq_inertia
    k A F κ Ω Q r hr f j hbase m.toMonoidHom πₘ.toMonoidHom rfl
  have hIₘ : Iₘ ≤ πₘ.toMonoidHom.ker := by
    have hEq : ((m.toMonoidHom.comp q.toMonoidHom).comp
      (normalizationDecompositionInclusion A F Ω Q)).range ⊓ πₘ.toMonoidHom.ker = Iₘ := by
      change _ = ((Q.inertia Gal(Ω/F)).map q.toMonoidHom).map m.toMonoidHom
      rw [Subgroup.map_map]
      exact hData
    rw [← hEq]
    exact inf_le_right
  refine ⟨?_, ?_⟩
  · change (Iₘ.comap πₘ.toMonoidHom.ker.subtype).map πₘ.toMonoidHom.ker.subtype = Iₘ
    rw [Subgroup.map_comap_eq, πₘ.toMonoidHom.ker.range_subtype, inf_eq_right.mpr hIₘ]
  · intro τ
    obtain ⟨_, hNorm, hSurj⟩ :=
      normalLocal_arithmetic_decomposition_image_data k A F κ Ω Q r hr f j hbase
    obtain ⟨γ, hγ, hτ⟩ := hSurj τ
    refine ⟨m γ, hτ, ?_⟩
    exact map_conjNormal_eq_comap_of_mem_normalizer _ _
      (Subgroup.le_normalizer_map m.toMonoidHom ⟨γ, hNorm hγ, rfl⟩)

end EtaleFundamentalGroups.Inertia
