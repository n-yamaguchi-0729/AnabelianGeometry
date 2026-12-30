/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.CenterFreeExtension
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization

/-! # Arithmetic extension from peripheral IA rigidity -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- An equivariant comparison in geometric abelian coordinates gives the
literal representative identity used in arithmetic extension. -/
theorem abelian_conjugacy_of_equivariant_coordinates
    {G H Q A B : Type*} [Group G] [Group H] [Group Q] [Group A] [Group B]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    (p : G →* Q) (q : H →* Q)
    (C : A ≃ₜ* TopologicalAbelianization p.ker) (D : B ≃ₜ* TopologicalAbelianization q.ker)
    (f : A ≃ₜ* B) (e : p.ker ≃ₜ* q.ker)
    (ρ : Q → A → A) (τ : Q → B → B)
    (hC : ∀ a z, C (ρ (p a) z) =
      TopologicalAbelianization.congr (Subgroup.conjNormalContinuousMulEquiv p.ker a) (C z))
    (hD : ∀ b z, D (τ (q b) z) =
      TopologicalAbelianization.congr (Subgroup.conjNormalContinuousMulEquiv q.ker b) (D z))
    (hf : ∀ γ z, f (ρ γ z) = τ γ (f z))
    (he : ∀ z, TopologicalAbelianization.congr e (C z) = D (f z)) :
    ∀ (a : G) (b : H), p a = q b → ∀ x : p.ker,
      TopologicalAbelianization.mk q.ker (e (MulAut.conjNormal a x)) =
        TopologicalAbelianization.mk q.ker (MulAut.conjNormal b (e x)) := by
  intro a b h x
  let V := Subgroup.conjNormalContinuousMulEquiv p.ker a
  let W := Subgroup.conjNormalContinuousMulEquiv q.ker b
  let i := TopologicalAbelianization.mk p.ker
  let j := TopologicalAbelianization.mk q.ker
  let E := TopologicalAbelianization.congr e
  obtain ⟨z, hz⟩ := C.surjective (i x)
  have hx : D (f z) = j (e x) :=
    (he z).symm.trans ((congrArg E hz).trans (TopologicalAbelianization.congr_apply_mk e x))
  change j (e (V x)) = j (W (e x))
  calc
    j (e (V x)) = E (i (V x)) := (TopologicalAbelianization.congr_apply_mk e (V x)).symm
    _ = E (TopologicalAbelianization.congr V (C z)) :=
      congrArg E ((TopologicalAbelianization.congr_apply_mk V x).symm.trans
        (congrArg (TopologicalAbelianization.congr V) hz.symm))
    _ = E (C (ρ (p a) z)) := congrArg E (hC a z).symm
    _ = D (f (ρ (p a) z)) := he _
    _ = D (τ (q b) (f z)) := by rw [hf, h]
    _ = TopologicalAbelianization.congr W (D (f z)) := hD b (f z)
    _ = TopologicalAbelianization.congr W (j (e x)) :=
      congrArg (TopologicalAbelianization.congr W) hx
    _ = j (W (e x)) := TopologicalAbelianization.congr_apply_mk W (e x)

/-- If the peripheral subgroup has a normalizing lift of every label, a
peripheral-preserving geometric equivalence respecting the abelianized
actions extends over the arithmetic projection, provided peripheral IA
automorphisms on the target are inner. -/
theorem existsUnique_overQuotientEquiv_of_peripheral_abelian_actions
    {G H Q : Type*} [Group G] [Group H] [Group Q]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Q]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    [CompactSpace G] [CompactSpace H] [T2Space H] [T2Space Q]
    (p : G →ₜ* Q) (q : H →ₜ* Q)
    (I : Subgroup p.toMonoidHom.ker) (J : Subgroup q.toMonoidHom.ker)
    (hp : ∀ z : Q, ∃ a : G, p a = z ∧ I.map (MulAut.conjNormal a).toMonoidHom = I)
    (hq : ∀ z : Q, ∃ b : H, q b = z ∧ J.map (MulAut.conjNormal b).toMonoidHom = J)
    (hG : Subgroup.center p.toMonoidHom.ker = ⊥) (hH : Subgroup.center q.toMonoidHom.ker = ⊥)
    (e : p.toMonoidHom.ker ≃ₜ* q.toMonoidHom.ker)
    (hE : I.map e.toMulEquiv.toMonoidHom = J)
    (hAb : ∀ (a : G) (b : H), p a = q b → ∀ x : p.toMonoidHom.ker,
      TopologicalAbelianization.mk q.toMonoidHom.ker (e (MulAut.conjNormal a x)) =
        TopologicalAbelianization.mk q.toMonoidHom.ker (MulAut.conjNormal b (e x)))
    (hIA : ∀ d : q.toMonoidHom.ker ≃ₜ* q.toMonoidHom.ker,
      J.map d.toMulEquiv.toMonoidHom = J →
      (∀ x : q.toMonoidHom.ker, TopologicalAbelianization.mk _ (d x) =
        TopologicalAbelianization.mk _ x) →
      ∃ c : q.toMonoidHom.ker, ∀ x, d x = c * x * c⁻¹) :
    ∃! E : OverQuotientEquiv p.toMonoidHom q.toMonoidHom,
      ∀ x : p.toMonoidHom.ker, E.val x = (e x : H) := by
  apply existsUnique_overQuotientEquiv_of_centerFree_kernels p q
    (fun z => ⟨(hp z).choose, (hp z).choose_spec.1⟩) hG hH e
  intro g
  obtain ⟨a, ha, haI⟩ := hp (p g)
  obtain ⟨b, hb, hbJ⟩ := hq (p g)
  let U := Subgroup.conjNormalContinuousMulEquiv p.toMonoidHom.ker a
  let V := Subgroup.conjNormalContinuousMulEquiv q.toMonoidHom.ker b
  let d := ((e.symm.trans U).trans e).trans V.symm
  have hE' : J.map e.symm.toMulEquiv.toMonoidHom = I :=
    (Subgroup.map_symm_eq_iff_map_eq I (e := e.toMulEquiv)).mpr hE
  have haU : I.map U.toMulEquiv.toMonoidHom = I := haI
  have hbV : J.map V.toMulEquiv.toMonoidHom = J := hbJ
  have hbV' : J.map V.symm.toMulEquiv.toMonoidHom = J :=
    (Subgroup.map_symm_eq_iff_map_eq J (e := V.toMulEquiv)).mpr hbV
  have hdJ : J.map d.toMulEquiv.toMonoidHom = J := by
    change J.map (V.symm.toMulEquiv.toMonoidHom.comp
      (e.toMulEquiv.toMonoidHom.comp
        (U.toMulEquiv.toMonoidHom.comp e.symm.toMulEquiv.toMonoidHom))) = J
    rw [← Subgroup.map_map, ← Subgroup.map_map, ← Subgroup.map_map, hE', haU, hE, hbV']
  have hdAb (y : q.toMonoidHom.ker) :
      TopologicalAbelianization.mk _ (d y) = TopologicalAbelianization.mk _ y := by
    obtain ⟨x, rfl⟩ := e.surjective y
    have h := congrArg (TopologicalAbelianization.congr V.symm) (hAb a b (ha.trans hb.symm) x)
    change TopologicalAbelianization.congr V.symm
      (TopologicalAbelianization.mk _ (e (U x))) =
      TopologicalAbelianization.congr V.symm (TopologicalAbelianization.mk _ (V (e x))) at h
    rw [TopologicalAbelianization.congr_apply_mk, TopologicalAbelianization.congr_apply_mk,
      V.symm_apply_apply] at h
    change TopologicalAbelianization.mk _ (V.symm (e (U (e.symm (e x))))) = _
    rw [e.symm_apply_apply]
    exact h
  obtain ⟨c, hc⟩ := hIA d hdJ hdAb
  have hConj (x : p.toMonoidHom.ker) :
      (e (MulAut.conjNormal a x) : H) = (b * c) * (e x : H) * (b * c)⁻¹ := by
    have h := hc (e x)
    change V.symm (e (U (e.symm (e x)))) = c * e x * c⁻¹ at h
    rw [e.symm_apply_apply] at h
    have h' := congrArg (fun z : q.toMonoidHom.ker => (V z : H)) h
    change (V (V.symm (e (U x))) : H) = b * ((c : H) * (e x : H) * (c : H)⁻¹) * b⁻¹ at h'
    rw [V.apply_symm_apply] at h'
    exact h'.trans (by group)
  let k : p.toMonoidHom.ker := ⟨g * a⁻¹, by
    change p (g * a⁻¹) = 1
    rw [map_mul, map_inv, ha, mul_inv_cancel]⟩
  refine ⟨(e k : H) * (b * c), ?_, fun x => ?_⟩
  · rw [map_mul, show q (e k : H) = 1 from (e k).property, one_mul,
      map_mul, show q (c : H) = 1 from c.property, mul_one, hb]
  · have h : MulAut.conjNormal g x = k * MulAut.conjNormal a x * k⁻¹ := by
      apply Subtype.ext
      change g * (x : G) * g⁻¹ = (g * a⁻¹) * (a * (x : G) * a⁻¹) * (g * a⁻¹)⁻¹
      group
    rw [h, map_mul, map_mul, map_inv]
    change (e k : H) * (e (MulAut.conjNormal a x) : H) * (e k : H)⁻¹ = _
    rw [hConj]
    group

end AnabelianGeometry.ArithmeticIsomorphisms
