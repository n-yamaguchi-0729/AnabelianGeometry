/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.PeripheralArithmeticExtension
public import Nyll.ProCGroups.Abelian.PeripheralIAMarking

/-! # Arithmetic extension from two peripheral markings by one geometric group -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- Mark both geometric kernels by the same center-free peripheral group. An equivariant
abelian lift on that marked group extends uniquely over the arithmetic quotient. -/
theorem exists_overQuotientEquiv_of_marked_peripheral_abelian_lift
    {G H Q M : Type*} [Group G] [Group H] [Group Q] [Group M]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Q] [TopologicalSpace M]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup M]
    [CompactSpace G] [CompactSpace H] [T2Space H] [T2Space Q]
    (p : G →ₜ* Q) (q : H →ₜ* Q)
    (I : Subgroup p.toMonoidHom.ker) (J : Subgroup q.toMonoidHom.ker) (L : Subgroup M)
    (m : M ≃ₜ* p.toMonoidHom.ker) (n : M ≃ₜ* q.toMonoidHom.ker)
    (hm : L.map m.toMulEquiv.toMonoidHom = I) (hn : L.map n.toMulEquiv.toMonoidHom = J)
    (hp : ∀ z, ∃ a, p a = z ∧ I.map (MulAut.conjNormal a).toMonoidHom = I)
    (hq : ∀ z, ∃ b, q b = z ∧ J.map (MulAut.conjNormal b).toMonoidHom = J)
    (hM : Subgroup.center M = ⊥)
    (hIA : ∀ d : M ≃ₜ* M, L.map d.toMulEquiv.toMonoidHom = L →
      (∀ x, TopologicalAbelianization.mk _ (d x) = TopologicalAbelianization.mk _ x) →
      ∃ c : M, ∀ x, d x = c * x * c⁻¹)
    (v : TopologicalAbelianization p.toMonoidHom.ker ≃ₜ*
      TopologicalAbelianization q.toMonoidHom.ker)
    (hv : ∀ (a : G) (b : H), p a = q b → ∀ x : TopologicalAbelianization p.toMonoidHom.ker,
      v (TopologicalAbelianization.congr
        (Subgroup.conjNormalContinuousMulEquiv p.toMonoidHom.ker a) x) =
      TopologicalAbelianization.congr
        (Subgroup.conjNormalContinuousMulEquiv q.toMonoidHom.ker b) (v x))
    (hLift : ∃ f : M ≃ₜ* M, L.map f.toMulEquiv.toMonoidHom = L ∧
      ∀ x, TopologicalAbelianization.congr n (TopologicalAbelianization.congr f x) =
        v (TopologicalAbelianization.congr m x)) :
    ∃ e : p.toMonoidHom.ker ≃ₜ* q.toMonoidHom.ker,
      I.map e.toMulEquiv.toMonoidHom = J ∧ TopologicalAbelianization.congr e = v ∧
      ∃! E : OverQuotientEquiv p.toMonoidHom q.toMonoidHom,
        ∀ x : p.toMonoidHom.ker, E.val x = (e x : H) := by
  obtain ⟨f, hf, hfa⟩ := hLift
  let e := (m.symm.trans f).trans n
  have hm' : I.map m.symm.toMulEquiv.toMonoidHom = L :=
    (Subgroup.map_symm_eq_iff_map_eq L (e := m.toMulEquiv)).mpr hm
  have he : I.map e.toMulEquiv.toMonoidHom = J := by
    change I.map (n.toMulEquiv.toMonoidHom.comp
      (f.toMulEquiv.toMonoidHom.comp m.symm.toMulEquiv.toMonoidHom)) = _
    rw [← Subgroup.map_map, ← Subgroup.map_map, hm', hf, hn]
  have hv' : TopologicalAbelianization.congr e = v := by
    ext y
    obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk _ y
    obtain ⟨z, rfl⟩ := m.surjective x
    have h := hfa (TopologicalAbelianization.mk _ z)
    rw [TopologicalAbelianization.congr_apply_mk, TopologicalAbelianization.congr_apply_mk,
      TopologicalAbelianization.congr_apply_mk] at h
    rw [TopologicalAbelianization.congr_apply_mk]
    change TopologicalAbelianization.mk _ (n (f (m.symm (m z)))) = _
    rw [m.symm_apply_apply]
    exact h
  have hG : Subgroup.center p.toMonoidHom.ker = ⊥ := by
    rw [← Subgroup.map_center_eq m.toMulEquiv, hM, Subgroup.map_bot]
  have hH : Subgroup.center q.toMonoidHom.ker = ⊥ := by
    rw [← Subgroup.map_center_eq n.toMulEquiv, hM, Subgroup.map_bot]
  refine ⟨e, he, hv', existsUnique_overQuotientEquiv_of_peripheral_abelian_actions
    p q I J hp hq hG hH e he ?_ (exists_peripheralIA_conjugation_of_marking L J n hn hIA)⟩
  intro a b hab x
  have h := hv a b hab (TopologicalAbelianization.mk _ x)
  rw [← hv', TopologicalAbelianization.congr_apply_mk,
    TopologicalAbelianization.congr_apply_mk, TopologicalAbelianization.congr_apply_mk,
    TopologicalAbelianization.congr_apply_mk] at h
  exact h

end AnabelianGeometry.ArithmeticIsomorphisms
