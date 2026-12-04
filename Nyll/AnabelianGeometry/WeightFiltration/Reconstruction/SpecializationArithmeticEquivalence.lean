/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.CenterFreeExtension
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SpecializationKernelFormula

/-! # Arithmetic comparison from equivariant geometric specialization -/

public section

open ProCGroups ProCGroups.Abelian ProCGroups.ProC
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

variable {G H Q Δ : Type*} [Group G] [Group H] [Group Q] [Group Δ]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Q] [TopologicalSpace Δ]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup Δ]
  [CompactSpace G] [CompactSpace H] [CompactSpace Δ] [T2Space G] [T2Space H] [T2Space Q]
  [T2Space Δ] [TotallyDisconnectedSpace Δ]

/-- Decomposition lifts can be chosen independently over each residue Galois
label. Equivariance of the two geometric specializations for these lifts
implies a unique arithmetic isomorphism extending the geometric comparison. -/
theorem existsUnique_arithmeticEquiv_of_specialization
    (p : G →ₜ* Q) (q : H →ₜ* Q) (hp : Function.Surjective p)
    (hg : Subgroup.center p.toMonoidHom.ker = ⊥) (hh : Subgroup.center q.toMonoidHom.ker = ⊥)
    (s : Δ →ₜ* p.toMonoidHom.ker) (t : Δ →ₜ* q.toMonoidHom.ker)
    (hs : Function.Surjective s) (ht : Function.Surjective t)
    (hker : (TopologicalAbelianization.map s).toMonoidHom.ker =
      (TopologicalAbelianization.map t).toMonoidHom.ker)
    (hsource : ∀ U : OpenNormalSubgroup Δ,
      (TopologicalAbelianization.map s).toMonoidHom.ker ≤
        (TopologicalAbelianization.map U.quotientProj).toMonoidHom.ker →
      s.toMonoidHom.ker ≤ (U : Subgroup Δ))
    (htarget : ∀ U : OpenNormalSubgroup Δ,
      (TopologicalAbelianization.map t).toMonoidHom.ker ≤
        (TopologicalAbelianization.map U.quotientProj).toMonoidHom.ker →
      t.toMonoidHom.ker ≤ (U : Subgroup Δ))
    (hlifts : ∀ y : Q, ∃ (a : G) (b : H) (d : MulAut Δ), p a = y ∧ q b = y ∧
      (∀ x, s (d x) = MulAut.conjNormal a (s x)) ∧ (∀ x, t (d x) = MulAut.conjNormal b (t x))) :
    ∃! E : OverQuotientEquiv p.toMonoidHom q.toMonoidHom,
      ∀ x : Δ, E.val (s x : G) = (t x : H) := by
  obtain ⟨e, he, _⟩ := existsUnique_specializationEquiv_of_eq_abelianization_kernel
    s t hs ht hker hsource htarget
  have heval (x : Δ) : e (s x) = t x := DFunLike.congr_fun he x
  have hout (g : G) : ∃ h : H, q h = p g ∧ ∀ x : p.toMonoidHom.ker,
      (e (MulAut.conjNormal g x) : H) = h * (e x : H) * h⁻¹ := by
    obtain ⟨a, b, d, hpa, hqb, hsa, htb⟩ := hlifts (p g)
    let k : p.toMonoidHom.ker := ⟨g * a⁻¹, by
      change p (g * a⁻¹) = 1
      rw [map_mul, map_inv, hpa, mul_inv_cancel]⟩
    have hka : (k : G) * a = g := by
      change g * a⁻¹ * a = g
      rw [inv_mul_cancel_right]
    refine ⟨(e k : H) * b, ?_, fun x => ?_⟩
    · rw [map_mul, show q (e k : H) = 1 from (e k).property, one_mul, hqb]
    · obtain ⟨z, rfl⟩ := hs x
      have hconj : MulAut.conjNormal g (s z) = k * s (d z) * k⁻¹ := by
        apply Subtype.ext
        rw [hsa z, ← hka]
        change ((k : G) * a) * (s z : G) * ((k : G) * a)⁻¹ =
          (k : G) * (a * (s z : G) * a⁻¹) * (k : G)⁻¹
        group
      rw [hconj, map_mul, map_mul, map_inv, heval, heval, htb]
      change (e k : H) * (b * (t z : H) * b⁻¹) * (e k : H)⁻¹ =
        ((e k : H) * b) * (t z : H) * ((e k : H) * b)⁻¹
      group
  obtain ⟨E, hE, huniq⟩ := existsUnique_overQuotientEquiv_of_centerFree_kernels p q hp hg hh e hout
  refine ⟨E, fun x => (hE (s x)).trans (congrArg Subtype.val (heval x)), ?_⟩
  intro E' hE'
  apply huniq
  intro x
  obtain ⟨z, rfl⟩ := hs x
  exact (hE' z).trans (congrArg Subtype.val (heval z)).symm

end AnabelianGeometry.WeightFiltration
