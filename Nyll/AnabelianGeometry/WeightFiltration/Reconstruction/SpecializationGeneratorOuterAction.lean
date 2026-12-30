/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.CenterFreeExtension
public import Nyll.ProCGroups.Generation.Basic

/-! # Outer compatibility from one topological generator -/

@[expose] public section

open AnabelianGeometry.ArithmeticIsomorphisms ProCGroups.Generation

namespace AnabelianGeometry.WeightFiltration

variable {G H Q : Type*} [Group G] [Group H] [Group Q]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Q]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup Q]
  [CompactSpace G] [CompactSpace H] [T2Space H] [T2Space Q]
  (p : G →ₜ* Q) (q : H →ₜ* Q) (e : p.ker ≃ₜ* q.ker)

private theorem conjNormal_mul_apply {P : Type*} [Group P] (D : Subgroup P) [D.Normal]
    (a b : P) (x : D) :
    MulAut.conjNormal (a * b) x = MulAut.conjNormal a (MulAut.conjNormal b x) := by
  apply Subtype.ext
  change a * b * (x : P) * (a * b)⁻¹ = a * (b * (x : P) * b⁻¹) * a⁻¹
  group

private theorem conjNormal_one_apply {P : Type*} [Group P] (D : Subgroup P) [D.Normal] (x : D) :
    MulAut.conjNormal (1 : P) x = x := by
  apply Subtype.ext
  change 1 * (x : P) * 1⁻¹ = (x : P)
  rw [one_mul, inv_one, mul_one]

/-- For a topologically cyclic residue Galois group, checking equivariance
for specified lifts of one generator gives equivariance of the outer actions. -/
theorem exists_outerCompatible_lift_of_generator
    (γ : Q) (hγ : TopologicallyGenerates ({γ} : Set Q))
    (a : G) (b : H) (ha : p a = γ) (hb : q b = γ)
    (he : ∀ x : p.ker, (e (MulAut.conjNormal a x) : H) = b * (e x : H) * b⁻¹) :
    ∀ g : G, ∃ h : H, q h = p g ∧
      ∀ x : p.ker, (e (MulAut.conjNormal g x) : H) = h * (e x : H) * h⁻¹ := by
  let S : Subgroup (G × H) :=
    { carrier := {w | q w.2 = p w.1 ∧ ∀ x : p.ker,
        (e (MulAut.conjNormal w.1 x) : H) = w.2 * (e x : H) * w.2⁻¹}
      one_mem' := by
        refine ⟨(q.map_one).trans p.map_one.symm, fun x => ?_⟩
        change (e (MulAut.conjNormal (1 : G) x) : H) = 1 * (e x : H) * 1⁻¹
        rw [conjNormal_one_apply p.ker, one_mul, inv_one, mul_one]
      mul_mem' := by
        rintro u v ⟨hu₁, hu₂⟩ ⟨hv₁, hv₂⟩
        refine ⟨by change q (u.2 * v.2) = p (u.1 * v.1); rw [map_mul, map_mul, hu₁, hv₁], ?_⟩
        intro x
        change (e (MulAut.conjNormal (u.1 * v.1) x) : H) =
          (u.2 * v.2) * (e x : H) * (u.2 * v.2)⁻¹
        rw [conjNormal_mul_apply p.ker, hu₂, hv₂]
        group
      inv_mem' := by
        rintro u ⟨hu₁, hu₂⟩
        refine ⟨by change q u.2⁻¹ = p u.1⁻¹; rw [map_inv, map_inv, hu₁], ?_⟩
        intro x
        have h := hu₂ (MulAut.conjNormal u.1⁻¹ x)
        rw [← conjNormal_mul_apply p.ker, mul_inv_cancel, conjNormal_one_apply p.ker] at h
        change (e (MulAut.conjNormal u.1⁻¹ x) : H) =
          u.2⁻¹ * (e x : H) * (u.2⁻¹)⁻¹
        rw [h]
        group }
  have hS : IsClosed (S : Set (G × H)) := by
    have hset : (S : Set (G × H)) = {w : G × H | q w.2 = p w.1} ∩ ⋂ x : p.ker,
        {w : G × H | (e (MulAut.conjNormal w.1 x) : H) = w.2 * (e x : H) * w.2⁻¹} := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      rfl
    rw [hset]
    exact (isClosed_eq (q.continuous.comp continuous_snd) (p.continuous.comp continuous_fst)).inter
      (isClosed_iInter fun x => by
        have hc : Continuous (fun w : G × H => MulAut.conjNormal w.1 x) := by
          apply Continuous.subtype_mk
          change Continuous (fun w : G × H => w.1 * (x : G) * w.1⁻¹)
          exact (continuous_fst.mul continuous_const).mul continuous_fst.inv
        exact isClosed_eq (continuous_subtypeVal.comp (e.continuous.comp hc))
          ((continuous_snd.mul continuous_const).mul continuous_snd.inv))
  let F := p.toMonoidHom.comp (MonoidHom.fst G H)
  let U := S.map F
  have hU : IsClosed (U : Set Q) := (hS.isCompact.image (p.continuous.comp continuous_fst)).isClosed
  have h_mem : γ ∈ U := ⟨(a, b), ⟨hb.trans ha.symm, he⟩, ha⟩
  have htop : (⊤ : Subgroup Q) ≤ U := by
    rw [← hγ]
    exact (Subgroup.closure ({γ} : Set Q)).topologicalClosure_minimal
      ((Subgroup.closure_le (K := U)).2 fun z hz => (Set.mem_singleton_iff.mp hz).symm ▸ h_mem) hU
  intro g
  obtain ⟨⟨a', b'⟩, ⟨hlabel, hact⟩, hπ⟩ := htop (show p g ∈ (⊤ : Subgroup Q) from trivial)
  let k : p.ker := ⟨g * a'⁻¹, by
    change p (g * a'⁻¹) = 1
    rw [map_mul, map_inv, show p a' = p g from hπ, mul_inv_cancel]⟩
  have hka : (k : G) * a' = g := inv_mul_cancel_right g a'
  refine ⟨(e k : H) * b', ?_, fun x => ?_⟩
  · rw [map_mul, show q (e k : H) = 1 from (e k).property, one_mul]
    exact hlabel.trans hπ
  · rw [← hka, conjNormal_mul_apply p.ker]
    change (e (k * MulAut.conjNormal a' x * k⁻¹) : H) = _
    rw [map_mul, map_mul, map_inv]
    change (e k : H) * (e (MulAut.conjNormal a' x) : H) * (e k : H)⁻¹ =
      ((e k : H) * b') * (e x : H) * ((e k : H) * b')⁻¹
    rw [hact]
    group

end AnabelianGeometry.WeightFiltration
