module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.RingTheory.Invariant.Profinite
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Topology.Algebra.MulAction


/-!
# Inertia images through a profinite invariant kernel

The finite invariant-kernel argument extends to a compact totally disconnected
kernel acting continuously on the discrete ring. The two substantial inputs
are the existing profinite prime-orbit theorem and the existing surjectivity
of the quotient stabilizer action. The ring and group maps remain literal.
-/

@[expose] public section

noncomputable section

open MulAction
open scoped Pointwise

namespace SchemeTheory

private theorem kernel_smulCommClass
    {R S G G' : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Group G] [Group G'] [MulSemiringAction G S] [MulSemiringAction G' R]
    (f : G →* G') (H : Subgroup G) (hH : H ≤ f.ker)
    (hf : ∀ g x, algebraMap R S (f g • x) = g • algebraMap R S x) :
    SMulCommClass H R S := by
  constructor
  intro h r s
  have hkill : f (h : G) = 1 := hH h.property
  have hfix : (h : G) • algebraMap R S r = algebraMap R S r :=
    (hf (h : G) r).symm.trans (by rw [hkill, one_smul])
  rw [Algebra.smul_def, H.smul_def, H.smul_def, Algebra.smul_def, smul_mul', hfix]

/-- A profinite invariant kernel corrects a quotient action without changing
its original base residues. Quotient rings and their one canonical scalar
action occur only in this separate proof scope. -/
private theorem exists_inertia_correction_of_profinite
    {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Group G] [MulSemiringAction G S]
    (H : Subgroup G) [SMulCommClass H R S] [Algebra.IsInvariant R S H]
    [TopologicalSpace H] [CompactSpace H] [TotallyDisconnectedSpace H]
    [IsTopologicalGroup H] [TopologicalSpace S] [DiscreteTopology S] [ContinuousSMul H S]
    (p : Ideal R) (q : Ideal S) [q.LiesOver p] [q.IsPrime]
    (g : stabilizer G q)
    (hg : ∀ x : R, (g : G) • algebraMap R S x - algebraMap R S x ∈ q) :
    ∃ h : H, (h : G)⁻¹ * (g : G) ∈ q.inertia G := by
  let res := Ideal.Quotient.stabilizerHom q (q.under ℤ) G g
  have linear (z : R ⧸ p) :
      res (algebraMap (R ⧸ p) (S ⧸ q) z) = algebraMap (R ⧸ p) (S ⧸ q) z := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.Quotient.algebraMap_mk_of_liesOver]
    exact Ideal.Quotient.eq.mpr (hg x)
  let action : (S ⧸ q) ≃ₐ[R ⧸ p] (S ⧸ q) :=
    AlgEquiv.ofCommutes res.toRingEquiv linear
  obtain ⟨u, hu⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := H) p q action
  let h : G := u.val
  have agrees (x : S) : (g : G) • x - h • x ∈ q :=
    Ideal.Quotient.eq.mp (congrArg (fun a : (S ⧸ q) ≃ₐ[R ⧸ p] (S ⧸ q) =>
      a (Ideal.Quotient.mk q x)) hu.symm)
  have stable : h • q = q := u.property
  refine ⟨u.val, fun x => ?_⟩
  have diff : (g : G) • x - h • x ∈ h • q := by rw [stable]; exact agrees x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, inv_smul_smul] at diff
  change (h⁻¹ * (g : G)) • x - x ∈ q
  rw [mul_smul]
  exact diff

section Maps

variable {R S G G' : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Group G] [Group G'] [MulSemiringAction G S] [MulSemiringAction G' R]
  (f : G →* G') (H : Subgroup G) [Algebra.IsInvariant R S H]
  [TopologicalSpace H] [CompactSpace H] [TotallyDisconnectedSpace H]
  [IsTopologicalGroup H] [TopologicalSpace S] [DiscreteTopology S] [ContinuousSMul H S]
  (p : Ideal R) (q : Ideal S) [q.LiesOver p] [q.IsPrime]

/-- A surjective equivariant group map with profinite invariant kernel
surjects on the stabilizers of the actual prime and its contraction. -/
theorem map_stabilizer_of_surjective_of_profinite
    (hf_surj : Function.Surjective f) (hf_ker : H ≤ f.ker)
    (hf : ∀ g x, algebraMap R S (f g • x) = g • algebraMap R S x) :
    (stabilizer G q).map f = stabilizer G' p := by
  have : SMulCommClass H R S := kernel_smulCommClass f H hf_ker hf
  have contraction (g : G) : (g • q).under R = f g • p := by
    ext r
    rw [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
      Ideal.mem_pointwise_smul_iff_inv_smul_mem, q.over_def p, Ideal.mem_under,
      ← map_inv, hf]
  ext y
  constructor
  · rintro ⟨g, stable, rfl⟩
    change f g • p = p
    exact (contraction g).symm.trans
      ((congrArg (fun I : Ideal S => I.under R) (show g • q = q from stable)).trans
        (q.over_def p).symm)
  · intro stable
    obtain ⟨g, rfl⟩ := hf_surj y
    have e := (contraction g).trans ((show f g • p = p from stable).trans (q.over_def p))
    obtain ⟨h, he⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
      (G := H) q (g • q) e.symm
    refine ⟨(h : G)⁻¹ * g, ?_, ?_⟩
    · change ((h : G)⁻¹ * g) • q = q
      rw [mul_smul, he]
      exact inv_smul_smul (h : G) q
    · rw [map_mul, map_inv, show f (h : G) = 1 from hf_ker h.property, inv_one, one_mul]

/-- The original finite invariant-kernel inertia-image theorem with a
profinite kernel. Every residue correction is supplied by the existing
profinite quotient-action surjectivity theorem; no image equality is assumed. -/
theorem map_inertia_of_surjective_of_profinite
    (hf_surj : Function.Surjective f) (hf_ker : H ≤ f.ker)
    (hf : ∀ g x, algebraMap R S (f g • x) = g • algebraMap R S x) :
    (q.inertia G).map f = p.inertia G' := by
  have : SMulCommClass H R S := kernel_smulCommClass f H hf_ker hf
  have compare (g : G) (x : R) :
      f g • x - x ∈ p ↔ g • algebraMap R S x - algebraMap R S x ∈ q := by
    rw [q.over_def p, Ideal.mem_under, map_sub, hf]
  ext y
  constructor
  · rintro ⟨g, inert, rfl⟩ x
    exact (compare g x).mpr (inert (algebraMap R S x))
  · intro inert
    have lift : y ∈ (stabilizer G q).map f := by
      rw [map_stabilizer_of_surjective_of_profinite f H p q hf_surj hf_ker hf]
      exact p.inertia_le_stabilizer inert
    obtain ⟨g, stable, rfl⟩ := lift
    obtain ⟨u, fixes⟩ := exists_inertia_correction_of_profinite H p q ⟨g, stable⟩
      (fun x => (compare g x).mp (inert x))
    refine ⟨(u : G)⁻¹ * g, fixes, ?_⟩
    rw [map_mul, map_inv, show f (u : G) = 1 from hf_ker u.property, inv_one, one_mul]

end Maps

end SchemeTheory
