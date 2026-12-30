/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.KernelRigidity
public import Nyll.ProCGroups.GroupTheory.OuterAutomorphismWitness
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Mathlib.Topology.Maps.Proper.Basic

/-! # Extending an isomorphism of center-free geometric kernels -/

public section

open ProCGroups

namespace AnabelianGeometry.ArithmeticIsomorphisms

private theorem eq_of_same_quotient_and_conjugation
    {E Q : Type*} [Group E] [Group Q] (q : E →* Q)
    (hcenter : Subgroup.center q.ker = ⊥) {a b : E} (hq : q a = q b)
    (hc : ∀ x : q.ker, a * (x : E) * a⁻¹ = b * (x : E) * b⁻¹) : a = b := by
  let d : q.ker := ⟨b⁻¹ * a, by
    change q (b⁻¹ * a) = 1
    rw [map_mul, map_inv, hq, inv_mul_cancel]⟩
  have hd : d ∈ Subgroup.center q.ker := by
    rw [Subgroup.mem_center_iff]
    intro x
    apply Subtype.ext
    change (x : E) * (b⁻¹ * a) = (b⁻¹ * a) * (x : E)
    calc
      _ = b⁻¹ * (b * (x : E) * b⁻¹) * a := by group
      _ = b⁻¹ * (a * (x : E) * a⁻¹) * a := congrArg (fun y : E => b⁻¹ * y * a) (hc x).symm
      _ = _ := by group
  have h₁ : d = 1 := Subgroup.mem_bot.mp (hcenter ▸ hd)
  have hdval : b⁻¹ * a = 1 := congrArg Subtype.val h₁
  exact (inv_mul_eq_one.mp hdval).symm

/-- An isomorphism of center-free kernels respecting the outer action
extends uniquely over the quotient. Compatibility is expressed by choosing,
for each element of the first group, a lift of its quotient label with the
specified conjugation action on the second kernel. The closed graph of these
identities gives continuity of the extension. -/
theorem existsUnique_overQuotientEquiv_of_centerFree_kernels
    {G H Q : Type*} [Group G] [Group H] [Group Q]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Q]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    [CompactSpace G] [CompactSpace H] [T2Space H] [T2Space Q]
    (p : G →ₜ* Q) (q : H →ₜ* Q) (hp : Function.Surjective p)
    (hg : Subgroup.center p.toMonoidHom.ker = ⊥) (hh : Subgroup.center q.toMonoidHom.ker = ⊥)
    (e : p.toMonoidHom.ker ≃ₜ* q.toMonoidHom.ker)
    (ho : ∀ g : G, ∃ h : H, q h = p g ∧
      ∀ x : p.toMonoidHom.ker,
        (e (MulAut.conjNormal g x) : H) = h * (e x : H) * h⁻¹) :
    ∃! E : OverQuotientEquiv p.toMonoidHom q.toMonoidHom,
      ∀ x : p.toMonoidHom.ker, E.val x = (e x : H) := by
  classical
  let rel (g : G) (h : H) : Prop :=
    q h = p g ∧ ∀ x : p.toMonoidHom.ker,
      (e (MulAut.conjNormal g x) : H) = h * (e x : H) * h⁻¹
  have hrel : ∀ g, ∃ h, rel g h := ho
  choose f hf using hrel
  have unique (g : G) (a b : H) (ha : rel g a) (hb : rel g b) : a = b := by
    apply eq_of_same_quotient_and_conjugation q.toMonoidHom hh (ha.1.trans hb.1.symm)
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact (ha.2 x).symm.trans (hb.2 x)
  have hf₁ : f 1 = 1 := by
    apply unique 1 (f 1) 1 (hf 1)
    refine ⟨(q.map_one).trans p.map_one.symm, fun x => ?_⟩
    have hx : MulAut.conjNormal (1 : G) x = x := by
      apply Subtype.ext
      change (1 : G) * (x : G) * 1⁻¹ = (x : G)
      rw [one_mul, inv_one, mul_one]
    rw [hx, one_mul, inv_one, mul_one]
  have hfmul (g g' : G) : f (g * g') = f g * f g' := by
    apply unique (g * g') (f (g * g')) (f g * f g') (hf _)
    refine ⟨by rw [map_mul, (hf g).1, (hf g').1, map_mul], fun x => ?_⟩
    have hx : MulAut.conjNormal (g * g') x = MulAut.conjNormal g (MulAut.conjNormal g' x) := by
      apply Subtype.ext
      change g * g' * (x : G) * (g * g')⁻¹ = g * (g' * (x : G) * g'⁻¹) * g⁻¹
      group
    rw [hx, (hf g).2, (hf g').2]
    group
  have hker (x : p.toMonoidHom.ker) : f x = (e x : H) := by
    apply unique x (f x) (e x) (hf x)
    refine ⟨(e x).property.trans x.property.symm, fun y => ?_⟩
    change (e (x * y * x⁻¹) : H) = (e x : H) * (e y : H) * (e x : H)⁻¹
    rw [map_mul, map_mul, map_inv]
    rfl
  let F : G →* H := { toFun := f, map_one' := hf₁, map_mul' := hfmul }
  have hi : Function.Injective F := by
    intro a b hab
    apply eq_of_same_quotient_and_conjugation p.toMonoidHom hg
    · exact (hf a).1.symm.trans ((congrArg q hab).trans (hf b).1)
    · intro x
      have hact := (hf a).2 x
      change f a = f b at hab
      rw [hab] at hact
      have heq := (Subtype.ext (hact.trans ((hf b).2 x).symm) :
        e (MulAut.conjNormal a x) = e (MulAut.conjNormal b x))
      exact congrArg Subtype.val (e.injective heq)
  have hs : Function.Surjective F := by
    intro h
    obtain ⟨g, hglabel⟩ := hp (q h)
    let y : q.toMonoidHom.ker := ⟨h * (f g)⁻¹, by
      change q (h * (f g)⁻¹) = 1
      rw [map_mul, map_inv, (hf g).1, hglabel, mul_inv_cancel]⟩
    obtain ⟨x, hx⟩ := e.surjective y
    refine ⟨(x : G) * g, ?_⟩
    change f ((x : G) * g) = h
    rw [hfmul, hker, hx]
    change h * (f g)⁻¹ * f g = h
    rw [inv_mul_cancel_right]
  have hclosed : IsClosed (Function.graph f) := by
    have hgraph : Function.graph f =
        {w : G × H | q w.2 = p w.1} ∩
          ⋂ x : p.toMonoidHom.ker,
            {w : G × H | (e (MulAut.conjNormal w.1 x) : H) = w.2 * (e x : H) * w.2⁻¹} := by
      ext w
      simp only [Function.graph, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      change f w.1 = w.2 ↔ rel w.1 w.2
      exact ⟨fun h => h ▸ hf w.1, fun h => unique w.1 _ _ (hf w.1) h⟩
    rw [hgraph]
    refine (isClosed_eq (q.continuous.comp continuous_snd)
      (p.continuous.comp continuous_fst)).inter (isClosed_iInter fun x => ?_)
    have hc : Continuous (fun g : G => MulAut.conjNormal g x) := by
      apply Continuous.subtype_mk
      change Continuous (fun g : G => g * (x : G) * g⁻¹)
      exact (continuous_id.mul continuous_const).mul continuous_inv
    exact isClosed_eq (continuous_subtypeVal.comp (e.continuous.comp (hc.comp continuous_fst)))
      ((continuous_snd.mul continuous_const).mul continuous_snd.inv)
  let E := ContinuousMulEquiv.ofBijectiveCompactToT2 F
    (continuous_of_isClosed_graph hclosed) ⟨hi, hs⟩
  let A : OverQuotientEquiv p.toMonoidHom q.toMonoidHom := ⟨E, fun g => (hf g).1⟩
  refine ⟨A, hker, fun B hB => ?_⟩
  exact eq_of_agreeOnKernel B A hh (fun x => (hB x).trans (hker x).symm)

/-- Compatibility in the actual outer automorphism quotient suffices
to extend the given geometric isomorphism to the arithmetic groups. -/
theorem existsUnique_overQuotientEquiv_of_equal_outer_actions
    {G H Q : Type*} [Group G] [Group H] [Group Q]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Q]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    [CompactSpace G] [CompactSpace H] [T2Space H] [T2Space Q]
    (p : G →ₜ* Q) (q : H →ₜ* Q) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hg : Subgroup.center p.toMonoidHom.ker = ⊥) (hh : Subgroup.center q.toMonoidHom.ker = ⊥)
    (e : p.toMonoidHom.ker ≃ₜ* q.toMonoidHom.ker)
    (ho : ∀ (g : G) (h : H), q h = p g →
      MulAut.toOuter _ (e.toMulEquiv.symm.trans ((MulAut.conjNormal g).trans e.toMulEquiv)) =
        MulAut.toOuter _ (MulAut.conjNormal h : MulAut q.toMonoidHom.ker)) :
    ∃! E : OverQuotientEquiv p.toMonoidHom q.toMonoidHom,
      ∀ x : p.toMonoidHom.ker, E.val x = (e x : H) := by
  apply existsUnique_overQuotientEquiv_of_centerFree_kernels p q hp hg hh e
  intro g
  obtain ⟨h, hhq⟩ := hq (p g)
  let a := e.toMulEquiv.symm.trans ((MulAut.conjNormal g).trans e.toMulEquiv)
  let b : MulAut q.toMonoidHom.ker := MulAut.conjNormal h
  have he := ho g h hhq
  change (a : MulAut.Outer q.toMonoidHom.ker) = (b : MulAut.Outer q.toMonoidHom.ker) at he
  rw [QuotientGroup.eq_iff_div_mem] at he
  obtain ⟨c, hc⟩ := he
  have hconj : a = MulAut.conj c * b := by
    rw [hc, div_eq_mul_inv]
    group
  refine ⟨(c : H) * h, ?_, fun x => ?_⟩
  · rw [map_mul, show q c = 1 from c.property, one_mul, hhq]
  · have ha : a (e x) = e (MulAut.conjNormal g x) := by
      change e (MulAut.conjNormal g (e.symm (e x))) = _
      rw [e.symm_apply_apply]
    have heval : (a (e x) : H) = (c : H) * (h * (e x : H) * h⁻¹) * (c : H)⁻¹ :=
      congrArg (fun d : MulAut q.toMonoidHom.ker => (d (e x) : H)) hconj
    exact ((congrArg Subtype.val ha).symm.trans heval).trans (by group)

end AnabelianGeometry.ArithmeticIsomorphisms
