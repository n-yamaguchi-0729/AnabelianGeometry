/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SpecializationGeneratorOuterAction
public import Mathlib.Tactic.Group

/-! # Arithmetic specialization from the chosen Frobenius actions -/

@[expose] public section

noncomputable section

open AnabelianGeometry.ArithmeticIsomorphisms ProCGroups.Generation

namespace AnabelianGeometry.WeightFiltration

private theorem residueConjugation_of_specializedLift
    {G H D D' B : Type*} [Group G] [Group H] [Group D] [Group D'] [Group B]
    (p : G →* B) (q : H →* B)
    (s : D →* p.ker) (t : D' →* q.ker) (hs : Function.Surjective s)
    (E : D ≃* D') (e : p.ker ≃* q.ker) (he : ∀ x, e (s x) = t (E x))
    (a : G) (b : H)
    (d : MulAut D) (d' : MulAut D') (c : D')
    (hd : ∀ x, E (d x) = c * d' (E x) * c⁻¹)
    (h₁ : ∀ x, s (d x) = MulAut.conjNormal a (s x))
    (h₂ : ∀ y, t (d' y) = MulAut.conjNormal b (t y)) :
    ∃ b' : H, q b' = q b ∧
      ∀ x : p.ker, (e (MulAut.conjNormal a x) : H) = b' * (e x : H) * b'⁻¹ := by
  let b' := (t c : H) * b
  have hb' : q b' = q b := by
    change q ((t c : H) * b) = q b
    rw [map_mul, show q (t c : H) = 1 from (t c).property, one_mul]
  have hF (x : p.ker) : (e (MulAut.conjNormal a x) : H) = b' * (e x : H) * b'⁻¹ := by
    obtain ⟨z, rfl⟩ := hs x
    calc
      (e (MulAut.conjNormal a (s z)) : H) = (t (E (d z)) : H) :=
        congrArg Subtype.val ((congrArg e (h₁ z).symm).trans (he (d z)))
      _ = (t c : H) * (b * (t (E z) : H) * b⁻¹) * (t c : H)⁻¹ := by
        have h := congrArg t (hd z)
        rw [map_mul, map_mul, map_inv, h₂] at h
        exact congrArg Subtype.val h
      _ = b' * (e (s z) : H) * b'⁻¹ := by
        rw [he]
        dsimp only [b']
        group
  exact ⟨b', hb', hF⟩

/-- The two geometric specializations and a comparison of the original
Frobenius actions give the arithmetic comparison over the actual residue field.
The inner difference of the original lifts is specialized along with them. -/
theorem existsUnique_residueArithmeticEquiv_of_specializedGenerator
    {G H D D' B : Type*} [Group G] [Group H] [Group D] [Group D'] [Group B]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [CompactSpace G] [CompactSpace H] [T2Space H]
    [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]
    (p : G →ₜ* B) (q : H →ₜ* B) (hp : Function.Surjective p)
    (σ : B) (hσ : TopologicallyGenerates ({σ} : Set B))
    (hg : Subgroup.center p.ker = ⊥) (hh : Subgroup.center q.ker = ⊥)
    (s : D →* p.ker) (t : D' →* q.ker) (hs : Function.Surjective s)
    (E : D ≃* D') (e : p.ker ≃ₜ* q.ker) (he : ∀ x, e (s x) = t (E x))
    (a : G) (b : H)
    (ha : p a = σ) (hb : q b = σ)
    (d : MulAut D) (d' : MulAut D') (c : D')
    (hd : ∀ x, E (d x) = c * d' (E x) * c⁻¹)
    (h₁ : ∀ x, s (d x) = MulAut.conjNormal a (s x))
    (h₂ : ∀ y, t (d' y) = MulAut.conjNormal b (t y)) :
    ∃! R : OverQuotientEquiv p.toMonoidHom q.toMonoidHom,
      ∀ x : D, R.val (s x : G) = (t (E x) : H) := by
  obtain ⟨b', hb', hF⟩ := residueConjugation_of_specializedLift p.toMonoidHom q.toMonoidHom
    s t hs E e.toMulEquiv he a b d d' c hd h₁ h₂
  have hOuter := exists_outerCompatible_lift_of_generator p q e σ hσ a b' ha (hb'.trans hb) hF
  obtain ⟨R, hR, hUniq⟩ :=
    existsUnique_overQuotientEquiv_of_centerFree_kernels p q hp hg hh e hOuter
  refine ⟨R, fun x => (hR (s x)).trans (congrArg Subtype.val (he x)), ?_⟩
  intro S hS
  apply hUniq
  intro x
  obtain ⟨z, rfl⟩ := hs x
  exact (hS z).trans (congrArg Subtype.val (he z)).symm

/-- Two lifts of the same original arithmetic label induce actions that
differ by a geometric inner conjugation after a marked comparison. -/
theorem exists_innerDifference_of_markedLiftConjugations
    {G H B D D' : Type*} [Group G] [Group H] [Group B] [Group D] [Group D']
    (p : G →* B) (q : H →* B) (Φ : G ≃* H) (hΦ : ∀ a, q (Φ a) = p a)
    (i : D ≃* p.ker) (j : D' ≃* q.ker) (E : D ≃* D')
    (hE : ∀ x : D, (j (E x) : H) = Φ (i x : G))
    (a : G) (b : H) (hLabel : p a = q b)
    (d : MulAut D) (d' : MulAut D')
    (hd : ∀ x, i (d x) = MulAut.conjNormal a (i x))
    (hd' : ∀ y, j (d' y) = MulAut.conjNormal b (j y)) :
    ∃ c : D', ∀ x, E (d x) = c * d' (E x) * c⁻¹ := by
  let z : q.ker := ⟨Φ a * b⁻¹, by
    change q (Φ a * b⁻¹) = 1
    rw [map_mul, map_inv, hΦ, hLabel, mul_inv_cancel]⟩
  let c := j.symm z
  have hc : (j c : H) = Φ a * b⁻¹ := congrArg Subtype.val (j.apply_symm_apply z)
  refine ⟨c, fun x => j.injective (Subtype.ext ?_)⟩
  have h₁ : (i (d x) : G) = a * (i x : G) * a⁻¹ := congrArg Subtype.val (hd x)
  have h₂ : (j (d' (E x)) : H) = b * (j (E x) : H) * b⁻¹ :=
    congrArg Subtype.val (hd' (E x))
  calc
    (j (E (d x)) : H) = Φ (i (d x) : G) := hE _
    _ = Φ a * (j (E x) : H) * (Φ a)⁻¹ := by rw [h₁, map_mul, map_mul, map_inv, hE]
    _ = (j (c * d' (E x) * c⁻¹) : H) := by
      rw [map_mul, map_mul, map_inv]
      change _ = (j c : H) * (j (d' (E x)) : H) * (j c : H)⁻¹
      rw [hc, h₂]
      group

/-- A marked arithmetic comparison and its geometric specialization
determine the residue arithmetic comparison once both specializations
intertwine the respective Frobenius actions. -/
theorem existsUnique_arithmeticSpecialization_of_markedComparison
    {G H K : Type*} [Group G] [Group H] [Group K]
    {G' H' Q : Type*} [Group G'] [Group H'] [Group Q]
    [TopologicalSpace G'] [TopologicalSpace H'] [TopologicalSpace Q]
    [IsTopologicalGroup G'] [IsTopologicalGroup H'] [IsTopologicalGroup Q]
    [CompactSpace G'] [CompactSpace H'] [T2Space H'] [T2Space Q]
    (p : G →* K) (q : H →* K) (p' : G' →ₜ* Q) (q' : H' →ₜ* Q)
    (hp' : Function.Surjective p') (hG' : Subgroup.center p'.ker = ⊥)
    (hH' : Subgroup.center q'.ker = ⊥)
    (Φ : G ≃* H) (hΦ : ∀ z, q (Φ z) = p z)
    {D E : Type*} [Group D] [Group E]
    (i : D ≃* p.ker) (j : E ≃* q.ker) (e : D ≃* E)
    (he : ∀ z : D, (j (e z) : H) = Φ (i z : G))
    (s : D →* p'.ker) (t : E →* q'.ker) (hs : Function.Surjective s)
    (e' : p'.ker ≃ₜ* q'.ker) (he' : ∀ z, e' (s z) = t (e z))
    (a : G) (b : H) (ha : p a = q b)
    (a' : G') (b' : H') (σ : Q) (hσ : TopologicallyGenerates ({σ} : Set Q))
    (ha' : p' a' = σ) (hb' : q' b' = σ)
    (d : MulAut D) (d' : MulAut E)
    (hi : ∀ z, i (d z) = MulAut.conjNormal a (i z))
    (hj : ∀ z, j (d' z) = MulAut.conjNormal b (j z))
    (hsAction : ∀ z, s (d z) = MulAut.conjNormal a' (s z))
    (htAction : ∀ z, t (d' z) = MulAut.conjNormal b' (t z)) :
    ∃! R : OverQuotientEquiv p'.toMonoidHom q'.toMonoidHom,
      ∀ z : D, R.val (s z : G') = (t (e z) : H') := by
  obtain ⟨c, hc⟩ := exists_innerDifference_of_markedLiftConjugations p q Φ hΦ i j e he a b ha
    d d' hi hj
  exact existsUnique_residueArithmeticEquiv_of_specializedGenerator
    p' q' hp' σ hσ hG' hH' s t hs e e' he' a' b' ha' hb' d d' c hc hsAction htAction

/-- A comparison over the original arithmetic labels specializes over any residue Galois group.
For each residue label one uses a common decomposition label and two compatible lifts. -/
theorem existsUnique_arithmeticSpecialization_of_decomposition
    {G H K G' H' Q D E : Type*}
    [Group G] [Group H] [Group K] [Group G'] [Group H'] [Group Q] [Group D] [Group E]
    [TopologicalSpace G'] [TopologicalSpace H'] [TopologicalSpace Q]
    [IsTopologicalGroup G'] [IsTopologicalGroup H']
    [CompactSpace G'] [CompactSpace H'] [T2Space H'] [T2Space Q]
    (p : G →* K) (q : H →* K) (p' : G' →ₜ* Q) (q' : H' →ₜ* Q)
    (hp' : Function.Surjective p') (hG' : Subgroup.center p'.ker = ⊥)
    (hH' : Subgroup.center q'.ker = ⊥)
    (Φ : G ≃* H) (hΦ : ∀ z, q (Φ z) = p z)
    (i : D ≃* p.ker) (j : E ≃* q.ker) (e : D ≃* E)
    (he : ∀ z : D, (j (e z) : H) = Φ (i z : G))
    (s : D →* p'.ker) (t : E →* q'.ker) (hs : Function.Surjective s)
    (e' : p'.ker ≃ₜ* q'.ker) (he' : ∀ z, e' (s z) = t (e z))
    (hlifts : ∀ σ : Q,
      ∃ (a : G) (b : H) (a' : G') (b' : H') (d : MulAut D) (d' : MulAut E),
        p a = q b ∧ p' a' = σ ∧ q' b' = σ ∧
        (∀ z, i (d z) = MulAut.conjNormal a (i z)) ∧
        (∀ z, j (d' z) = MulAut.conjNormal b (j z)) ∧
        (∀ z, s (d z) = MulAut.conjNormal a' (s z)) ∧
        (∀ z, t (d' z) = MulAut.conjNormal b' (t z))) :
    ∃! R : OverQuotientEquiv p'.toMonoidHom q'.toMonoidHom,
      ∀ z : D, R.val (s z : G') = (t (e z) : H') := by
  have hOuter (g : G') : ∃ h : H', q' h = p' g ∧
      ∀ x : p'.ker, (e' (MulAut.conjNormal g x) : H') = h * (e' x : H') * h⁻¹ := by
    obtain ⟨a, b, a', b', d, d', hab, ha', hb', hi, hj, hd, hd'⟩ := hlifts (p' g)
    obtain ⟨c, hc⟩ :=
      exists_innerDifference_of_markedLiftConjugations p q Φ hΦ i j e he a b hab d d' hi hj
    obtain ⟨v, hv, hAct⟩ :=
      residueConjugation_of_specializedLift p'.toMonoidHom q'.toMonoidHom
        s t hs e e'.toMulEquiv he' a' b' d d' c hc hd hd'
    let x : p'.ker := ⟨g * (a')⁻¹, by
      change p' (g * (a')⁻¹) = 1
      rw [map_mul, map_inv, ha', mul_inv_cancel]⟩
    have hx : (x : G') * a' = g := inv_mul_cancel_right g a'
    have hv' : q' v = q' b' := hv
    have hAct' (y : p'.ker) :
        (e' (MulAut.conjNormal a' y) : H') = v * (e' y : H') * v⁻¹ := hAct y
    refine ⟨(e' x : H') * v, ?_, fun y => ?_⟩
    · rw [map_mul, show q' (e' x : H') = 1 from (e' x).property, one_mul, hv', hb']
    · have hconj : MulAut.conjNormal g y = x * MulAut.conjNormal a' y * x⁻¹ := by
        apply Subtype.ext
        change g * (y : G') * g⁻¹ = (x : G') * (a' * (y : G') * (a')⁻¹) * (x : G')⁻¹
        rw [← hx]
        group
      rw [hconj, map_mul, map_mul, map_inv]
      change (e' x : H') * (e' (MulAut.conjNormal a' y) : H') * (e' x : H')⁻¹ = _
      rw [hAct']
      group
  obtain ⟨R, hR, huniq⟩ :=
    existsUnique_overQuotientEquiv_of_centerFree_kernels p' q' hp' hG' hH' e' hOuter
  refine ⟨R, fun z => (hR (s z)).trans (congrArg Subtype.val (he' z)), fun V hV => huniq V ?_⟩
  intro x
  obtain ⟨z, rfl⟩ := hs x
  exact (hV z).trans (congrArg Subtype.val (he' z)).symm

end AnabelianGeometry.WeightFiltration
