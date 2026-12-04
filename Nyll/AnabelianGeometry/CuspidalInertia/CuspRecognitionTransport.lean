/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.CyclotomicTypeTransport
public import Nyll.AnabelianGeometry.CuspidalInertia.PrimitiveInertiaImageComparison
public import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! # Functoriality of the inertia groups recognized by Proposition 5.4 -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC
open scoped Pointwise

namespace AnabelianGeometry.CuspidalInertia

universe u

variable {k κ : Type*} [Field k] [Field κ] [Algebra k κ]
  [TopologicalSpace Gal(κ/k)]
  {E₁ E₂ : Type u} [Group E₁] [Group E₂]
  [TopologicalSpace E₁] [IsTopologicalGroup E₁] [T2Space E₁]
  [TopologicalSpace E₂] [IsTopologicalGroup E₂] [T2Space E₂]
  (p : ℕ) [Fact p.Prime] (q₁ : E₁ →ₜ* Gal(κ/k)) (q₂ : E₂ →ₜ* Gal(κ/k))
  [CompactSpace q₁.toMonoidHom.ker] [TotallyDisconnectedSpace q₁.toMonoidHom.ker]
  [CompactSpace q₂.toMonoidHom.ker] [TotallyDisconnectedSpace q₂.toMonoidHom.ker]

/-- The kernel map of an arithmetic isomorphism preserves all three
intrinsic properties used in the cusp recognition criterion. -/
theorem map_recognizedCusp
    (hP₁ : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) q₁.toMonoidHom.ker)
    (hP₂ : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) q₂.toMonoidHom.ker)
    (φ : E₁ ≃ₜ* E₂) (hφ : ∀ γ, q₂ (φ γ) = q₁ γ)
    (I : ClosedSubgroup q₁.toMonoidHom.ker)
    (hgen : ∃ z : q₁.toMonoidHom.ker, z ≠ 1 ∧
      (Subgroup.zpowers z).topologicalClosure = I.toSubgroup)
    (hcyc : IsCyclotomicType p q₁ hP₁ I) (hterm : IsNormallyTerminal I.toSubgroup) :
    let ψ := kernelContinuousMulEquiv φ q₁.toMonoidHom q₂.toMonoidHom hφ
    let J : ClosedSubgroup q₂.toMonoidHom.ker :=
      ⟨I.toSubgroup.map ψ.toMonoidHom, (I.isClosed'.isCompact.image ψ.continuous).isClosed⟩
    (∃ z : q₂.toMonoidHom.ker, z ≠ 1 ∧
      (Subgroup.zpowers z).topologicalClosure = J.toSubgroup) ∧
      IsCyclotomicType p q₂ hP₂ J ∧ IsNormallyTerminal J.toSubgroup := by
  intro ψ J
  obtain ⟨z, hz, hI⟩ := hgen
  have hJ : (Subgroup.zpowers (ψ z)).topologicalClosure = J.toSubgroup :=
    (ContinuousMonoidHom.map_closure_zpowers
      (ContinuousMonoidHom.toContinuousMonoidHom ψ) z).symm.trans
      (congrArg (fun H => H.map ψ.toMonoidHom) hI)
  exact ⟨⟨ψ z, fun h => hz (ψ.injective (h.trans ψ.map_one.symm)), hJ⟩,
    (isCyclotomicType_map_iff p q₁ q₂ hP₁ hP₂ φ hφ I).mpr hcyc,
    (isNormallyTerminal_map_iff ψ.toMulEquiv I.toSubgroup).mpr hterm⟩

/-- Transporting a marked inertia group and applying the target recognition
theorem realizes its image at a target cusp lift. -/
theorem map_recognizedCusp_to_conjugate
    {T : Type*}
    (hP₁ : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) q₁.toMonoidHom.ker)
    (hP₂ : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) q₂.toMonoidHom.ker)
    (φ : E₁ ≃ₜ* E₂) (hφ : ∀ γ, q₂ (φ γ) = q₁ γ)
    (J : T → Subgroup q₂.toMonoidHom.ker)
    (hrec : ∀ L : ClosedSubgroup q₂.toMonoidHom.ker,
      (∃ z : q₂.toMonoidHom.ker, z ≠ 1 ∧
        (Subgroup.zpowers z).topologicalClosure = L.toSubgroup) →
      IsCyclotomicType p q₂ hP₂ L → IsNormallyTerminal L.toSubgroup →
      ∃ (t : T) (a : q₂.toMonoidHom.ker), L.toSubgroup = (J t).map (MulAut.conj a).toMonoidHom)
    (I : ClosedSubgroup q₁.toMonoidHom.ker)
    (hgen : ∃ z : q₁.toMonoidHom.ker, z ≠ 1 ∧
      (Subgroup.zpowers z).topologicalClosure = I.toSubgroup)
    (hcyc : IsCyclotomicType p q₁ hP₁ I) (hterm : IsNormallyTerminal I.toSubgroup) :
    let ψ := kernelContinuousMulEquiv φ q₁.toMonoidHom q₂.toMonoidHom hφ
    ∃ (t : T) (a : q₂.toMonoidHom.ker),
      I.toSubgroup.map ψ.toMonoidHom = (J t).map (MulAut.conj a).toMonoidHom := by
  intro ψ
  let L : ClosedSubgroup q₂.toMonoidHom.ker :=
    ⟨I.toSubgroup.map ψ.toMonoidHom, (I.isClosed'.isCompact.image ψ.continuous).isClosed⟩
  obtain ⟨hz, hc, ht⟩ := map_recognizedCusp p q₁ q₂ hP₁ hP₂ φ hφ I hgen hcyc hterm
  exact hrec L hz hc ht

end AnabelianGeometry.CuspidalInertia

namespace AnabelianGeometry.CuspidalInertia

section ArithmeticOrbits

variable {E F : Type*} [Group E] [Group F]

/-- The set of all conjugates, under the geometric group, of the original
marked inertia subgroups inside the arithmetic group. -/
def arithmeticCuspLifts {S : Type*} (G : Subgroup E) (I : S → Subgroup E) :
    Set (Subgroup E) :=
  {J | ∃ (s : S) (g : G), J = (I s).map (MulAut.conj (g : E)).toMonoidHom}

theorem arithmeticCuspLifts_conj_mem {S : Type*} (G : Subgroup E) (I : S → Subgroup E)
    (a : G) (J : Subgroup E) (hJ : J ∈ arithmeticCuspLifts G I) :
    J.map (MulAut.conj (a : E)).toMonoidHom ∈ arithmeticCuspLifts G I := by
  obtain ⟨s, b, rfl⟩ := hJ
  refine ⟨s, a * b, ?_⟩
  rw [Subgroup.map_map]
  apply congrArg ((I s).map)
  apply MonoidHom.ext
  intro x
  change (a : E) * ((b : E) * x * (b : E)⁻¹) * (a : E)⁻¹ =
    ((a : E) * (b : E)) * x * ((a : E) * (b : E))⁻¹
  group

/-- Arithmetic conjugation acts on the cusp lifts when the marked
family of geometric orbits is arithmetic invariant. -/
@[instance_reducible] def arithmeticCuspLiftAction {S : Type*} (G : Subgroup E) (I : S → Subgroup E)
    (hI : ∀ γ : E, ∀ J ∈ arithmeticCuspLifts G I,
      J.map (MulAut.conj γ).toMonoidHom ∈ arithmeticCuspLifts G I) :
    MulAction E (arithmeticCuspLifts G I) where
  smul γ J := ⟨J.val.map (MulAut.conj γ).toMonoidHom, hI γ J.val J.property⟩
  one_smul J := by
    apply Subtype.ext
    change J.val.map (MulAut.conj (1 : E)).toMonoidHom = J.val
    rw [show (MulAut.conj (1 : E)).toMonoidHom = MonoidHom.id E by
      ext x
      change (1 : E) * x * 1⁻¹ = x
      rw [one_mul, inv_one, mul_one], Subgroup.map_id]
  mul_smul a b J := by
    apply Subtype.ext
    change J.val.map (MulAut.conj (a * b)).toMonoidHom =
      (J.val.map (MulAut.conj b).toMonoidHom).map (MulAut.conj a).toMonoidHom
    rw [Subgroup.map_map]
    apply congrArg (J.val.map)
    apply MonoidHom.ext
    intro x
    change (a * b) * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹
    group

/-- The stabilizer of a lift under arithmetic conjugation is the full
arithmetic normalizer of its inertia subgroup. -/
theorem arithmeticCuspLift_stabilizer_eq_normalizer
    {S : Type*} (G : Subgroup E) (I : S → Subgroup E)
    (hI : ∀ γ : E, ∀ L ∈ arithmeticCuspLifts G I,
      L.map (MulAut.conj γ).toMonoidHom ∈ arithmeticCuspLifts G I)
    (L : arithmeticCuspLifts G I) :
    let : MulAction E (arithmeticCuspLifts G I) := arithmeticCuspLiftAction G I hI
    MulAction.stabilizer E L = Subgroup.normalizer (L.val : Set E) := by
  intro act
  ext γ
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_normalizer_iff_map_conj_eq]
  exact Subtype.ext_iff

/-- The arithmetic isomorphism maps lifts by their inertia subgroups.
The same equivalence intertwines conjugation by every arithmetic element. -/
theorem exists_arithmeticCuspLiftEquiv
    {S T : Type*} (φ : E ≃* F) (G : Subgroup E) (K : Subgroup F)
    (I : S → Subgroup E) (J : T → Subgroup F)
    (hI : ∀ γ : E, ∀ L ∈ arithmeticCuspLifts G I,
      L.map (MulAut.conj γ).toMonoidHom ∈ arithmeticCuspLifts G I)
    (hJ : ∀ γ : F, ∀ L ∈ arithmeticCuspLifts K J,
      L.map (MulAut.conj γ).toMonoidHom ∈ arithmeticCuspLifts K J)
    (hm : ∀ L : Subgroup E, L ∈ arithmeticCuspLifts G I ↔
      L.map φ.toMonoidHom ∈ arithmeticCuspLifts K J) :
    let : MulAction E (arithmeticCuspLifts G I) := arithmeticCuspLiftAction G I hI
    let : MulAction F (arithmeticCuspLifts K J) := arithmeticCuspLiftAction K J hJ
    ∃ τ : arithmeticCuspLifts G I ≃ arithmeticCuspLifts K J,
      (∀ L, (τ L).val = L.val.map φ.toMonoidHom) ∧
      ∀ γ : E, ∀ L, τ (γ • L) = φ γ • τ L := by
  intro a₁ a₂
  let f (L : arithmeticCuspLifts G I) : arithmeticCuspLifts K J :=
    ⟨L.val.map φ.toMonoidHom, (hm L.val).mp L.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro L M h
      exact Subtype.ext (Subgroup.map_injective φ.injective (congrArg Subtype.val h))
    · intro L
      have h : (L.val.map φ.symm.toMonoidHom).map φ.toMonoidHom = L.val := by
        rw [Subgroup.map_map, show φ.toMonoidHom.comp φ.symm.toMonoidHom = MonoidHom.id F by
          ext x
          exact φ.apply_symm_apply x, Subgroup.map_id]
      have hL : L.val.map φ.symm.toMonoidHom ∈ arithmeticCuspLifts G I :=
        (hm _).mpr (h.symm ▸ L.property)
      exact ⟨⟨_, hL⟩, Subtype.ext h⟩
  refine ⟨Equiv.ofBijective f hf, fun _ => rfl, ?_⟩
  intro γ L
  apply Subtype.ext
  change (L.val.map (MulAut.conj γ).toMonoidHom).map φ.toMonoidHom =
    (L.val.map φ.toMonoidHom).map (MulAut.conj (φ γ)).toMonoidHom
  rw [Subgroup.map_map, Subgroup.map_map]
  apply congrArg (L.val.map)
  apply MonoidHom.ext
  intro x
  change φ (γ * x * γ⁻¹) = φ γ * φ x * (φ γ)⁻¹
  simp only [map_mul, map_inv]

end ArithmeticOrbits

end AnabelianGeometry.CuspidalInertia
