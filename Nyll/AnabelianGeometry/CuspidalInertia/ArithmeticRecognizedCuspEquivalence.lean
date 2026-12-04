/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.RecognizedCuspLifts

/-! # Equivalence of the lifted cusps and their decomposition groups -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC

namespace AnabelianGeometry.CuspidalInertia

universe u

/-- Recognition transports the actual marked lifts by the arithmetic
isomorphism and transports their decomposition groups and intersections
with any matched covering subgroups by that same isomorphism. -/
theorem exists_recognized_arithmeticCuspLiftEquiv
    {k κ : Type*} [Field k] [Field κ] [Algebra k κ]
    [TopologicalSpace Gal(κ/k)]
    {E F : Type u} {S T : Type*} [Group E] [Group F] [TopologicalSpace E] [TopologicalSpace F]
    [IsTopologicalGroup E] [IsTopologicalGroup F] [T2Space E] [T2Space F]
    (p : ℕ) [Fact p.Prime] (q : E →ₜ* Gal(κ/k)) (r : F →ₜ* Gal(κ/k))
    [CompactSpace q.toMonoidHom.ker] [TotallyDisconnectedSpace q.toMonoidHom.ker]
    [CompactSpace r.toMonoidHom.ker] [TotallyDisconnectedSpace r.toMonoidHom.ker]
    (hQ : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) q.toMonoidHom.ker)
    (hR : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) r.toMonoidHom.ker)
    (C : S → Subgroup E) (D : T → Subgroup F)
    (hC : ∀ J : Subgroup E, J ∈ arithmeticCuspLifts q.toMonoidHom.ker C ↔
      IsRecognizedCuspLift p q hQ J)
    (hD : ∀ J : Subgroup F, J ∈ arithmeticCuspLifts r.toMonoidHom.ker D ↔
      IsRecognizedCuspLift p r hR J)
    (φ : E ≃ₜ* F) (hφ : ∀ a, r (φ a) = q a)
    (h₁ : ∀ (a : E) J, J ∈ arithmeticCuspLifts q.toMonoidHom.ker C →
      J.map (MulAut.conj a).toMonoidHom ∈ arithmeticCuspLifts q.toMonoidHom.ker C)
    (h₂ : ∀ (a : F) J, J ∈ arithmeticCuspLifts r.toMonoidHom.ker D →
      J.map (MulAut.conj a).toMonoidHom ∈ arithmeticCuspLifts r.toMonoidHom.ker D) :
    let V := arithmeticCuspLifts q.toMonoidHom.ker C
    let W := arithmeticCuspLifts r.toMonoidHom.ker D
    let : MulAction E V := arithmeticCuspLiftAction _ _ h₁
    let : MulAction F W := arithmeticCuspLiftAction _ _ h₂
    ∃ e : V ≃ W,
      (∀ t, (e t).val = t.val.map φ.toMonoidHom) ∧
      (∀ (a : E) t, e (a • t) = φ a • e t) ∧
      ∀ (t : V) (H : Subgroup E),
        (Subgroup.normalizer (t.val : Set E) ⊓ H).map φ.toMonoidHom =
          Subgroup.normalizer ((e t).val : Set F) ⊓ H.map φ.toMonoidHom := by
  intro V W actV actW
  have hm (J : Subgroup E) : J ∈ arithmeticCuspLifts q.toMonoidHom.ker C ↔
      J.map φ.toMonoidHom ∈ arithmeticCuspLifts r.toMonoidHom.ker D :=
    (hC J).trans ((isRecognizedCuspLift_map_iff p q hQ r hR φ hφ J).symm.trans (hD _).symm)
  obtain ⟨e, h, he⟩ := exists_arithmeticCuspLiftEquiv φ.toMulEquiv
    q.toMonoidHom.ker r.toMonoidHom.ker C D h₁ h₂ hm
  refine ⟨e, h, he, fun t H => ?_⟩
  let N := Subgroup.normalizer (t.val : Set E)
  have hN : N.map φ.toMonoidHom = Subgroup.normalizer ((e t).val : Set F) :=
    (Subgroup.map_equiv_normalizer_eq t.val φ.toMulEquiv).trans
      (congrArg (fun L : Subgroup F => Subgroup.normalizer (L : Set F)) (h t).symm)
  exact (Subgroup.map_inf N H φ.toMonoidHom φ.injective).trans
    (congrArg (· ⊓ H.map φ.toMonoidHom) hN)

end AnabelianGeometry.CuspidalInertia
