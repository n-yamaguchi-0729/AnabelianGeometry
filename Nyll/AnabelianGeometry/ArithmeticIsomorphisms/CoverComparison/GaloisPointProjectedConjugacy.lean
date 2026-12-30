/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.FiniteGaloisPointConjugacy

/-! # Conjugacy in an ambient finite quotient from a geometric point -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- An actual intertwining point on a geometric Galois cover supplies a
single conjugating element in any ambient finite quotient in which the
cover's pointed stabilizer has trivial image. -/
theorem exists_projected_conjugator_of_galoisCover_intertwiningPoint
    {X : Scheme} [ConnectedSpace X] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X) (A : FiniteEtale X) [IsGalois A]
    (a z : (fiber x).obj A) {S Q : Type*} [Group Q]
    (α β : S → π₁ᵉᵗ(x)) (q : π₁ᵉᵗ(x) →* Q)
    (hq : MulAction.stabilizer π₁ᵉᵗ(x) a ≤ q.ker)
    (h : ∀ s, β s • z = (fiber x).map
      ((galoisObjectQuotientMonoidHom (fiber x) π₁ᵉᵗ(x) A a (α s)).unop.asIso.hom) z) :
    ∃ c : π₁ᵉᵗ(x), ∀ s, q (β s) = q (c * α s * c⁻¹) := by
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq π₁ᵉᵗ(x) a z
  refine ⟨c, fun s => ?_⟩
  let d := (galoisObjectQuotientMonoidHom (fiber x) π₁ᵉᵗ(x) A a (α s)).unop
  have hdeck : (fiber x).map d.asIso.hom a = α s • a :=
    galoisObjectQuotientMonoidHom_evaluation (fiber x) π₁ᵉᵗ(x) A a (α s)
  have hcomm : (β s * c) • a = (c * α s) • a := by
    rw [mul_smul, mul_smul, hc, h s]
    change (fiber x).map d.asIso.hom z = c • α s • a
    rw [← hc, ← hdeck, mulAction_naturality]
  have hstab : (c * α s)⁻¹ * (β s * c) ∈ MulAction.stabilizer π₁ᵉᵗ(x) a := by
    change ((c * α s)⁻¹ * (β s * c)) • a = a
    rw [mul_smul, hcomm, inv_smul_smul]
  have heq : q (c * α s) = q (β s * c) := by
    have hq' : q ((c * α s)⁻¹ * (β s * c)) = 1 := hq hstab
    rw [map_mul, map_inv, inv_mul_eq_one] at hq'
    exact hq'
  apply mul_right_cancel (b := q c)
  calc
    q (β s) * q c = q (β s * c) := (map_mul q _ _).symm
    _ = q (c * α s) := heq.symm
    _ = q ((c * α s * c⁻¹) * c) := by rw [mul_assoc, inv_mul_cancel, mul_one]
    _ = q (c * α s * c⁻¹) * q c := map_mul q _ _

end AnabelianGeometry.ArithmeticIsomorphisms
