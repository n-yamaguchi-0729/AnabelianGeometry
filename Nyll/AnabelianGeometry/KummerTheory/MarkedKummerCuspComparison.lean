/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.KummerTheory.CorrectedKummerTorsorComparison

/-!
# Marked cusp specialization on the two original quotient groups

Use the marked isomorphism to pull back the target action, and use the
original two conjugators to align the reference and evaluation cusp
subgroups. The reference fiber points come from the literal value one.
-/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.KummerTheory

/-- The root evaluation on the original fiber is equivariant for the image
of the same cusp decomposition whenever the fiber action descends. -/
theorem cuspRootCoordinate_action_of_map
    {K Ω P Q X : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [Group P] [Group Q] [MulAction P X] [MulAction Q X]
    (F : P →* Q) (q : Q →* Gal(Ω/K))
    (hF : ∀ (g : P) (x : X), F g • x = g • x)
    (D : Subgroup P) (S : X → Ωˣ)
    (hS : ∀ (g : D) x, S (g.val • x) = q (F g.val) • S x) :
    ∀ (g : D.map F) x, S (g.val • x) = q g.val • S x := by
  rintro ⟨g, hg⟩ x
  obtain ⟨y, hy, rfl⟩ := hg
  exact (congrArg S (hF y x)).trans (hS ⟨y, hy⟩ x)

private theorem conj_inv_mem_of_map_eq
    {P Q : Type*} [Group P] [Group Q] (β : P ≃* Q)
    (D : Subgroup P) (E : Subgroup Q) (c : Q)
    (hD : D.map β.toMonoidHom = E.map (MulAut.conj c).toMonoidHom) (g : D) :
    c⁻¹ * β g.val * c ∈ E := by
  have hg : β g.val ∈ E.map (MulAut.conj c).toMonoidHom := hD ▸ ⟨g.val, g.property, rfl⟩
  obtain ⟨y, hy, he⟩ := hg
  change c * y * c⁻¹ = β g.val at he
  have hcancel : c⁻¹ * (c * y * c⁻¹) * c = y := by
    simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
  rw [← he, hcancel]
  exact hy

/-- Compare the original finite root fibers under a marked group map that
transports the actual decomposition subgroups with the given conjugators. -/
theorem finitePowerClass_eq_pow_of_marked_cusp_fibers
    {K Ω : Type} {P Q X Y : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [CharZero Ω] [IsAlgClosed Ω] [Group P] [Group Q]
    (p : ℕ) [Fact p.Prime] (r e : ℕ)
    [Torsor (rootsOfUnity (p ^ r) Ω) X] [Torsor (rootsOfUnity (p ^ r) Ω) Y]
    [MulAction P X] [MulAction Q Y]
    (qₛ : P →* Gal(Ω/K)) (qₜ : Q →* Gal(Ω/K))
    (β : P ≃* Q) (hβ : ∀ g, qₜ (β g) = qₛ g)
    (hX : ∀ (g : P) (ζ : rootsOfUnity (p ^ r) Ω) (x : X),
      g • (ζ • x) = restrictRootsOfUnity (qₛ g).toRingHom (p ^ r) ζ • (g • x))
    (hY : ∀ (g : Q) (ζ : rootsOfUnity (p ^ r) Ω) (y : Y),
      g • (ζ • y) = restrictRootsOfUnity (qₜ g).toRingHom (p ^ r) ζ • (g • y))
    (hgeom : ∀ g : P, qₛ g = 1 → ∀ (x : X) (y : Y),
      ((β g • y) /ₛ y : rootsOfUnity (p ^ r) Ω).val =
        ((g • x) /ₛ x : rootsOfUnity (p ^ r) Ω).val ^ e)
    (D₀ : Subgroup P) (E₀ : Subgroup Q)
    (hD₀ : Function.Surjective (fun g : D₀ => qₛ g.val))
    (c₀ : Q) (hD₀eq : D₀.map β.toMonoidHom = E₀.map (MulAut.conj c₀).toMonoidHom)
    (D : Subgroup P) (E : Subgroup Q)
    (hD : Function.Surjective (fun g : D => qₛ g.val))
    (c : Q) (hc : qₜ c = 1)
    (hDeq : D.map β.toMonoidHom = E.map (MulAut.conj c).toMonoidHom)
    (a b : Kˣ) (S₀ S : X → Ωˣ) (T₀ T : Y → Ωˣ) (αₛ αₜ : Gal(Ω/K))
    (hS₀pow : ∀ x, S₀ x ^ (p ^ r) = 1)
    (hT₀pow : ∀ y, T₀ y ^ (p ^ r) = 1)
    (hS₀scale : ∀ (ζ : rootsOfUnity (p ^ r) Ω) (x : X),
      S₀ (ζ • x) = (galoisRootRelabelling (p ^ r) αₛ ζ).val * S₀ x)
    (hT₀scale : ∀ (ζ : rootsOfUnity (p ^ r) Ω) (y : Y),
      T₀ (ζ • y) = (galoisRootRelabelling (p ^ r) αₜ ζ).val * T₀ y)
    (hS₀action : ∀ (g : D₀) x, S₀ (g.val • x) = qₛ g.val • S₀ x)
    (hT₀action : ∀ (g : E₀) y, T₀ (g.val • y) = qₜ g.val • T₀ y)
    (hSpow : ∀ x, S x ^ (p ^ r) = Units.map (algebraMap K Ω).toMonoidHom b)
    (hTpow : ∀ y, T y ^ (p ^ r) = Units.map (algebraMap K Ω).toMonoidHom a)
    (hSscale : ∀ (ζ : rootsOfUnity (p ^ r) Ω) (x : X),
      S (ζ • x) = (galoisRootRelabelling (p ^ r) αₛ ζ).val * S x)
    (hTscale : ∀ (ζ : rootsOfUnity (p ^ r) Ω) (y : Y),
      T (ζ • y) = (galoisRootRelabelling (p ^ r) αₜ ζ).val * T y)
    (hSaction : ∀ (g : D) x, S (g.val • x) = qₛ g.val • S x)
    (hTaction : ∀ (g : E) y, T (g.val • y) = qₜ g.val • T y) :
    let v := ((cyclotomicCharacter Ω p (αₜ * αₛ⁻¹).toRingEquiv).val.toZModPow r).val
    finitePowerClass (p ^ r) a = finitePowerClass (p ^ r) b ^ (v * e) := by
  intro v
  obtain ⟨x₀, _, hx₀⟩ := exists_fixed_point_of_relabelled_unit_root_coordinate
    (p ^ r) qₛ D₀ S₀ αₛ hS₀pow hS₀scale hS₀action
  obtain ⟨yref, _, hyref⟩ := exists_fixed_point_of_relabelled_unit_root_coordinate
    (p ^ r) qₜ E₀ T₀ αₜ hT₀pow hT₀scale hT₀action
  let y₀ := c₀ • yref
  let e₀ (g : D₀) : E₀ := ⟨c₀⁻¹ * β g.val * c₀,
    conj_inv_mem_of_map_eq β D₀ E₀ c₀ hD₀eq g⟩
  have hy₀ (g : D₀) : β g.val • y₀ = y₀ := by
    have hprod : β g.val * c₀ = c₀ * (e₀ g).val := by
      change β g.val * c₀ = c₀ * (c₀⁻¹ * β g.val * c₀)
      simp only [← mul_assoc, mul_inv_cancel, one_mul]
    change β g.val • (c₀ • yref) = c₀ • yref
    rw [← mul_smul, hprod, mul_smul, hyref]
  let g₀ := β.symm c⁻¹
  have hg₀ : qₛ g₀ = 1 := by
    rw [← hβ, show β g₀ = c⁻¹ from β.apply_symm_apply _, map_inv, hc, inv_one]
  let E' (g : D) : E := ⟨c⁻¹ * β g.val * c, conj_inv_mem_of_map_eq β D E c hDeq g⟩
  let := MulAction.compHom Y β.toMonoidHom
  have hY' (g : P) (ζ : rootsOfUnity (p ^ r) Ω) (y : Y) :
      g • (ζ • y) = restrictRootsOfUnity (qₛ g).toRingHom (p ^ r) ζ • (g • y) := by
    change β g • (ζ • y) = restrictRootsOfUnity (qₛ g).toRingHom (p ^ r) ζ • (β g • y)
    rw [hY, hβ]
  have hTaction' (g : D) (y : Y) : T ((g₀ * g.val * g₀⁻¹) • y) = qₛ g.val • T y := by
    change T (β (g₀ * g.val * g₀⁻¹) • y) = _
    have hβg : β (g₀ * g.val * g₀⁻¹) = (E' g).val := by
      change β (g₀ * g.val * g₀⁻¹) = c⁻¹ * β g.val * c
      rw [map_mul, map_mul, map_inv, show β g₀ = c⁻¹ from β.apply_symm_apply _, inv_inv]
    have hπg : qₜ (E' g).val = qₛ g.val := by
      change qₜ (c⁻¹ * β g.val * c) = _
      rw [map_mul, map_mul, map_inv, hc, inv_one, one_mul, mul_one, hβ]
    rw [hβg, hTaction, hπg]
  exact finitePowerClass_eq_pow_of_relabelled_cusp_torsors p r e qₛ hX hY' x₀ y₀
    (fun g hg => hgeom g hg x₀ y₀) D₀ hD₀ hx₀ hy₀ D hD g₀ hg₀ a b S T αₛ αₜ
    hSpow hTpow hSscale hTscale hSaction hTaction'

end AnabelianGeometry.KummerTheory
