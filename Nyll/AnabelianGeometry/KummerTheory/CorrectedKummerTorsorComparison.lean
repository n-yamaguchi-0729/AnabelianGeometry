/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.KummerTheory.KummerTorsorSectionComparison
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

/-!
# Finite cusp Kummer comparison with the actual arithmetic labels

The fixed fiber comparison at an arithmetic base point may change the root
scaling by one Galois automorphism. Relabel the two coefficient actions and
retain the original group actions and cusp sections. The resulting exponent
is the original geometric exponent times the finite cyclotomic label ratio.
-/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.KummerTheory

universe u v w

/-- Transport the coefficient action through a group automorphism, keeping
the same underlying torsor points. -/
@[instance_reducible]
def relabelledCoefficientTorsor {A X : Type*} [Group A] [Torsor A X]
    (e : A ≃* A) : Torsor A X where
  smul a x := e.symm a • x
  sdiv x y := e (x /ₛ y)
  one_smul x := by
    change e.symm 1 • x = x
    rw [map_one, one_smul]
  mul_smul a b x := by
    change e.symm (a * b) • x = e.symm a • (e.symm b • x)
    rw [map_mul, mul_smul]
  sdiv_smul' x y := by
    change e.symm (e (x /ₛ y)) • y = x
    rw [e.symm_apply_apply, sdiv_smul]
  smul_sdiv' a x := by
    change e ((e.symm a • x) /ₛ x) = a
    rw [smul_sdiv, e.apply_symm_apply]

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

/-- The literal Galois relabelling automorphism of the finite root group. -/
def galoisRootRelabelling (n : ℕ) (α : Gal(Ω/K)) :
    rootsOfUnity n Ω ≃* rootsOfUnity n Ω :=
  α.toRingEquiv.toMulEquiv.restrictRootsOfUnity n

private theorem restrictRoots_eq_galoisRootRelabelling (n : ℕ) (α : Gal(Ω/K))
    (z : rootsOfUnity n Ω) :
    restrictRootsOfUnity α.toRingHom n z = galoisRootRelabelling n α z := by
  apply Subtype.ext
  apply Units.ext
  rfl

@[simp] private theorem galoisRootRelabelling_symm (n : ℕ) (α : Gal(Ω/K)) :
    (galoisRootRelabelling n α).symm = galoisRootRelabelling n α⁻¹ := rfl

private theorem galoisRootRelabelling_apply_ratio (n : ℕ) (α β : Gal(Ω/K))
    (z : rootsOfUnity n Ω) :
    galoisRootRelabelling n (β * α⁻¹) (galoisRootRelabelling n α z) =
      galoisRootRelabelling n β z := by
  apply Subtype.ext
  apply Units.ext
  change β (α.symm (α (z.val : Ω))) = β (z.val : Ω)
  rw [α.symm_apply_apply]

variable (p : ℕ) [Fact p.Prime] [CharZero Ω] [IsAlgClosed Ω]

/-- At each power of p, a literal label acts by the reduction of the
same p-adic cyclotomic character. -/
theorem galoisRootRelabelling_eq_pow (r : ℕ) (α : Gal(Ω/K))
    (z : rootsOfUnity (p ^ r) Ω) :
    galoisRootRelabelling (p ^ r) α z =
      z ^ ((cyclotomicCharacter Ω p α.toRingEquiv).val.toZModPow r).val := by
  apply Subtype.ext
  apply Units.ext
  change α (z.val : Ω) = (z.val : Ω) ^ _
  have hz : (z.val : Ω) ^ (p ^ r) = 1 :=
    congrArg Units.val ((mem_rootsOfUnity _ _).mp z.property)
  exact cyclotomicCharacter.spec p α.toRingEquiv (z.val : Ω) hz

private theorem galoisRootRelabelling_commute (r : ℕ) (α β : Gal(Ω/K))
    (z : rootsOfUnity (p ^ r) Ω) :
    galoisRootRelabelling (p ^ r) α (galoisRootRelabelling (p ^ r) β z) =
      galoisRootRelabelling (p ^ r) β (galoisRootRelabelling (p ^ r) α z) := by
  let n := (cyclotomicCharacter Ω p α.toRingEquiv).val.toZModPow r
  calc
    _ = (galoisRootRelabelling (p ^ r) β z) ^ n.val := galoisRootRelabelling_eq_pow p r α _
    _ = galoisRootRelabelling (p ^ r) β (z ^ n.val) := (map_pow _ _ _).symm
    _ = _ := congrArg (galoisRootRelabelling (p ^ r) β)
      (galoisRootRelabelling_eq_pow p r α z).symm

omit [Fact p.Prime] [CharZero Ω] [IsAlgClosed Ω] in
/-- A reference cusp of value one supplies an original Galois-fixed fiber
point even with a relabelled coefficient action. -/
theorem exists_fixed_point_of_relabelled_unit_root_coordinate
    {P : Type u} {X : Type v} [Group P] (n : ℕ)
    [tX : Torsor (rootsOfUnity n Ω) X] [MulAction P X]
    (π : P →* Gal(Ω/K)) (D : Subgroup P) (S : X → Ωˣ) (α : Gal(Ω/K))
    (hpow : ∀ x, S x ^ n = 1)
    (hscale : ∀ (ζ : rootsOfUnity n Ω) x,
      S (ζ • x) = (galoisRootRelabelling n α ζ).val * S x)
    (haction : ∀ (g : D) x, S (g.val • x) = π g.val • S x) :
    ∃ x₀ : X, S x₀ = 1 ∧ ∀ g : D, g.val • x₀ = x₀ := by
  let b := galoisRootRelabelling n α
  let T := relabelledCoefficientTorsor (X := X) b
  refine @exists_fixed_point_of_unit_root_coordinate K Ω P X _ _ _ _ n T _ π D S hpow ?_ haction
  intro ζ x
  change S (tX.toMulAction.toSMul.smul (b.symm ζ) x) = ζ.val * S x
  exact (hscale (b.symm ζ) x).trans
    (congrArg (fun z : rootsOfUnity n Ω => z.val * S x) (b.apply_symm_apply ζ))

/-- Compare normalized cusp fibers using their actual root coordinates with
fixed arithmetic relabellings. The coefficient correction in the conclusion
is the reduction of one cyclotomic ratio, so it is compatible at every level. -/
theorem finitePowerClass_eq_pow_of_relabelled_cusp_torsors [IsGalois K Ω]
    {P : Type u} {X : Type v} {Y : Type w} [Group P] (r e : ℕ)
    [tX : Torsor (rootsOfUnity (p ^ r) Ω) X] [tY : Torsor (rootsOfUnity (p ^ r) Ω) Y]
    [MulAction P X] [MulAction P Y]
    (π : P →* Gal(Ω/K))
    (hX : ∀ (g : P) (ζ : rootsOfUnity (p ^ r) Ω) (x : X),
      g • (ζ • x) = restrictRootsOfUnity (π g).toRingHom (p ^ r) ζ • (g • x))
    (hY : ∀ (g : P) (ζ : rootsOfUnity (p ^ r) Ω) (y : Y),
      g • (ζ • y) = restrictRootsOfUnity (π g).toRingHom (p ^ r) ζ • (g • y))
    (x₀ : X) (y₀ : Y)
    (hgeom : ∀ g : P, π g = 1 →
      ((g • y₀) /ₛ y₀ : rootsOfUnity (p ^ r) Ω).val =
        ((g • x₀) /ₛ x₀ : rootsOfUnity (p ^ r) Ω).val ^ e)
    (D₀ : Subgroup P) (hD₀ : Function.Surjective (fun g : D₀ => π g.val))
    (hfixX : ∀ g : D₀, g.val • x₀ = x₀)
    (hfixY : ∀ g : D₀, g.val • y₀ = y₀)
    (D : Subgroup P) (hD : Function.Surjective (fun g : D => π g.val))
    (c : P) (hc : π c = 1)
    (a b : Kˣ) (S : X → Ωˣ) (T : Y → Ωˣ) (αₛ αₜ : Gal(Ω/K))
    (hSpow : ∀ x, S x ^ (p ^ r) = Units.map (algebraMap K Ω).toMonoidHom b)
    (hTpow : ∀ y, T y ^ (p ^ r) = Units.map (algebraMap K Ω).toMonoidHom a)
    (hSscale : ∀ (ζ : rootsOfUnity (p ^ r) Ω) (x : X),
      S (ζ • x) = (galoisRootRelabelling (p ^ r) αₛ ζ).val * S x)
    (hTscale : ∀ (ζ : rootsOfUnity (p ^ r) Ω) (y : Y),
      T (ζ • y) = (galoisRootRelabelling (p ^ r) αₜ ζ).val * T y)
    (hSaction : ∀ (g : D) x, S (g.val • x) = π g.val • S x)
    (hTaction : ∀ (g : D) y, T ((c * g.val * c⁻¹) • y) = π g.val • T y) :
    let v := ((cyclotomicCharacter Ω p (αₜ * αₛ⁻¹).toRingEquiv).val.toZModPow r).val
    finitePowerClass (p ^ r) a = finitePowerClass (p ^ r) b ^ (v * e) := by
  intro v
  let Eₛ := galoisRootRelabelling (p ^ r) αₛ
  let Eₜ := galoisRootRelabelling (p ^ r) αₜ
  let X' := relabelledCoefficientTorsor (X := X) Eₛ
  let Y' := relabelledCoefficientTorsor (X := Y) Eₜ
  refine @finitePowerClass_eq_pow_of_cusp_torsors K Ω P X Y _ _ _ _ _
    (p ^ r) (v * e) X' Y' _ _ π ?_ ?_ x₀ y₀ ?_ D₀ hD₀ hfixX hfixY D hD c hc
    a b S T hSpow hTpow ?_ ?_ hSaction hTaction
  · intro g ζ x
    change g • tX.toMulAction.toSMul.smul (Eₛ.symm ζ) x = tX.toMulAction.toSMul.smul
      (Eₛ.symm (restrictRootsOfUnity (π g).toRingHom (p ^ r) ζ)) (g • x)
    refine (hX g (Eₛ.symm ζ) x).trans ?_
    simp only [restrictRoots_eq_galoisRootRelabelling, Eₛ, galoisRootRelabelling_symm]
    exact congrArg (fun z => tX.toMulAction.toSMul.smul z (g • x))
      (galoisRootRelabelling_commute p r (π g) αₛ⁻¹ ζ)
  · intro g ζ y
    change g • tY.toMulAction.toSMul.smul (Eₜ.symm ζ) y = tY.toMulAction.toSMul.smul
      (Eₜ.symm (restrictRootsOfUnity (π g).toRingHom (p ^ r) ζ)) (g • y)
    refine (hY g (Eₜ.symm ζ) y).trans ?_
    simp only [restrictRoots_eq_galoisRootRelabelling, Eₜ, galoisRootRelabelling_symm]
    exact congrArg (fun z => tY.toMulAction.toSMul.smul z (g • y))
      (galoisRootRelabelling_commute p r (π g) αₜ⁻¹ ζ)
  · intro g hg
    let x : rootsOfUnity (p ^ r) Ω := tX.toSDiv.sdiv (g • x₀) x₀
    let y : rootsOfUnity (p ^ r) Ω := tY.toSDiv.sdiv (g • y₀) y₀
    have hy : y = x ^ e := Subtype.ext (hgeom g hg)
    change (Eₜ y).val = (Eₛ x).val ^ (v * e)
    have h₁ : Eₜ x = (Eₛ x) ^ v :=
      (galoisRootRelabelling_apply_ratio (p ^ r) αₛ αₜ x).symm.trans
        (galoisRootRelabelling_eq_pow p r (αₜ * αₛ⁻¹) (Eₛ x))
    rw [hy, map_pow, h₁, ← pow_mul]
    rfl
  · intro ζ x
    change S (tX.toMulAction.toSMul.smul (Eₛ.symm ζ) x) = ζ.val * S x
    exact (hSscale (Eₛ.symm ζ) x).trans
      (congrArg (fun z : rootsOfUnity (p ^ r) Ω => z.val * S x) (Eₛ.apply_symm_apply ζ))
  · intro ζ y
    change T (tY.toMulAction.toSMul.smul (Eₜ.symm ζ) y) = ζ.val * T y
    exact (hTscale (Eₜ.symm ζ) y).trans
      (congrArg (fun z : rootsOfUnity (p ^ r) Ω => z.val * T y) (Eₜ.apply_symm_apply ζ))

end AnabelianGeometry.KummerTheory
