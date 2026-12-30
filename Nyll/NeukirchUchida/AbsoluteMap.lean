/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.AlgebraicOuter
public import Mathlib.FieldTheory.AbsoluteGaloisGroup

/-! # Reconstruction with Mathlib's chosen maps of absolute Galois groups -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida

open Field

variable {K L : Type*} [Field K] [Field L]

local notation "A" => AlgebraicClosure K
local notation "B" => AlgebraicClosure L

/-- On a field isomorphism, the chosen map on absolute Galois groups
is conjugation by an isomorphism of closures, even for imperfect fields. -/
theorem absolute_map_lift (τ : L ≃+* K) :
    ∃ (e : B ≃+* A) (he : ∀ x : L, e (algebraMap L B x) = algebraMap K A (τ x)),
      ∀ g : Gal(A/K), absoluteGaloisGroup.map τ.toRingHom g = conjugation τ e he g := by
  let _ : Algebra L K := τ.toRingHom.toAlgebra
  let i : B →ₐ[L] A := IsAlgClosed.lift
  let u := IsAlgClosure.equivOfEquiv B A τ
  let j : A →ₐ[L] B :=
    { u.symm.toRingHom with
      commutes' := fun x ↦ by
        change u.symm (algebraMap K A (τ x)) = _
        rw [← show u (algebraMap L B x) = _ from
          IsAlgClosure.equivOfEquiv_algebraMap B A τ x, u.symm_apply_apply] }
  let e := AlgEquiv.ofBijective i (Algebra.IsAlgebraic.algHom_bijective₂ i j).1
  have he (x : L) : e (algebraMap L B x) = algebraMap K A (τ x) := i.commutes x
  refine ⟨e.toRingEquiv, he, fun g ↦ ?_⟩
  let _ : Algebra B A := i.toAlgebra
  change (absoluteGaloisGroup.mapOfAlgebra L K g : Gal(B/L)) = conjugation τ e.toRingEquiv he g
  apply AlgEquiv.ext
  intro x
  apply e.injective
  refine (AlgEquiv.restrictNormal_commutes (g.restrictScalars L) B x).trans ?_
  exact (e.apply_symm_apply (g (e x))).symm

/-- The map on absolute Galois groups supplied by Mathlib is a topological
isomorphism for every field isomorphism. Its forward map is unchanged. -/
def absoluteMapEquiv (τ : L ≃+* K) : absoluteGaloisGroup K ≃ₜ* absoluteGaloisGroup L := by
  let e := (absolute_map_lift τ).choose
  let ψ := conjugation τ e (absolute_map_lift τ).choose_spec.choose
  have h (g : Gal(A/K)) : absoluteGaloisGroup.map τ.toRingHom g = ψ g :=
    (absolute_map_lift τ).choose_spec.choose_spec g
  exact
    { toFun := absoluteGaloisGroup.map τ.toRingHom
      invFun := ψ.symm
      left_inv := fun g ↦ (congrArg ψ.symm (h g)).trans (ψ.symm_apply_apply g)
      right_inv := fun g ↦ (h (ψ.symm g)).trans (ψ.apply_symm_apply g)
      map_mul' := map_mul _
      continuous_toFun := (absoluteGaloisGroup.map τ.toRingHom).continuous
      continuous_invFun := ψ.continuous_invFun }

@[simp]
theorem absoluteMapEquiv_apply (τ : L ≃+* K) (g : absoluteGaloisGroup K) :
    absoluteMapEquiv τ g = absoluteGaloisGroup.map τ.toRingHom g := rfl

/-- A topological group isomorphism comes from precisely one field
isomorphism up to inner conjugation in the target. The formula uses
the actual homomorphism chosen by Mathlib. -/
theorem Pointed.existsUnique_absoluteMap (h : Pointed K L A B)
    (φ : absoluteGaloisGroup K ≃ₜ* absoluteGaloisGroup L) :
    ∃! τ : L ≃+* K, ∃ a : absoluteGaloisGroup L,
      ∀ g, a * φ g = absoluteGaloisGroup.map τ.toRingHom g * a := by
  have hclass (τ : L ≃+* K) :
      Quotient.mk (outerSetoid Gal(A/K) Gal(B/L)) φ = h.algebraicOuterEquiv τ ↔
        ∃ a : absoluteGaloisGroup L, ∀ g, a * φ g = absoluteGaloisGroup.map τ.toRingHom g * a := by
    obtain ⟨e, he, hg⟩ := absolute_map_lift τ
    have hτ : h.algebraicOuterEquiv τ = Quotient.mk _ (conjugation τ e he) :=
      lift_independent τ _ _ (IsAlgClosure.equivOfEquiv_algebraMap B A τ) he
    rw [hτ]
    constructor
    · intro hc
      obtain ⟨a, ha⟩ := Quotient.exact hc
      exact ⟨a, fun g ↦ (ha g).trans (congrArg (· * a) (hg g).symm)⟩
    · rintro ⟨a, ha⟩
      exact Quotient.sound ⟨a, fun g ↦ (ha g).trans (congrArg (· * a) (hg g))⟩
  obtain ⟨τ, hτ⟩ := h.algebraicOuterEquiv.surjective (Quotient.mk _ φ)
  exact ⟨τ, (hclass τ).mp hτ.symm, fun σ hσ ↦
    h.algebraicOuterEquiv.injective (((hclass σ).mpr hσ).symm.trans hτ.symm)⟩

end Nyll.NeukirchUchida
