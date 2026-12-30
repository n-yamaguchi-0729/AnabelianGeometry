/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Ultrapower
public import Mathlib.FieldTheory.Galois.Infinite

/-!
# Galois actions on fields of germs

Allowing the automorphism to depend on the index is essential. The fixed
field of all such actions on an ultrapower of a Galois extension is exactly
the embedded ultrapower of the ground field.
-/

@[expose] public section

namespace HilbertianFields

open Filter IntermediateField

variable {I K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

noncomputable section

/-- Coordinatewise action of a family of automorphisms on the ultrapower. -/
def germAction (D : Ultrafilter I) : (I → Gal(Ω/K)) →* Gal(Germ D.toFilter Ω/K) where
  toFun σ := AlgEquiv.ofCommutes
    { toFun := Germ.map₂ (fun g : Gal(Ω/K) => fun x => g x) (σ : Germ D.toFilter _)
      invFun := Germ.map₂ (fun g : Gal(Ω/K) => fun x => g x) (σ⁻¹ : Germ D.toFilter _)
      left_inv := by
        intro x
        induction x using Germ.inductionOn with
        | _ f => exact Germ.coe_eq.mpr (Eventually.of_forall fun i => (σ i).symm_apply_apply (f i))
      right_inv := by
        intro x
        induction x using Germ.inductionOn with
        | _ f => exact Germ.coe_eq.mpr (Eventually.of_forall fun i => (σ i).apply_symm_apply (f i))
      map_mul' := by
        intro x y
        induction x, y using Germ.inductionOn₂ with
        | _ f g =>
          simp only [← Germ.coe_mul, Germ.map₂_coe, Pi.mul_apply, map_mul]
          rfl
      map_add' := by
        intro x y
        induction x, y using Germ.inductionOn₂ with
        | _ f g =>
          simp only [← Germ.coe_add, Germ.map₂_coe, Pi.add_apply, map_add]
          rfl }
    (fun a => Germ.coe_eq.mpr (Eventually.of_forall fun i => (σ i).commutes a))
  map_one' := by
    ext x
    induction x using Germ.inductionOn
    rfl
  map_mul' := by
    intro σ τ
    ext x
    induction x using Germ.inductionOn
    rfl

variable (D : Ultrafilter I)

/-- Evaluation of the action on a representative. -/
theorem germAction_apply (σ : I → Gal(Ω/K)) (x : I → Ω) :
    germAction D σ (Germ.coeRingHom D.toFilter x) =
      Germ.coeRingHom D.toFilter (fun j => σ j (x j)) := rfl

/-- A constant automorphism acts on constant germs as on the original field. -/
theorem germAction_constant (σ : Gal(Ω/K)) (a : Ω) :
    germAction D (fun _ => σ) (algebraMap Ω (Germ D.toFilter Ω) a) =
      algebraMap Ω (Germ D.toFilter Ω) (σ a) := rfl

/-- A coordinatewise automorphism fixes a ground-field germ. -/
theorem germAction_germMap (σ : I → Gal(Ω/K)) (x : Germ D.toFilter K) :
    germAction D σ (germMap D x) = germMap D x := by
  induction x using Germ.inductionOn with
  | _ f => exact Germ.coe_eq.mpr (Eventually.of_forall fun i => (σ i).commutes (f i))

/-- Galois descent for germs with index-dependent automorphisms. -/
theorem mem_germMap_iff_fixed [IsGalois K Ω] (x : Germ D.toFilter Ω) :
    x ∈ (germMap (K := K) (E := Ω) D).fieldRange ↔
      ∀ σ : I → Gal(Ω/K), germAction D σ x = x := by
  constructor
  · rintro ⟨y, rfl⟩ σ
    exact germAction_germMap D σ y
  · induction x using Germ.inductionOn with
    | _ f =>
      intro h
      have hfixed : ∀ᶠ i in D.toFilter, ∀ σ : Gal(Ω/K), σ (f i) = f i := by
        by_contra hn
        have he : ∀ᶠ i in D.toFilter, ∃ σ : Gal(Ω/K), σ (f i) ≠ f i :=
          (Ultrafilter.eventually_not.mpr hn).mono fun _ hi => not_forall.mp hi
        have hchoose (i : I) : ∃ σ : Gal(Ω/K),
            (∃ g : Gal(Ω/K), g (f i) ≠ f i) → σ (f i) ≠ f i := by
          by_cases hi : ∃ g : Gal(Ω/K), g (f i) ≠ f i
          · exact ⟨_, fun _ => hi.choose_spec⟩
          · exact ⟨1, fun hc => (hi hc).elim⟩
        choose σ hσ using hchoose
        obtain ⟨i, hi, hi'⟩ := (he.and (Germ.coe_eq.mp (h σ))).exists
        exact hσ i hi hi'
      have hmem : ∀ i, (∀ σ : Gal(Ω/K), σ (f i) = f i) →
          ∃ a : K, algebraMap K Ω a = f i :=
        fun i hi => (InfiniteGalois.mem_range_algebraMap_iff_fixed (f i)).mpr hi
      choose! a ha using hmem
      exact ⟨Germ.coeRingHom D.toFilter a, Germ.coe_eq.mpr (hfixed.mono ha)⟩

end

end HilbertianFields
