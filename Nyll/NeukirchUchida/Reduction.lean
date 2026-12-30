/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Gluing
public import Nyll.NeukirchUchida.Pointed

/-!
# Remaining existence problem in characteristic zero

Uniqueness is unconditional. It is enough to construct a representative
of each outer class, or a coherent equivariant system at finite levels.
-/

public section

namespace Nyll.NeukirchUchida

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero L] [Algebra.EssFiniteType ℚ K]
    [IsAlgClosure K A] [IsAlgClosure L B]

/-- The base condition and uniqueness both follow from the pointwise equation. -/
theorem pointed_iff_exists :
    Pointed K L A B ↔ ∀ φ : Gal(A/K) ≃ₜ* Gal(B/L), ∃ e : B ≃+* A,
      ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x)) := by
  refine ⟨fun h φ ↦ ⟨h.lift φ, h.apply φ⟩, fun h φ ↦ ?_⟩
  obtain ⟨e, he⟩ := h φ
  exact ⟨e, ⟨(existsUnique_baseEquiv φ e he).exists, he⟩,
    fun _ hf ↦ realization_unique φ hf.2 he⟩

/-- Surjectivity on outer classes suffices even for the pointed statement. -/
theorem pointed_iff_toOuter_surjective :
    Pointed K L A B ↔ Function.Surjective (toOuter (K := K) (L := L) A B) := by
  refine ⟨fun h ↦ h.outerEquiv.surjective, fun h ↦ pointed_iff_exists.mpr fun φ ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := h (Quotient.mk _ φ)
  obtain ⟨a, ha⟩ := Quotient.exact hτ
  let e := IsAlgClosure.equivOfEquiv B A τ
  refine ⟨a.symm.toRingEquiv.trans e, fun g x ↦ ?_⟩
  have he : a (e.symm (g (e (a.symm x)))) = φ g (a (a.symm x)) :=
    DFunLike.congr_fun (ha g) (a.symm x)
  rw [a.apply_symm_apply] at he
  exact he.symm

/-- An equivalent finite-level formulation. Test restriction and equivariance
where both arguments belong to a common level. -/
theorem pointed_iff_finite_levels :
    Pointed K L A B ↔ ∀ φ : Gal(A/K) ≃ₜ* Gal(B/L),
      ∃ f : ∀ H : OpenSubgroup Gal(A/K), imageFixedField φ H ≃+* fixedField H.toSubgroup,
        (∀ H J, H ≤ J → ∀ x : imageFixedField φ J, ∀ y : imageFixedField φ H,
          (x : B) = y → (f J x : A) = f H y) ∧
        ∀ H (g : Gal(A/K)) (x y : imageFixedField φ H), φ g x = y → g (f H x) = f H y := by
  rw [pointed_iff_exists]
  constructor
  · intro h φ
    obtain ⟨e, he⟩ := h φ
    refine ⟨fun H ↦ fixedFieldEquiv φ e he H.toSubgroup, ?_, ?_⟩
    · exact fun _ _ _ _ _ hxy ↦ congrArg e hxy
    · exact fun _ g x _ hxy ↦ e.symm_apply_eq.mp ((he g x).symm.trans hxy)
  intro h φ
  obtain ⟨f, hres, hact⟩ := h φ
  obtain ⟨e, ⟨-, he⟩, -⟩ := existsUnique_glue φ f hres hact
  exact ⟨e, he⟩

/-- The absolute Galois group is centerless. -/
theorem center_eq_bot : Subgroup.center Gal(A/K) = ⊥ := by
  refine eq_bot_iff.mpr fun g hg ↦ ?_
  have he := centralizer_eq_refl (K := K) g.toRingEquiv
    (fun f x ↦ DFunLike.congr_fun (Subgroup.mem_center_iff.mp hg f).symm x)
  exact Subgroup.mem_bot.mpr (AlgEquiv.ext fun x ↦ DFunLike.congr_fun he x)

end Nyll.NeukirchUchida
