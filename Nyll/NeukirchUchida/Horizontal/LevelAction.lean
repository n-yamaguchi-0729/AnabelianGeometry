/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.PreservesLevels

/-! # The action induced by a level-preserving equivalence -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IntermediateField KummerMap

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)}

/-- Conjugate the Galois action by the field isomorphism and pull back
along the specified group isomorphism. The resulting injective homomorphism
preserves each open subgroup. -/
theorem PreservesLevels.action [IsGalois L B] {e : B ≃+* A} (h : PreservesLevels φ e) :
    ∃ θ : Gal(A/K) →* Gal(A/K), Function.Injective θ ∧
      (∀ (H : OpenSubgroup Gal(A/K)) (g : Gal(A/K)), g ∈ H → θ g ∈ H) ∧
      ∀ (g : Gal(A/K)) (b : B), φ (θ g) b = e.symm (g (e b)) := by
  have hfix (H : OpenSubgroup Gal(A/K)) (g : Gal(A/K)) (hg : g ∈ H)
      (b : B) (hb : b ∈ imageFixedField φ H) : e.symm (g (e b)) = b :=
    e.symm_apply_eq.mpr ((mem_fixedField_iff _ _).mp (h H b hb) g hg)
  let ψ : Gal(A/K) →* Gal(B/L) := {
    toFun g := AlgEquiv.ofCommutes (e.trans (g.toRingEquiv.trans e.symm)) fun l ↦
      hfix ⊤ g (by trivial) (algebraMap L B l) ((imageFixedField φ ⊤).algebraMap_mem l)
    map_one' := by
      ext b
      exact e.symm_apply_apply b
    map_mul' g t := by
      ext b
      exact congrArg (fun y ↦ e.symm (g y)) (e.apply_symm_apply (t (e b))).symm }
  let θ := φ.symm.toMulEquiv.toMonoidHom.comp ψ
  have hθ (g) : φ (θ g) = ψ g := φ.apply_symm_apply _
  refine ⟨θ, ?_, ?_, fun g b ↦ by rw [hθ]; rfl⟩
  · intro g t he
    have hgt := (hθ g).symm.trans ((congrArg φ he).trans (hθ t))
    ext a
    obtain ⟨b, rfl⟩ := e.surjective a
    exact e.symm.injective (DFunLike.congr_fun hgt b)
  intro H g hg
  have hm : ψ g ∈ (imageFixedField φ H).fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mpr (hfix H g hg)
  have he : (imageFixedField φ H).fixingSubgroup = (target φ H).toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, (target φ H).isClosed⟩
  obtain ⟨t, ht, he'⟩ := he.le hm
  exact (φ.injective (he'.trans (hθ g).symm)) ▸ ht

/-- Intersect the open stabilizers of all elements of the fixed field. -/
theorem mem_closed_of_preserves_open [IsGalois K A] {g t : Gal(A/K)}
    (h : ∀ H : OpenSubgroup Gal(A/K), g ∈ H → t ∈ H)
    {S : Subgroup Gal(A/K)} (hs : IsClosed (S : Set Gal(A/K))) (hg : g ∈ S) : t ∈ S := by
  have he : (fixedField S).fixingSubgroup = S :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨S, hs⟩
  rw [← he, IntermediateField.mem_fixingSubgroup_iff]
  intro a ha
  exact h ⟨MulAction.stabilizer Gal(A/K) a, stabilizer_isOpen_of_isIntegral a⟩
    ((mem_fixedField_iff _ _).mp ha g hg)

end Nyll.NeukirchUchida.Horizontal
