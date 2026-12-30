/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.LevelIso
public import Nyll.NeukirchUchida.KummerMap.Coefficients

/-! # Restriction of Kummer data to the absolute groups at an open level -/

@[expose] public section

namespace Nyll.NeukirchUchida.KummerMap

open Detection Horizontal

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsGalois K A] [IsGalois L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {H : OpenSubgroup Gal(A/K)}

/-- Restrict a coherent system to the absolute Galois groups at any open level. -/
noncomputable def Coefficients.level (c : Coefficients φ) (H : OpenSubgroup Gal(A/K)) :
    Coefficients (levelIso φ H) where
  roots := c.roots
  equivariant := by
    intro n _ g _ ζ
    exact c.equivariant n (openGroupEquiv H g).val trivial ζ
  coherent := fun d ↦ c.coherent d

variable {n : ℕ} {χ : rootsOfUnity n B ≃* rootsOfUnity n A} {x : B} {y : A}

/-- Passing to the absolute groups at the level preserves and reflects the
radical relation, with the same two radical witnesses. -/
theorem rel_level_iff : Rel (levelIso φ H) ⊤ χ x y ↔ Rel φ H χ x y := by
  constructor
  · rintro ⟨u, v, hu, hv, hp⟩
    refine ⟨u, v, hu, hv, fun g hg ↦ ?_⟩
    obtain ⟨s, hs⟩ := (openGroupEquiv H).surjective ⟨g, hg⟩
    have he : (openGroupEquiv H s).val = g := congrArg Subtype.val hs
    rw [← he]
    exact hp s trivial
  · rintro ⟨u, v, hu, hv, hp⟩
    exact ⟨u, v, hu, hv, fun g _ ↦ hp (openGroupEquiv H g).val (openGroupEquiv H g).property⟩

end Nyll.NeukirchUchida.KummerMap
