/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.UniversalData

/-! # Degree zero and comparison of the two divisor presentations -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicCurve

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

/-- Any point of the support would force positive rank over its image. -/
theorem I_eq_top_of_degree_zero {𝒞 S T : Scheme.{u}} {f : 𝒞 ⟶ S} {g : T ⟶ S}
    (D : RelEffCartierDiv f 0 g) : D.I = ⊤ := by
  have := D.isFinite
  have := D.flat
  apply D.I.support_eq_bot_iff.mp
  apply bot_unique
  intro x hx
  obtain ⟨z, rfl⟩ := D.I.range_subschemeι.ge hx
  have positive := (D.I.subschemeι ≫ pullback.snd f g).one_le_finrank_map z
  rw [D.finrank_eq] at positive
  omega

variable {k : Type u} [Field k] {C T T' : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of k)}
    {r : ℕ} {t : T ⟶ Spec (CommRingCat.of k)} {t' : T' ⟶ Spec (CommRingCat.of k)}

/-- Forget the local presentation witness. -/
noncomputable def toRelEffDivisor (D : RelEffCartierDiv c r t) : RelEffDivisor C c r T t :=
  (RelEffDivisor.relativeEquiv c r t).symm D

@[simp] lemma toRelEffDivisor_I (D : RelEffCartierDiv c r t) : D.toRelEffDivisor.I = D.I := rfl

lemma toRelEffDivisor_injective :
    Function.Injective (toRelEffDivisor (c := c) (r := r) (t := t)) :=
  (RelEffDivisor.relativeEquiv c r t).symm.injective

/-- Compatibility with callers supplying an explicit presentation witness. -/
noncomputable def ofRelEffDivisor (D : RelEffDivisor C c r T t)
    (h : LocallyOfFinitePresentation (D.I.subschemeι ≫ pullback.snd c t)) :
    RelEffCartierDiv c r t :=
  { RelEffDivisor.relativeEquiv c r t D with locallyOfFinitePresentation := h }

@[simp] lemma toRelEffDivisor_ofRelEffDivisor (D : RelEffDivisor C c r T t)
    (h : LocallyOfFinitePresentation (D.I.subschemeι ≫ pullback.snd c t)) :
    (ofRelEffDivisor D h).toRelEffDivisor = D :=
  (RelEffDivisor.relativeEquiv c r t).symm_apply_apply D

lemma toRelEffDivisor_pullbackAlong (D : RelEffCartierDiv c r t') (φ : T ⟶ T') (hφ : φ ≫ t' = t) :
    (D.pullbackAlong φ hφ).toRelEffDivisor = D.toRelEffDivisor.pullbackAlong φ hφ := rfl

end AlgebraicGeometry.RelEffCartierDiv
