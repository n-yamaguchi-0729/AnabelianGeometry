/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivSum
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.RelEffCartierDivFunctor

/-! # The base represents the degree-zero divisor functor -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

theorem isUniversal_empty {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) :
    (RelEffCartierDiv.empty f (𝟙 S)).IsUniversal := by
  intro T g D
  let q : {ψ : T ⟶ S // ψ ≫ 𝟙 S = g} := ⟨g, Category.comp_id g⟩
  refine ⟨q, ?_, fun ψ _ => Subtype.ext ((cancel_mono (𝟙 S)).mp (ψ.property.trans q.property.symm))⟩
  have e : (empty f (𝟙 S)).pullbackAlong q.val q.property = D := Subsingleton.elim _ _
  exact e ▸ pullsBackOver_pullbackAlong (empty f (𝟙 S)) q.val q.property

end AlgebraicGeometry.RelEffCartierDiv
