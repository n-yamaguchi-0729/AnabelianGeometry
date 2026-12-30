/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Inseparable.PurelyInseparable
public import Nyll.GaloisCohomology.HilbertianFields.Galois.FiniteExtension

/-!
# Algebraic extensions of finite separable degree

Factor the given extension into a finite separable extension followed by
a purely inseparable extension. Both steps preserve the original tuple of
germs. See Fried–Jarden, Proposition 13.3.3.
-/

@[expose] public section

namespace HilbertianFields

open Filter IntermediateField

universe u v

variable {K : Type u} [Field K] {I ι : Type*} {D : Ultrafilter I}
  {x : ι → Germ D.toFilter K}

/-- In an algebraic extension of finite separable degree the original
tuple of germs is still a Hilbert point. -/
theorem IsHilbertPoint.finite_sepDegree (hx : IsHilbertPoint K x)
    (L : Type v) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (h : Field.sepDegree K L < Cardinal.aleph0) :
    IsHilbertPoint L (germMap (E := L) D ∘ x) := by
  let S := separableClosure K L
  have : FiniteDimensional K S := Module.rank_lt_aleph0_iff.mp h
  have hy := (hx.finite_extension S).purely_inseparable L
  have he : germMap (K := S) (E := L) D ∘ (germMap (K := K) D ∘ x) =
      germMap (K := K) D ∘ x := funext fun j ↦ germMap_tower (L := S) D (x j)
  exact he ▸ hy

/-- Preservation of Hilbert points under finite extensions, including
inseparable extensions. -/
theorem IsHilbertPoint.of_finiteDimensional (hx : IsHilbertPoint K x)
    (L : Type v) [Field L] [Algebra K L] [FiniteDimensional K L] :
    IsHilbertPoint L (germMap (E := L) D ∘ x) :=
  hx.finite_sepDegree L ((Field.sepDegree_le_rank K L).trans_lt (Module.rank_lt_aleph0 K L))

/-- Fried–Jarden, Proposition 13.3.3. Hilbertianity ascends through
algebraic extensions of finite separable degree. -/
theorem IsHilbertian.finite_sepDegree (hK : IsHilbertian K)
    (L : Type v) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (h : Field.sepDegree K L < Cardinal.aleph0) : IsHilbertian L := by
  apply isHilbertian_of_exists_hilbertPoint.{v, u}
  intro σ _
  obtain ⟨U, hy⟩ := hK.exists_hilbertPoint σ
  exact ⟨σ → K, U, fun j ↦ algebraMap K L ∘ j, hy.finite_sepDegree L h⟩

/-- A purely inseparable extension of a Hilbertian field is Hilbertian. -/
theorem IsHilbertian.purely_inseparable (hK : IsHilbertian K)
    (L : Type v) [Field L] [Algebra K L] [IsPurelyInseparable K L] : IsHilbertian L := by
  apply hK.finite_sepDegree L
  rw [IsPurelyInseparable.sepDegree_eq_one K L]
  exact Cardinal.one_lt_aleph0

/-- Every finite extension of a Hilbertian field is Hilbertian. -/
theorem IsHilbertian.of_finiteDimensional (hK : IsHilbertian K)
    (L : Type v) [Field L] [Algebra K L] [FiniteDimensional K L] : IsHilbertian L :=
  hK.finite_sepDegree L ((Field.sepDegree_le_rank K L).trans_lt (Module.rank_lt_aleph0 K L))

end HilbertianFields
