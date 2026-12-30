/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Diamond.Commutator
public import Nyll.GaloisCohomology.HilbertianFields.Diamond.Separation

/-!
# Descent from the three translated equations

The three translated equations are separable over the field of remainders.
The commutator argument recovers the original solution from their solutions
and the full tuple. Independence then removes the auxiliary variables.
-/

@[expose] public section

namespace HilbertianFields.Diamond

open IntermediateField Filter

variable {K Ω ι I : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  {M : IntermediateField K Ω} {H J : Subgroup Gal(Ω/K)} [H.Normal] [J.Normal]
  {u v : Gal(Ω/K)} {D : Ultrafilter I}

/-- Once the three translates of the evaluation parameters are in the
complement, the solution over the intermediate field is rational over
the enlarged constants. -/
theorem mem_adjoin_of_translates [Infinite Ω]
    (hsub : H ⊓ J ≤ M.fixingSubgroup) (hu : u ∈ H) (hv : v ∈ J)
    {x : ι × Fin 4 → Germ D.toFilter K} (hx : IsHilbertPoint K x)
    (m : M) (L : IntermediateField Ω (Germ D.toFilter Ω))
    (hi : AlgebraicIndependent L (cubicValue (germMap (K := K) (E := Ω) D ∘ x) (m : Ω)))
    (huL : ∀ i, cubicValue (germMap (K := K) (E := Ω) D ∘ x) (u m) i ∈ L)
    (hvL : ∀ i, cubicValue (germMap (K := K) (E := Ω) D ∘ x) (v m) i ∈ L)
    (huvL : ∀ i, cubicValue (germMap (K := K) (E := Ω) D ∘ x) (u (v m)) i ∈ L)
    (hX : ∀ j, (germMap (K := K) (E := Ω) D ∘ x) j ∈ L ⊔ adjoin Ω
      (Set.range (cubicValue (germMap (K := K) (E := Ω) D ∘ x) (m : Ω))))
    (z : Germ D.toFilter M)
    (hz : IsSeparable (adjoin (E := Germ D.toFilter Ω) M
      (Set.range (cubicValue (germMap (K := K) (E := Ω) D ∘ x) (m : Ω))))
      (germMap (E := Ω) D z)) :
    germMap (E := Ω) D z ∈ adjoin Ω
      (Set.range (cubicValue (germMap (K := K) (E := Ω) D ∘ x) (m : Ω))) := by
  let X := germMap (E := Ω) D ∘ x
  let y := cubicValue X (m : Ω)
  let A := adjoin K (Set.range X)
  let Y := adjoin Ω (Set.range y)
  let S := (separableClosure L (Germ D.toFilter Ω)).restrictScalars Ω
  let b := germMap (E := Ω) D z
  have hm := Algebra.IsSeparable.isSeparable K (m : Ω)
  have hb : IsSeparable A b := isSeparable_of_parameters (M := M) (y := y) A 1
    (cubicValue_mem_separableClosure x hm) hz
  have ht := mem_adjoin_translates hsub hu hv hx z hb
  have htrans (σ : Gal(Ω/K)) (hσ : ∀ i, cubicValue X (σ m) i ∈ L) :
      germAction D (fun _ => σ) b ∈ S := by
    refine translate_mem_separableClosure (K := K) (M := M) (y := y) L
      (germAction D (fun _ => σ)) ?_ hz
    intro j
    unfold y X
    rw [germAction_cubicValue]
    exact hσ j
  have hsy : IsSeparable Y b := mem_separableClosure_iff.mp
    (translate_mem_separableClosure (K := K) (M := M) (y := y) Y 1
      (fun j => subset_adjoin Ω _ (Set.mem_range_self j)) hz)
  refine mem_adjoin_of_complement L hi ?_ hsy
  let T := S ⊔ Y
  have hL : L ≤ S := fun a ha =>
    (separableClosure L (Germ D.toFilter Ω)).algebraMap_mem (⟨a, ha⟩ : L)
  have hA : A ≤ T.restrictScalars K := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨j, rfl⟩
    exact (show L ⊔ Y ≤ T from sup_le_sup hL le_rfl) (hX j)
  refine mem_of_adjoin_mem hA ?_ ht
  have hST : S ≤ T := le_sup_left
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hST (htrans u huL), hST (htrans v hvL), hST (htrans (u * v) huvL)⟩

end HilbertianFields.Diamond
