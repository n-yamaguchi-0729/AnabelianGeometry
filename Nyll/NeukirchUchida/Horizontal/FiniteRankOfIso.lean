/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.FinitelyGenerated
public import Nyll.NeukirchUchida.Horizontal.FiniteRankAt

/-! # Simultaneous representatives at every open level -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IntermediateField KummerMap

variable {K L A B Ω : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero L]
    [IsAlgClosure K A] [IsAlgClosure L B]
    [Algebra.EssFiniteType ℚ K] [Algebra.EssFiniteType ℚ L]
    [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]

/-- At any open level the reconstructed lift gives one representative
for all exponents. The cyclic group it generates witnesses finite rank.
This also works in dimension zero and without adjoining roots of unity. -/
theorem finiteRankAt_of_iso (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (j : Ω →+* B)
    (U : OpenSubgroup Gal(A/K)) : FiniteRankAt φ j U := by
  let F := fixedField U.toSubgroup
  let D := imageFixedField φ U
  have : IsAlgClosure F A := ⟨IsAlgClosure.isAlgClosed K,
    Algebra.IsAlgebraic.tower_top (K := K) F⟩
  have : IsAlgClosure D B := ⟨IsAlgClosure.isAlgClosed L,
    Algebra.IsAlgebraic.tower_top (K := L) D⟩
  let ψ := levelIso φ U
  let P := pointed_finitelyGenerated K L A B
  let e := P.lift φ
  have he (g : Gal(A/F)) (b : B) : ψ g b = e.symm (g (e b)) :=
    P.apply φ (Detection.openGroupEquiv U g).val b
  let i := e.toRingHom.comp j
  have h := aligned_of_realization ψ j e he
  refine ⟨i, h, fun H x ↦ ?_⟩
  have hr (n : ℕ) [NeZero n] (ζ : rootsOfUnity n B) :
      (compareRoots i j n ζ).val.val = e ζ.val.val := by
    obtain ⟨u, rfl⟩ := (constantRoots j n).surjective ζ
    rw [compareRoots, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    rfl
  let y := Units.map (fixedFieldEquiv ψ e he H.toSubgroup).toRingHom.toMonoidHom x
  refine ⟨Submodule.span ℤ {Additive.ofMul y}, Submodule.fg_span_singleton _, fun n hn ↦ ?_⟩
  refine ⟨⟨_, Submodule.subset_span (Set.mem_singleton _)⟩, 1, ?_⟩
  rw [map_one, one_mul]
  exact class_of_realization ψ H e he _ (h.equivariant H) hr x n hn

end Nyll.NeukirchUchida.Horizontal
