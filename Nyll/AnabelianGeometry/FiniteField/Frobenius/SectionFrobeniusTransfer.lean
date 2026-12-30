/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Frobenius.SectionFrobeniusEquivalence
public import Nyll.ProCGroups.Abelian.CyclicQuotientTransfer

/-! # Frobenius and transfer of section classes -/

public section

open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Generation
open ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe u

variable (k κ : Type u) [Field k] [Fintype k] [Field κ] [Algebra k κ]
  [Algebra.IsAlgebraic k κ] [IsAlgClosed κ]
  {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  (π : P →ₜ* Gal(κ/k))

local notation "Frob" => FiniteField.frobeniusAlgEquivOfAlgebraic k κ
local notation "FrobTop" => (⟨Frob, by trivial⟩ : (⊤ : OpenSubgroup Gal(κ/k)))

/-- For a constant arithmetic cover, transfer of a section's abelianized
Frobenius is the abelianized evaluation at the Frobenius of the cover.
The cover subgroup contains the full geometric kernel. -/
theorem transfer_section_frobenius
    (N : OpenNormalSubgroup P) [Finite (P ⧸ (N : Subgroup P))]
    (hN : π.toMonoidHom.ker ≤ (N : Subgroup P))
    (s : ArithmeticSection π (⊤ : OpenSubgroup Gal(κ/k))) :
    let n := Nat.card (P ⧸ (N : Subgroup P))
    ∃ hF : s.hom (FrobTop ^ n) ∈ (N : Subgroup P),
      openNormalTransferTopologicalAbelianization N
        (TopologicalAbelianization.mk P (s.hom FrobTop)) =
        TopologicalAbelianization.mk (N : Subgroup P) ⟨_, hF⟩ := by
  intro n
  let S := (N : Subgroup P)
  let p : P →ₜ* P ⧸ S := ⟨QuotientGroup.mk' S, QuotientGroup.continuous_mk⟩
  let pS := p.comp s.hom
  have hsurj : Function.Surjective pS := by
    intro z
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective S z
    let γ : (⊤ : OpenSubgroup Gal(κ/k)) := ⟨π a, by trivial⟩
    refine ⟨γ, ?_⟩
    change QuotientGroup.mk (s.hom γ) = QuotientGroup.mk a
    rw [QuotientGroup.eq_iff_div_mem]
    apply hN
    change π (s.hom γ / a) = 1
    rw [map_div, s.over γ]
    exact div_self' _
  let : IsTopologicalGroup (⊤ : OpenSubgroup Gal(κ/k)) :=
    inferInstanceAs (IsTopologicalGroup ↥((⊤ : OpenSubgroup Gal(κ/k)).toSubgroup))
  let : DiscreteTopology (P ⧸ S) := QuotientGroup.discreteTopology N.isOpen
  have hgen : Subgroup.zpowers (p (s.hom FrobTop)) = ⊤ := by
    apply (Subgroup.zpowers (p (s.hom FrobTop))).eq_top_iff'.mpr
    intro z
    obtain ⟨γ, rfl⟩ := hsurj z
    exact map_mem_zpowers_of_topologicallyGenerates_singleton pS
      (frobeniusTop_topologicallyGenerates k κ)
  obtain ⟨hF, hV⟩ := openNormalTransferTopologicalAbelianization_eq_pow_of_generator N
    (s.hom FrobTop) hgen
  have he : s.hom (FrobTop ^ n) = (s.hom FrobTop) ^ n := map_pow s.hom FrobTop n
  refine ⟨he ▸ hF, ?_⟩
  exact hV.trans (congrArg (TopologicalAbelianization.mk S) (Subtype.ext he.symm))

end AnabelianGeometry.FiniteField.ArithmeticSection
