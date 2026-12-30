/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.MarkedPoleNormalizedSectionLinear

/-! # Pullback preserves the actual bounded-pole span -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.Modules
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AnabelianGeometry.WeightFiltration

namespace AlgebraicCurves.RelativeDivisors

universe u

/-- A morphism identifying the two pole divisors sends every normalized
section into the span of the target normalized section basis. -/
theorem markedPoleSectionFunction_pullback_mem_span
    {K B : Type u} [CommRing K] {X Y : Scheme.{u}}
    (c : Y ⟶ Spec (.of K)) (φ : Y ⟶ X)
    {I : X.IdealSheafData} {J : Y.IdealSheafData}
    (hI : I.IsInvertible) (hJ : J.IsInvertible) (hIJ : I.comap φ = J) :
    let : Module K Γ(J.invModule, ⊤) := moduleSectionsOfHom c J.invModule ⊤
    let : Algebra K Γ(Y, J.supportComplement) := algebraOfHom c J.supportComplement
    ∀ (b : Module.Basis B K Γ(J.invModule, ⊤)) (s : Γ(I.invModule, ⊤)),
      φ.appLE I.supportComplement J.supportComplement
          (markedPoleComplement_baseChange_le φ hIJ) (markedPoleSectionFunction I hI s) ∈
        Submodule.span K (Set.range (fun i => markedPoleSectionFunction J hJ (b i))) := by
  intro moduleStructure algebraStructure b s
  obtain ⟨e, he⟩ := Scheme.Modules.exists_invModuleIso_pullback_preserving_section φ hI hJ hIJ
  let x := e.hom.app ⊤ (Scheme.Modules.pullbackLocalSection φ s)
  rw [← markedPoleSectionFunction_baseChange φ hI hJ hIJ e he s]
  let norm := markedPoleSectionLinear c J hJ
  change norm x ∈ Submodule.span K (Set.range (norm ∘ b))
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq]
  exact Submodule.mem_map_of_mem Submodule.mem_top

end AlgebraicCurves.RelativeDivisors
