/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelGenusSum
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.FiniteAbelDifferences
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PrincipalPic0Hom
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ProperAbelGraphDiscrepancy
public import Nyll.JacobianVarieties.Picard.TranslatedAbelPoints

/-!
# Persistence of an algebraic correspondence through an Abel graph

A bijection preserving principal divisors permutes the pointed Abel classes
through a homomorphism on the original Picard groups. If its graph is covered
up to finitely many pairs by finite correspondences, each correspondence
meeting the graph infinitely often agrees with it cofinitely in genus at least
two. No compatibility with open sets on a product is imposed on the bijection.
-/

public section

open AlgebraicCurve AlgebraicCurve.Divisor AnabelianGeometry.FunctionField Filter
open JacobianVarieties.Picard

namespace AnabelianGeometry.FiniteField

universe u

variable {K F G : Type u} [Field K] [IsAlgClosed K]
  [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
  [Field G] [Algebra K G] [IsCurveOver K G] [Algebra.EssFiniteType K G]

/-- A finite separable correspondence meeting the graph in infinitely
many points agrees with it on a cofinite set. -/
theorem graphPersistence_of_principal (hg : 2 ≤ genusFF K G)
    (e : Place K F ≃ Place K G)
    (he : ∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal)
    (hcov : CoveredByCorrespondences e) : GraphPersistence e := by
  obtain ⟨M⟩ := nonempty_model_of_curve K F
  obtain ⟨N⟩ := nonempty_model_of_curve K G
  obtain ⟨p⟩ := M.nonempty_place
  have hp := IsCurveOver.deg_eq_one_of_isAlgClosed p
  have hq := IsCurveOver.deg_eq_one_of_isAlgClosed (e p)
  obtain ⟨φ, hφ⟩ := exists_pic0Hom_of_principal e he p
  obtain ⟨J, j, -, hj, a, m, hm, ha, hx⟩ := exists_pic0_translatedAbelPoints M p
  obtain ⟨H, h, -, hh, b, n, hn, hb, hy⟩ := exists_pic0_translatedAbelPoints N (e p)
  intro L _ _ _ _ f g hf hg' hfin hgin _ _ hfreq
  obtain ⟨S, hs, hs'⟩ := finite_abel_discrepancies_of_graph_cover M N a b
    (Pic0.placeDifference p hp) (Pic0.placeDifference (e p) hq) hx hy
    m n hm hn ha hb e φ hφ hcov (genusFF K F) (exists_genus_tuple_of_pic0 p hp)
    (exists_finite_genus_tuple_fiber p hp) f g hf hg' hfin hgin hfreq
  exact eventually_eq_of_finite_abel_differences hg (e p) e f g hf hg'
    ⟨S, hs, Eventually.of_forall hs'⟩

end AnabelianGeometry.FiniteField
