/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ArithmeticSpecializationSquares

/-! # Arithmetic comparison along a chosen chain of specializations -/

@[expose] public section

open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

variable {d : ℕ} {Γ G H : Fin (d + 1) → Type*}
  [∀ i, Group (Γ i)] [∀ i, Group (G i)] [∀ i, Group (H i)]
  [∀ i, TopologicalSpace (G i)] [∀ i, TopologicalSpace (H i)]
  {p : ∀ i, G i →* Γ i} {q : ∀ i, H i →* Γ i}

/-- Chosen one-step specializations extend an arithmetic comparison at the generic
point to coherent comparisons at every stage of the chain. -/
theorem exists_arithmeticSpecializations_along_chain
    (s : ∀ i : Fin d, (p i.castSucc).ker →ₜ* (p i.succ).ker)
    (t : ∀ i : Fin d, (q i.castSucc).ker →ₜ* (q i.succ).ker)
    (e : OverQuotientEquiv (p 0) (q 0))
    (h : ∀ (i : Fin d) (a : OverQuotientEquiv (p i.castSucc) (q i.castSucc)),
      ∃ b : OverQuotientEquiv (p i.succ) (q i.succ), IsArithmeticSpecialization (s i) (t i) a b) :
    ∃ f : ∀ i, OverQuotientEquiv (p i) (q i),
      f 0 = e ∧ ∀ i : Fin d, IsArithmeticSpecialization (s i) (t i) (f i.castSucc) (f i.succ) := by
  classical
  let f : ∀ i, OverQuotientEquiv (p i) (q i) :=
    Fin.induction e (fun i a => (h i a).choose)
  refine ⟨f, ?_, fun i => ?_⟩
  · rfl
  · simpa only [f, Fin.induction_succ] using (h i (f i.castSucc)).choose_spec

/-- The resulting comparison at each stage is unique for fixed specialization maps. -/
theorem arithmeticSpecializations_along_chain_unique
    {s : ∀ i : Fin d, (p i.castSucc).ker →ₜ* (p i.succ).ker}
    {t : ∀ i : Fin d, (q i.castSucc).ker →ₜ* (q i.succ).ker}
    {f g : ∀ i, OverQuotientEquiv (p i) (q i)}
    (h₀ : f 0 = g 0)
    (hf : ∀ i : Fin d, IsArithmeticSpecialization (s i) (t i) (f i.castSucc) (f i.succ))
    (hg : ∀ i : Fin d, IsArithmeticSpecialization (s i) (t i) (g i.castSucc) (g i.succ))
    (hs : ∀ i, Function.Surjective (s i))
    (hc : ∀ i : Fin d, Subgroup.center (q i.succ).ker = ⊥) :
    f = g := by
  funext i
  refine Fin.induction h₀ (fun j hj => ?_) i
  exact (hf j).unique (hj.symm ▸ hg j) (hs j) (hc j)

/-- Changing the initial comparison by geometric conjugation changes each
specialized comparison by geometric conjugation. -/
theorem arithmeticSpecializations_along_chain_geometricInnerRelated
    [∀ i, IsTopologicalGroup (H i)]
    {s : ∀ i : Fin d, (p i.castSucc).ker →ₜ* (p i.succ).ker}
    {t : ∀ i : Fin d, (q i.castSucc).ker →ₜ* (q i.succ).ker}
    {f g : ∀ i, OverQuotientEquiv (p i) (q i)}
    (h₀ : GeometricInnerRelated (f 0) (g 0))
    (hf : ∀ i : Fin d, IsArithmeticSpecialization (s i) (t i) (f i.castSucc) (f i.succ))
    (hg : ∀ i : Fin d, IsArithmeticSpecialization (s i) (t i) (g i.castSucc) (g i.succ))
    (hs : ∀ i, Function.Surjective (s i))
    (hc : ∀ i : Fin d, Subgroup.center (q i.succ).ker = ⊥) :
    ∀ i, GeometricInnerRelated (f i) (g i) :=
  Fin.induction h₀ (fun i hi => (hf i).geometricInnerRelated (hg i) (hs i) (hc i) hi)

end AnabelianGeometry.WeightFiltration
