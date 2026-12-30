/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.FieldHilbert90
public import Nyll.EtaleCohomology.Classical.KummerSequence
public import Nyll.EtaleCohomology.Classical.MultiplicativeGroup
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Degree-two Kummer injectivity over fields

For an invertible exponent, geometric Hilbert 90 gives injectivity in degree
two in the Kummer sequence (Stacks Project, Section 59.28,
https://stacks.math.columbia.edu/tag/03PK).
-/

@[expose] public section

noncomputable section

universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Limits Opposite

namespace EtaleCohomology

/-- The actual Kummer inclusion induces the coefficient map on derived H2. -/
def etaleRootsOfUnityH2ToMultiplicativeGroup (X : Scheme.{u}) (n : ℕ) :
    Sheaf.H.{u} (etaleRootsOfUnitySheaf X n) 2 →+
      Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 2 :=
  (Ext.mk₀ (kernel.ι (etaleMultiplicativeGroupPower X n))).postcomp
    ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))) (add_zero 2)

/-- Geometric Hilbert 90 proves injectivity on actual derived H2, without
assuming a field/Galois or Brauer comparison. -/
theorem etaleRootsOfUnityH2ToMultiplicativeGroup_injective_of_field
    (K : Type u) [Field K] {n : ℕ}
    (hn : 0 < n) (hnK : IsUnit (n : Γ(Spec (.of K), ⊤))) :
    Function.Injective (etaleRootsOfUnityH2ToMultiplicativeGroup (Spec (.of K)) n) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp
  rw [AddSubgroup.eq_bot_iff_forall]
  intro a ha
  let X : Scheme.{u} := Spec (.of K)
  let Z : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
    (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))
  have hS : (etaleKummerComplex X n).ShortExact :=
    etaleKummerComplex_shortExact X hn hnK
  obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₁ Z hS a ha (n₀ := 1) rfl
  rw [etaleMultiplicativeGroup_H1_eq_zero_of_field K b, Ext.zero_comp] at hb
  exact hb.symm

end EtaleCohomology
