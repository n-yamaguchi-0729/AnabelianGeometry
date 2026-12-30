/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.MultiplicativeGroup
public import Nyll.EtaleCohomology.Classical.FreeAbelianYoneda
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Category.Grp.AB
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.Sequence
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale

/-!
# Geometric local surjectivity in the actual étale Kummer sequence

The Stacks pointwise root theorem supplies a local lift of each unit.
Working with the original sections keeps the sheaf in the coefficient
universe of the scheme. The kernel of the power map gives the
roots-of-unity sheaf and the short exact Kummer sequence.
-/

@[expose] public section

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits Opposite
open CategoryTheory.Abelian

namespace EtaleCohomology

/-- Local roots through every point make the power map epic. -/
theorem etaleMultiplicativeGroupPower_epi (X : Scheme.{u}) {n : ℕ}
    (hn : 0 < n) (hnX : IsUnit (n : Γ(X, ⊤))) :
    Epi (etaleMultiplicativeGroupPower X n) := by
  have : Presheaf.IsLocallySurjective X.smallEtaleTopology
      (etaleMultiplicativeGroupPower X n).hom := by
    constructor
    intro V s
    let a := (etaleMultiplicativeGroupSectionsEquiv X V s).toMul
    let S : Sieve V := Presheaf.imageSieve (etaleMultiplicativeGroupPower X n).hom s
    have hS : S ∈ (X.smallPretopology
        (P := show MorphismProperty Scheme.{u} from @Etale)
        (Q := show MorphismProperty Scheme.{u} from @Etale)).toGrothendieck V := by
      apply (Scheme.mem_toGrothendieck_smallPretopology
        (P := show MorphismProperty Scheme.{u} from @Etale)
        (Q := show MorphismProperty Scheme.{u} from @Etale) V S).mpr
      intro x
      obtain ⟨Y, f, hf, b, ⟨y, hy⟩, hb⟩ :=
        Stacks.Kummer.exists_etale_pow_of_point X hn.ne' hnX V a x
      let W : X.Etale := Scheme.Etale.mk (f ≫ V.hom)
      let g : W ⟶ V := MorphismProperty.Over.homMk
        (P := show MorphismProperty Scheme.{u} from @Etale) (Q := ⊤) f rfl
      refine ⟨W, g, y, ?_, hf, hy⟩
      refine ⟨(etaleMultiplicativeGroupSectionsEquiv X W).symm (Additive.ofMul b), ?_⟩
      change Additive.ofMul (b ^ n) =
        Additive.ofMul (Units.map f.appTop.hom.toMonoidHom a)
      exact congrArg Additive.ofMul hb
    rw [← Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology
      X (le_refl _)] at hS
    exact hS
  infer_instance

/-- The actual roots-of-unity sheaf, as the kernel of the actual power map. -/
abbrev etaleRootsOfUnitySheaf (X : Scheme.{u}) (n : ℕ) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  kernel (etaleMultiplicativeGroupPower X n)

/-- The actual Kummer complex on the small étale site. -/
abbrev etaleKummerComplex (X : Scheme.{u}) (n : ℕ) :
    ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  ShortComplex.mk (kernel.ι (etaleMultiplicativeGroupPower X n))
    (etaleMultiplicativeGroupPower X n) (kernel.condition _)

/-- The actual Kummer sequence is short exact when n is invertible. -/
theorem etaleKummerComplex_shortExact (X : Scheme.{u}) {n : ℕ}
    (hn : 0 < n) (hnX : IsUnit (n : Γ(X, ⊤))) :
    (etaleKummerComplex X n).ShortExact := by
  have : Epi (etaleMultiplicativeGroupPower X n) :=
    etaleMultiplicativeGroupPower_epi X hn hnX
  unfold etaleKummerComplex
  exact { exact := ShortComplex.exact_kernel (etaleMultiplicativeGroupPower X n) }

end EtaleCohomology
