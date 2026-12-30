/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Sites.Small
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Nyll.EtaleCohomology.Classical.FieldKummer
public import Nyll.EtaleCohomology.Classical.KummerSequence
public import Nyll.EtaleCohomology.Classical.MultiplicativeGroup
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The degree-two Kummer kernel from actual sheaf cohomology

For an invertible exponent, the quotient of the original H¹(Gm) by n
identifies with the kernel of the original coefficient map H²(μn) → H²(Gm).
The equivalence is induced by the actual connecting homomorphism. No Picard
comparison or vanishing of H²(Gm) is assumed here.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Limits

namespace EtaleCohomology

private theorem apply_eq_zero_of_comp_zero {A B C : Type u}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] {f : A →+ B} {g : B →+ C}
    (h : AddCommGrpCat.ofHom f ≫ AddCommGrpCat.ofHom g = 0) (a : A) :
    g (f a) = 0 :=
  ConcreteCategory.congr_hom h a

private theorem cohomology_power_apply
    (X : Scheme.{u}) (n i : ℕ)
    (a : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) i) :
    Sheaf.H.map (etaleMultiplicativeGroupPower X n) i a = n • a := by
  change ((Sheaf.functorH X.smallEtaleTopology i).map
    (n • 𝟙 (etaleMultiplicativeGroupSheaf X))) a = n • a
  rw [(Sheaf.functorH X.smallEtaleTopology i).map_nsmul,
    (Sheaf.functorH X.smallEtaleTopology i).map_id]
  rfl

/-- The degree-one Kummer boundary vanishes exactly on classes divisible by the exponent. -/
theorem kummerBoundary_one_eq_zero_iff
    (X : Scheme.{u}) {n : ℕ} (hn : 0 < n)
    (hnX : IsUnit (n : Γ(X, ⊤)))
    (a : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1) :
    Sheaf.H.δ (etaleKummerComplex_shortExact X hn hnX) 1 2 rfl a = 0 ↔
      ∃ b : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1, n • b = a := by
  let hS := etaleKummerComplex_shortExact X hn hnX
  constructor
  · intro ha
    obtain ⟨b, hb⟩ := Sheaf.H.longSequence_exact₃ hS a rfl ha
    exact ⟨b, (cohomology_power_apply X n 1 b).symm.trans hb⟩
  · rintro ⟨b, rfl⟩
    rw [← cohomology_power_apply X n 1 b]
    have hz : AddCommGrpCat.ofHom (Sheaf.H.map (etaleKummerComplex X n).g 1) ≫
        AddCommGrpCat.ofHom (Sheaf.H.δ hS 1 2 rfl) = 0 :=
      (Sheaf.H.longSequence_exact hS 1 2 rfl).zero 1
    exact apply_eq_zero_of_comp_zero hz b

/-- The degree-one Kummer boundary lies in the kernel of the original coefficient map. -/
theorem kummerBoundary_one_mem_kernel
    (X : Scheme.{u}) {n : ℕ} (hn : 0 < n)
    (hnX : IsUnit (n : Γ(X, ⊤)))
    (a : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1) :
    Sheaf.H.δ (etaleKummerComplex_shortExact X hn hnX) 1 2 rfl a ∈
      (etaleRootsOfUnityH2ToMultiplicativeGroup X n).ker := by
  let hS := etaleKummerComplex_shortExact X hn hnX
  have hz : AddCommGrpCat.ofHom (Sheaf.H.δ hS 1 2 rfl) ≫
      AddCommGrpCat.ofHom (Sheaf.H.map (etaleKummerComplex X n).f 2) = 0 :=
    (Sheaf.H.longSequence_exact hS 1 2 rfl).zero 2
  exact apply_eq_zero_of_comp_zero hz a

/-- The connecting map induces the isomorphism from the quotient by multiples
of the exponent to the kernel of the next map in an exact sequence. -/
def quotientNsmulEquivKernelOfExact {A B C : Type u}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (n : ℕ) (δ : A →+ B) (ι : B →+ C)
    (hker : ∀ a, δ a = 0 ↔ ∃ b : A, n • b = a)
    (hzero : ∀ a, δ a ∈ ι.ker) (hlift : ∀ b, ι b = 0 → ∃ a, δ a = b) :
    (A ⧸ (nsmulAddMonoidHom n : A →+ A).range) ≃+ ι.ker := by
  refine QuotientAddGroup.liftEquiv _ (φ := δ.codRestrict _ hzero) ?_ ?_
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := hlift b hb
    exact ⟨a, Subtype.ext ha⟩
  · rw [AddMonoidHom.ker_codRestrict]
    exact SetLike.ext fun a => (hker a).symm

/-- The actual Kummer boundary identifies H¹(Gm)/n with the kernel of the
actual coefficient homomorphism H²(μn) → H²(Gm). -/
def etaleKummerH1QuotientEquivH2Kernel
    (X : Scheme.{u}) {n : ℕ} (hn : 0 < n)
    (hnX : IsUnit (n : Γ(X, ⊤))) :
    (Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1 ⧸
      (nsmulAddMonoidHom n :
        Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1 →+
          Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1).range) ≃+
      (etaleRootsOfUnityH2ToMultiplicativeGroup X n).ker := by
  let hS := etaleKummerComplex_shortExact X hn hnX
  exact quotientNsmulEquivKernelOfExact n (Sheaf.H.δ hS 1 2 rfl)
    (etaleRootsOfUnityH2ToMultiplicativeGroup X n)
    (kummerBoundary_one_eq_zero_iff X hn hnX)
    (kummerBoundary_one_mem_kernel X hn hnX)
    (fun b hb => Sheaf.H.longSequence_exact₁ hS b hb (n₀ := 1) rfl)

end EtaleCohomology
