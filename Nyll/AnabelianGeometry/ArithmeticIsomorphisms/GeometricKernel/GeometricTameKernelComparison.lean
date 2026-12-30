/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps
public import Nyll.ProCGroups.Abelian.FiniteQuotientDescent

/-! # The geometric tame kernel from whole wild inertia groups -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.Abelian
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups.Tame

universe u

private theorem existsUnique_continuousMulEquiv_of_equal_kernels
    {G H J : Type u} [Group G] [Group H] [Group J]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace J]
    [CompactSpace G] [CompactSpace H] [T2Space H] [T2Space J]
    (q : G →ₜ* H) (p : G →ₜ* J)
    (hq : Function.Surjective q) (hp : Function.Surjective p)
    (hker : q.ker = p.ker) :
    ∃! E : H ≃ₜ* J, ∀ g, E (q g) = p g := by
  obtain ⟨E, hE, _⟩ := existsUnique_continuous_factor_of_ker_le q hq p hker.le
  have ht (g : G) : E (q g) = p g := DFunLike.congr_fun hE g
  have hb : Function.Bijective E := by
    constructor
    · apply (MonoidHom.ker_eq_bot_iff (f := E.toMonoidHom)).mp
      apply eq_bot_iff.mpr
      rintro h hh
      obtain ⟨g, rfl⟩ := hq h
      have hg : p g = 1 := (ht g).symm.trans hh
      have hqg : g ∈ q.ker := hker.symm ▸ (show g ∈ p.ker from hg)
      exact Subgroup.mem_bot.mpr hqg
    · intro j
      obtain ⟨g, rfl⟩ := hp j
      exact ⟨q g, ht g⟩
  let e := ContinuousMulEquiv.ofBijectiveCompactToT2 E.toMonoidHom E.continuous hb
  refine ⟨e, fun g => ?_, fun e' he' => ?_⟩
  · rw [ContinuousMulEquiv.ofBijectiveCompactToT2_apply]
    exact ht g
  · apply ContinuousMulEquiv.ext
    intro h
    obtain ⟨g, rfl⟩ := hq h
    rw [he' g, ContinuousMulEquiv.ofBijectiveCompactToT2_apply]
    exact (ht g).symm

/-- Identifying the actual wild inertia kernels gives the exact tame
geometric kernel with its induced topology and marking. -/
theorem existsUnique_geometricTameKernelEquiv_of_map_ker
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
    [IsAlgClosure k κ] [IsSepClosure k κ]
    {C U Z : Scheme.{u}} [IsIntegral C] [IsIntegral U] [IsIntegral Z]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (i : U ⟶ C) [IsOpenImmersion i] [CompactSpace U] [QuasiSeparatedSpace U]
    [IsIntegral (pullback (Spec.algebraMap k κ) (i ≫ c) : Scheme)]
    (d : Z ⟶ Spec (.of κ)) [SmoothOfRelativeDimension 1 d]
    (j : pullback (Spec.algebraMap k κ) (i ≫ c) ⟶ Z) [IsOpenImmersion j]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k κ) (i ≫ c))
    (y : Spec (.of Ω) ⟶ U)
    (hpoint : x ≫ pullback.snd (Spec.algebraMap k κ) (i ≫ c) = y)
    (hker : (tameProjection d j x).ker.map
      (pointedFundamentalGroupHom (pullback.snd (Spec.algebraMap k κ) (i ≫ c)) x y
        hpoint).toMonoidHom = (tameProjection c i y).ker) :
    ∃! E : π₁ᵗ(d, j, x) ≃ₜ* (tameArithmeticProjection k κ c i y).ker,
      ∀ g, (E (tameProjection d j x g)).val = tameProjection c i y
        (pointedFundamentalGroupHom (pullback.snd (Spec.algebraMap k κ) (i ≫ c))
          x y hpoint g) := by
  subst y
  let u := pullback.snd (Spec.algebraMap k κ) (i ≫ c)
  let y := x ≫ u
  let a := pointedFundamentalGroupHom u x y rfl
  let q := geometricTameArithmeticProjection k κ c i x
  let t := tameProjection d j x
  have hi : Function.Injective a := by
    intro g g' he
    apply (geometricFundamentalGroupKernelEquiv k κ U (i ≫ c) x).injective
    apply Subtype.ext
    exact he
  have hk : t.ker = q.ker := by
    apply Subgroup.ext
    intro g
    have hq (g₀ : π₁ᵉᵗ(x)) : (q g₀).val = tameProjection c i y (a g₀) :=
      geometricTameArithmeticProjection_apply k κ c i x g₀
    constructor
    · intro hg
      apply Subtype.ext
      have hm : a g ∈ (tameProjection c i y).ker := hker ▸ ⟨g, hg, rfl⟩
      exact (hq g).trans hm
    · intro hg
      have hm : a g ∈ (tameProjection c i y).ker :=
        (hq g).symm.trans (congrArg Subtype.val
          (show q g = 1 from hg))
      obtain ⟨g', hg', he⟩ := hker.symm ▸ hm
      exact (hi he) ▸ hg'
  obtain ⟨e, he, hu⟩ := existsUnique_continuousMulEquiv_of_equal_kernels t q
    (tameProjection_surjective d j x) (geometricTameArithmeticProjection_surjective k κ c i x) hk
  refine ⟨e, ?_, ?_⟩
  · intro g
    exact (congrArg Subtype.val (he g)).trans
      (geometricTameArithmeticProjection_apply k κ c i x g)
  · intro e' he'
    apply hu e'
    intro g
    apply Subtype.ext
    exact (he' g).trans (geometricTameArithmeticProjection_apply k κ c i x g).symm

end EtaleFundamentalGroups.Tame
