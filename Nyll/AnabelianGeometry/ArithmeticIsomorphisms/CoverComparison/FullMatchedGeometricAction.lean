/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.AlignedFiniteCoverMarkings
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence

/-! # Full group comparisons on geometric covers -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- The full group equivalence on two matched covers respects their common
constants. Its restriction to their geometric groups gives a square with the
actual geometric group equivalence on the original curves. -/
theorem exists_fullGeometricCoverEquiv_of_alignedSquare
    (k E K : Type) [Field k] [Field E] [Field K]
    [Algebra k E] [Algebra k K] [Algebra E K] [IsScalarTower k E K]
    [IsSepClosure k K] [IsSepClosure E K]
    {X Y A B : Scheme} [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y] [CompactSpace A] [QuasiSeparatedSpace A]
    [CompactSpace B] [QuasiSeparatedSpace B]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    (c : A ⟶ Spec (.of E)) (d : B ⟶ Spec (.of E)) :
    let b := Spec.algebraMap k K
    let e := Spec.algebraMap E K
    let Xbar := (pullback b f : Scheme)
    let Ybar := (pullback b g : Scheme)
    let Abar := (pullback e c : Scheme)
    let Bbar := (pullback e d : Scheme)
    ∀ [ConnectedSpace Xbar] [ConnectedSpace Ybar] [ConnectedSpace Abar] [ConnectedSpace Bbar]
      {Ω Λ ΩA ΛB : Type} [Field Ω] [Field Λ] [Field ΩA] [Field ΛB]
      [IsSepClosed Ω] [IsSepClosed Λ] [IsSepClosed ΩA] [IsSepClosed ΛB]
      (x : Spec (.of Ω) ⟶ Xbar) (y : Spec (.of Λ) ⟶ Ybar)
      (a : Spec (.of ΩA) ⟶ Abar) (b' : Spec (.of ΛB) ⟶ Bbar)
      (v₁ : Abar ⟶ Xbar) (v₂ : Bbar ⟶ Ybar)
      (t₁ : fiber (a ≫ v₁) ≅ fiber x) (t₂ : fiber (b' ≫ v₂) ≅ fiber y),
    let x₀ := x ≫ pullback.snd b f
    let y₀ := y ≫ pullback.snd b g
    let a₀ := a ≫ pullback.snd e c
    let b₀ := b' ≫ pullback.snd e d
    let jX := fundamentalGroupHom (pullback.snd b f) x
    let jY := fundamentalGroupHom (pullback.snd b g) y
    let jA := fundamentalGroupHom (pullback.snd e c) a
    let jB := fundamentalGroupHom (pullback.snd e d) b'
    let p := arithmeticFundamentalGroupHom k K f x₀
    let q := arithmeticFundamentalGroupHom k K g y₀
    let pA := arithmeticFundamentalGroupHom E K c a₀
    let qB := arithmeticFundamentalGroupHom E K d b₀
    ∀ (i₁ : π₁ᵉᵗ(a₀) →* π₁ᵉᵗ(x₀)) (i₂ : π₁ᵉᵗ(b₀) →* π₁ᵉᵗ(y₀))
      (Φ : π₁ᵉᵗ(x₀) ≃ₜ* π₁ᵉᵗ(y₀)) (r : π₁ᵉᵗ(a₀) ≃ₜ* π₁ᵉᵗ(b₀))
      (ΦG : π₁ᵉᵗ(x) ≃ₜ* π₁ᵉᵗ(y)),
    (∀ z, p (i₁ z) = (pA z).restrictScalars k) →
    (∀ z, q (i₂ z) = (qB z).restrictScalars k) →
    (∀ z, i₁ (jA z) = jX (t₁.conjAut (fundamentalGroupHom v₁ a z))) →
    (∀ z, i₂ (jB z) = jY (t₂.conjAut (fundamentalGroupHom v₂ b' z))) →
    (∀ z, q (Φ z) = p z) →
    (∀ z, jY (ΦG z) = Φ (jX z)) →
    (∀ z, i₂ (r z) = Φ (i₁ z)) →
    (∀ z, qB (r z) = pA z) ∧
    ∃ rG : π₁ᵉᵗ(a) ≃ₜ* π₁ᵉᵗ(b'),
      (∀ z, jB (rG z) = r (jA z)) ∧
      (∀ z, t₂.conjAut (fundamentalGroupHom v₂ b' (rG z)) =
        ΦG (t₁.conjAut (fundamentalGroupHom v₁ a z))) := by
  intro b e Xbar Ybar Abar Bbar hX hY hA hB Ω Λ ΩA ΛB hΩ hΛ hΩA hΛB hsΩ hsΛ hsΩA hsΛB
    x y a b' v₁ v₂ t₁ t₂ x₀ y₀ a₀ b₀ jX jY jA jB p q pA qB i₁ i₂ Φ r ΦG
    hp hq hu hv hΦ hΦG hr
  have hE (z : π₁ᵉᵗ(a₀)) : qB (r z) = pA z := by
    apply AlgEquiv.restrictScalars_injective k
    exact (hq (r z)).symm.trans ((congrArg q (hr z)).trans ((hΦ (i₁ z)).trans (hp z)))
  obtain ⟨rG, hrG, _⟩ := exists_geometricEquiv_equivariant_of_arithmeticEquiv
    E K A B c d a b' r hE
  refine ⟨hE, rG, hrG, fun z => ?_⟩
  have hInj : Function.Injective jY := (arithmetic_exactSequence_of_isSepClosure k K Y g y).1
  apply hInj
  calc
    _ = i₂ (jB (rG z)) := (hv (rG z)).symm
    _ = i₂ (r (jA z)) := congrArg i₂ (hrG z)
    _ = Φ (i₁ (jA z)) := hr (jA z)
    _ = Φ (jX (t₁.conjAut (fundamentalGroupHom v₁ a z))) := congrArg Φ (hu z)
    _ = _ := (hΦG _).symm

end AnabelianGeometry.ArithmeticIsomorphisms
