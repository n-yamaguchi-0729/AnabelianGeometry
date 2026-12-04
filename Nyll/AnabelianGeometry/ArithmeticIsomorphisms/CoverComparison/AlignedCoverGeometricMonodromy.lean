/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.GeometricCoverQuotientLabels
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence

/-! # Monodromy of the actual geometric cover in an arithmetic quotient -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale
open ProCGroups

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- The actual geometric cover with aligned paths has the expected
monodromy quotient over the geometric subgroup of any arithmetic quotient
that cuts out the original normal cover. -/
theorem exists_alignedCover_geometricQuotientLabels
    (k E K : Type) [Field k] [Field E] [Field K]
    [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    [IsSepClosure k K] [IsSepClosure E K]
    {X A : Scheme} [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace A] [QuasiSeparatedSpace A]
    (f : X ⟶ Spec (.of k)) (g : A ⟶ Spec (.of E))
    (a : A ⟶ X) :
    let b := Spec.algebraMap k K
    let d := Spec.algebraMap E K
    let U := (pullback b f : Scheme)
    let V := (pullback d g : Scheme)
    let u := pullback.snd b f
    let v := pullback.snd d g
    ∀ [ConnectedSpace U] [ConnectedSpace V]
      (w : V ⟶ U) [IsFiniteEtale w]
      {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
      (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ V)
      (s : fiber ((y ≫ v) ≫ a) ≅ fiber (x ≫ u))
      (t : fiber (y ≫ w) ≅ fiber x),
    let p := arithmeticFundamentalGroupHom k K f (x ≫ u)
    let pA := arithmeticFundamentalGroupHom E K g (y ≫ v)
    let i := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut s)).comp
      (fundamentalGroupHom a (y ≫ v))
    let j := (fundamentalGroupHom u x).comp
      (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t))
    (∀ z, p (i z) = (pA z).restrictScalars k) →
    (∀ z, i (fundamentalGroupHom v y z) = j (fundamentalGroupHom w y z)) →
    ∀ {R : Type 1} [Group R] (m : π₁ᵉᵗ(x ≫ u) →* R) (π : R →* Gal(K/k)),
    Function.Surjective m → (∀ z, π (m z) = p z) →
    ∀ (H : Subgroup R), i.toMonoidHom.range = H.comap m →
    ∃ q : π₁ᵉᵗ(y ≫ w) →* π.ker,
      Function.Surjective q ∧
      (∀ z, (q z).val = m (j z)) ∧
      (fundamentalGroupHom w y).toMonoidHom.range =
        (H.comap π.ker.subtype).comap q := by
  intro b d U V u v hU hV w hEtale Ω Λ hΩ hΛ hsΩ hsΛ x y s t p pA i j hπi hiGeom
    R hR m π hm hπ H hRange
  have hX := arithmetic_exactSequence_of_isSepClosure k K X f x
  have hA := arithmetic_exactSequence_of_isSepClosure E K A g y
  let r : Gal(K/E) →* Gal(K/k) := AlgEquiv.restrictScalarsHom k
  have hr : Function.Injective r := AlgEquiv.restrictScalars_injective k
  have hJ : j.toMonoidHom.range = p.ker := by
    change ((fundamentalGroupHom u x).toMonoidHom.comp
      (continuousConjAut t).toMulEquiv.toMonoidHom).range = _
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr (continuousConjAut t).surjective,
      Subgroup.map_top]
    exact hX.2.2.symm
  have hJInjective : Function.Injective j := hX.1.comp (continuousConjAut t).injective
  have hGeom : i.toMonoidHom.comp (fundamentalGroupHom v y).toMonoidHom =
      j.toMonoidHom.comp (fundamentalGroupHom w y).toMonoidHom :=
    MonoidHom.ext hiGeom
  exact exists_geometricCover_quotientLabels_of_arithmetic (fundamentalGroupHom w y).toMonoidHom
    p.toMonoidHom pA.toMonoidHom r hr
    i.toMonoidHom m π hm (MonoidHom.ext fun z => (hπ z).symm)
    (MonoidHom.ext hπi) H hRange (fundamentalGroupHom v y).toMonoidHom j.toMonoidHom
    hA.2.2.symm hJ hJInjective hGeom

end AnabelianGeometry.ArithmeticIsomorphisms
