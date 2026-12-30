/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import StacksFrontier.AlgebraicGeometry.Pullback.StalkTensor

/-! # Pullback stalks as concrete prime localizations

The tensor map identifies the prime over the chosen point, and its
restriction to either factor determines the corresponding germ.
-/

@[expose] public section

namespace AlgebraicGeometry

open TensorProduct CategoryTheory CategoryTheory.Limits

universe u

theorem exists_ringEquiv_stalk_pullback_localization_tensorProduct_stalk_of_germ_snd
    {A : Type u} [CommRing A] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of A))
    (k : Type u) [CommRing k] [Algebra A k]
    (x : ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap A k))))) :
    let z := (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap A k)))).base x
    let : Algebra A (X.presheaf.stalk z) :=
      ((X.presheaf.germ ⊤ z trivial).hom.comp (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of
        A)).inv.hom)).toAlgebra
    ∃ (𝔮 : Ideal ((X.presheaf.stalk z) ⊗[A] k)) (_ : 𝔮.IsPrime)
      (e : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap A k)))).presheaf.stalk x ≃+*
        Localization.AtPrime 𝔮),
      𝔮.comap (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := X.presheaf.stalk z) (B :=
        k)).toRingHom =
        IsLocalRing.maximalIdeal (X.presheaf.stalk z) ∧
      (∀ s : X.presheaf.stalk z,
        e (((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap A k)))).stalkMap x).hom s) =
          algebraMap ((X.presheaf.stalk z) ⊗[A] k) (Localization.AtPrime 𝔮) (s ⊗ₜ[A] 1)) ∧
      (∀ c : k,
        e ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap A k)))).presheaf.germ ⊤ x trivial
            ((pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A k)))).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))) =
          algebraMap ((X.presheaf.stalk z) ⊗[A] k) (Localization.AtPrime 𝔮) (1 ⊗ₜ[A] c)) := by
  intro z alg
  obtain ⟨ψ, fst, snd, localizes⟩ :=
    exists_isLocalization_atPrime_stalk_tensorProduct A k X f x
  let g := Spec.map (CommRingCat.ofHom (algebraMap A k))
  let R := (pullback f g).presheaf.stalk x
  let T := X.presheaf.stalk z ⊗[A] k
  let : Algebra T R := ψ.toAlgebra
  let q := (IsLocalRing.maximalIdeal R).comap ψ
  have : q.IsPrime := Ideal.comap_isPrime (IsLocalRing.maximalIdeal R) ψ
  have : IsLocalization.AtPrime R q := localizes
  let e := IsLocalization.algEquiv q.primeCompl R (Localization.AtPrime q)
  have transport (v : T) : e (ψ v) = algebraMap T (Localization.AtPrime q) v :=
    e.commutes v
  refine ⟨q, inferInstance, e.toRingEquiv, ?_, ?_, ?_⟩
  · change Ideal.comap Algebra.TensorProduct.includeLeftRingHom
      ((IsLocalRing.maximalIdeal R).comap ψ) = _
    rw [Ideal.comap_comap, fst]
    exact IsLocalRing.maximalIdeal_comap ((pullback.fst f g).stalkMap x).hom
  · intro s
    exact (congrArg (fun z => e z) (DFunLike.congr_fun fst s).symm).trans
      (transport (s ⊗ₜ[A] 1))
  · intro c
    exact (congrArg (fun z => e z) (DFunLike.congr_fun snd c).symm).trans
      (transport (1 ⊗ₜ[A] c))

end AlgebraicGeometry
