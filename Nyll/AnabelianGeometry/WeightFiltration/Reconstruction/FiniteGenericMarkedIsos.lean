/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAffineIsomParameter
public import Mathlib.RingTheory.Artinian.Module

/-! # Finiteness of marked isomorphisms from their scalar parameters -/

public section

open MvPolynomial

namespace AnabelianGeometry.WeightFiltration

universe u

/-- Distinct rational points of a finite algebra over a field have distinct kernels. -/
theorem finite_parameter_solutions
    {K V E : Type u} [Field K] (eqs : E → MvPolynomial V K)
    [Module.Finite K (MvPolynomial V K ⧸ markedIsomEquationIdeal eqs)] :
    Finite {x : V → K // ∀ e, aeval x (eqs e) = 0} := by
  let D := MvPolynomial V K ⧸ markedIsomEquationIdeal eqs
  let : IsArtinianRing D := isArtinian_of_tower K inferInstance
  have hFinite : Finite (D →ₐ[K] K) := by
    let z : PrimeSpectrum K := ⟨⊥, Ideal.isPrime_bot⟩
    apply Finite.of_injective (fun f : D →ₐ[K] K => PrimeSpectrum.comap f.toRingHom z)
    intro f g h
    have hker : RingHom.ker f.toRingHom = RingHom.ker g.toRingHom :=
      congrArg PrimeSpectrum.asIdeal h
    apply AlgHom.ext
    intro d
    have hf : d - algebraMap K D (f d) ∈ RingHom.ker f.toRingHom :=
      RingHom.mem_ker.mpr (by
        change f (d - algebraMap K D (f d)) = 0
        simp only [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self])
    have hg : g (d - algebraMap K D (f d)) = 0 := RingHom.mem_ker.mp (hker ▸ hf)
    have hzero : g d - f d = 0 := by
      simpa only [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply] using hg
    exact (sub_eq_zero.mp hzero).symm
  exact Finite.of_equiv (D →ₐ[K] K) (markedIsomQuotientAlgHomEquiv eqs K)

/-- A finite family of bounded parameter systems accounts for the indicated
curve algebra isomorphisms when the coordinates determine the images of generators. -/
theorem finite_isos_of_bounded_coordinates
    {K A B I J P : Type u} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    [Finite P] [Fintype J]
    (a : I → A) (b : J → B) (ha : Function.Surjective (aeval a : MvPolynomial I K →ₐ[K] A))
    (S : Set (A ≃ₐ[K] B)) (Sol : P → Type u) [∀ p, Finite (Sol p)]
    (val : ∀ p, Sol p → I → J → K)
    (cover : ∀ e : S, ∃ p, ∃ x : Sol p, ∀ i, e.val (a i) = ∑ j, val p x i j • b j) :
    Finite S := by
  classical
  choose p x h using cover
  apply Finite.of_injective (fun e : S => (⟨p e, x e⟩ : Σ q, Sol q))
  intro e e' he
  have hcoord (i : I) (j : J) : val (p e) (x e) i j = val (p e') (x e') i j :=
    congrArg (fun u : Σ q, Sol q => val u.1 u.2 i j) he
  apply Subtype.ext
  apply AlgEquiv.ext
  intro y
  obtain ⟨r, rfl⟩ := ha y
  have hAlg : e.val.toAlgHom.comp (aeval a) = e'.val.toAlgHom.comp (aeval a) := by
    apply MvPolynomial.algHom_ext
    intro i
    change e.val (aeval a (X i)) = e'.val (aeval a (X i))
    rw [aeval_X, h e i, h e' i]
    exact Finset.sum_congr rfl (fun j _ => congrArg (· • b j) (hcoord i j))
  exact DFunLike.congr_fun hAlg r

end AnabelianGeometry.WeightFiltration
