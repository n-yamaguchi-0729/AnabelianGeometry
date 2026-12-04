/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FiniteGenericMarkedIsos
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAffineParameterConverse
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAffineParameterGenericFamily
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAffineParameterCoefficients

/-! # Finite families of bounded geometric marked isomorphisms -/

public section

open MvPolynomial
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

universe u

private theorem map_polynomial_self {K V : Type u} [Field K] (f : MvPolynomial V K) :
    MvPolynomial.map (algebraMap K K) f = f := by
  rw [Algebra.algebraMap_self, MvPolynomial.map_id]

/-- The actual bounded and marked isomorphisms between the two geometric
curve algebras form a finite set once the marked infinitesimal action is rigid. -/
theorem finite_boundedMarkedAlgEquivs_of_derivationRigidity
    {K A B I J M C₀ D₀ : Type u} [Field K] [IsAlgClosed K]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    [Fintype I] [Fintype J] [Fintype C₀] [Fintype D₀]
    (a : I → A) (b : J → B) (p : M → A →ₐ[K] K) (q : M → B →ₐ[K] K)
    (ra : Finset (MvPolynomial I K)) (rb : Finset (MvPolynomial J K))
    (ha : Function.Surjective (aeval a : MvPolynomial I K →ₐ[K] A))
    (hb : Function.Surjective (aeval b : MvPolynomial J K →ₐ[K] B))
    (hka : RingHom.ker (aeval a : MvPolynomial I K →ₐ[K] A).toRingHom = Ideal.span (↑ra : Set _))
    (hkb : RingHom.ker (aeval b : MvPolynomial J K →ₐ[K] B).toRingHom = Ideal.span (↑rb : Set _))
    (ca : MarkedIsomEquationCoefficients (R := K) (C₀ := C₀) (markedIsomFirstAlgebraEquation a rb))
    (cb : MarkedIsomEquationCoefficients (R := K) (C₀ := D₀) (markedIsomSecondAlgebraEquation b ra))
    (hliA : LinearIndependent K a) (hliB : LinearIndependent K b)
    (hliCa : LinearIndependent K ca.elements) (hliCb : LinearIndependent K cb.elements)
    (hDerA : ∀ δ : Derivation K A A, (∀ i, δ (a i) ∈ Submodule.span K (Set.range a)) →
      (∀ m z, p m (δ z) = 0) → δ = 0)
    (hDerB : ∀ δ : Derivation K B B, (∀ j, δ (b j) ∈ Submodule.span K (Set.range b)) →
      (∀ m z, q m (δ z) = 0) → δ = 0) :
    let S : Set (A ≃ₐ[K] B) := {e | (∀ m, (q m).comp e.toAlgHom = p m) ∧
      (∀ i, e (a i) ∈ Submodule.span K (Set.range b)) ∧
      (∀ j, e.symm (b j) ∈ Submodule.span K (Set.range a))}
    Finite S := by
  intro S
  let f := AlgHom.id K A
  let g := AlgHom.id K B
  have hka' : RingHom.ker (aeval (f ∘ a) : MvPolynomial I K →ₐ[K] A).toRingHom =
      Ideal.span (MvPolynomial.map (algebraMap K K) '' (↑ra : Set _)) := by
    simp only [map_polynomial_self, Set.image_id']
    exact hka
  have hkb' : RingHom.ker (aeval (g ∘ b) : MvPolynomial J K →ₐ[K] B).toRingHom =
      Ideal.span (MvPolynomial.map (algebraMap K K) '' (↑rb : Set _)) := by
    simp only [map_polynomial_self, Set.image_id']
    exact hkb
  have hp (m : M) (z : A) : p m (f z) = algebraMap K K (p m z) :=
    (Algebra.algebraMap_self_apply _).symm
  have hq (m : M) (z : B) : q m (g z) = algebraMap K K (q m z) :=
    (Algebra.algebraMap_self_apply _).symm
  let eqs := markedIsomCoefficientEquation a b ra rb p q ca cb
  have hConst := boundedMarkedParameter_geometricSolution_eq_constant (K := K)
    a b ra rb p q ca cb f g ha hb hka' hkb' p q hp hq hliA hliB hliCa hliCb hDerA hDerB
  obtain ⟨hFinite, _⟩ :=
    markedParameter_finite_etale_of_geometric_dualNumber_solution_constant (K := K) eqs hConst
  let D := MvPolynomial (MarkedIsomVariable I J) K ⧸ markedIsomEquationIdeal eqs
  let _ : Module.Finite K (K ⊗[K] D) := hFinite
  let eD := Algebra.TensorProduct.lid K D
  let _ : Module.Finite K D := Module.Finite.of_surjective eD.toLinearMap eD.surjective
  let Sol := {x : MarkedIsomVariable I J → K // ∀ i, aeval x (eqs i) = 0}
  let _ : Finite Sol := finite_parameter_solutions eqs
  have hRa (r : MvPolynomial I K) (hr : r ∈ ra) :
      aeval (f ∘ a) (MvPolynomial.map (algebraMap K K) r) = 0 := by
    rw [map_polynomial_self]
    apply RingHom.mem_ker.mp
    change r ∈ RingHom.ker (aeval a : MvPolynomial I K →ₐ[K] A).toRingHom
    rw [hka]
    exact Ideal.subset_span hr
  have hRb (r : MvPolynomial J K) (hr : r ∈ rb) :
      aeval (g ∘ b) (MvPolynomial.map (algebraMap K K) r) = 0 := by
    rw [map_polynomial_self]
    apply RingHom.mem_ker.mp
    change r ∈ RingHom.ker (aeval b : MvPolynomial J K →ₐ[K] B).toRingHom
    rw [hkb]
    exact Ideal.subset_span hr
  apply finite_isos_of_bounded_coordinates a b ha S (fun _ : PUnit => Sol)
    (fun _ x i j => x.val (.inl (i, j)))
  intro e
  obtain ⟨x, hx, hForward, _⟩ :=
    exists_parameter_solution_of_markedAlgEquiv a b ra rb p q ca cb f g hRa hRb
      p q hp hq hliCa hliCb e.val e.property.1 e.property.2.1 e.property.2.2
  exact ⟨PUnit.unit, ⟨x, hx⟩, hForward⟩

/-- The finitely many coefficients of a family of polynomial equations admit
a linearly independent family of scalar expansions over the geometric field. -/
theorem exists_independent_markedEquationCoefficients
    {K D E V : Type} [Field K] [CommRing D] [Algebra K D] [Finite E]
    (eqs : E → MvPolynomial V D) :
    ∃ (m : ℕ) (c : MarkedIsomEquationCoefficients (R := K) (C₀ := Fin m) eqs),
      LinearIndependent K c.elements := by
  classical
  let I := Σ e : E, {d // d ∈ (eqs e).support}
  let x (i : I) : D := (eqs i.1).coeff i.2.val
  let S := Submodule.span K (Set.range x)
  have : FiniteDimensional K S :=
    (Submodule.fg_iff_finiteDimensional S).mp (Submodule.fg_span (Set.finite_range x))
  let b := Module.finBasis K S
  let a := S.subtype ∘ b
  have hspan : Submodule.span K (Set.range a) = S := by
    change Submodule.span K (Set.range (S.subtype ∘ b)) = S
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hS (e : E) (d : V →₀ ℕ) : (eqs e).coeff d ∈ Submodule.span K (Set.range a) := by
    rw [hspan]
    by_cases hd : d ∈ (eqs e).support
    · exact Submodule.subset_span ⟨⟨e, ⟨d, hd⟩⟩, rfl⟩
    · rw [notMem_support_iff.mp hd]
      exact S.zero_mem
  obtain ⟨c, hc⟩ := exists_markedIsomEquationCoefficients_of_coeff_mem_span eqs a hS
  refine ⟨_, c, ?_⟩
  rw [hc]
  exact b.linearIndependent.map' S.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)

end AnabelianGeometry.WeightFiltration
