/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAffineIsomParameter
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PolynomialCoefficientSpecialization

/-! # Scalar maps on the original marked affine equations -/

@[expose] public section

noncomputable section

universe u

open MvPolynomial

namespace AnabelianGeometry.WeightFiltration

section Relations

variable {R S T : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- Each original presentation relation indexes its scalar-changed relation. -/
def markedRelationIndexScalarMap [DecidableEq (MvPolynomial T S)]
    (rels : Finset (MvPolynomial T R)) :
    {r // r ∈ rels} → {s // s ∈ rels.image (MvPolynomial.map (algebraMap R S))} :=
  fun r => ⟨MvPolynomial.map (algebraMap R S) r.val, Finset.mem_image_of_mem _ r.property⟩

/-- Every specialized relation comes from an original relation. -/
theorem markedRelationIndexScalarMap_surjective [DecidableEq (MvPolynomial T S)]
    (rels : Finset (MvPolynomial T R)) :
    Function.Surjective (markedRelationIndexScalarMap (S := S) rels) := by
  intro q
  obtain ⟨r, hr, he⟩ := Finset.mem_image.mp q.property
  exact ⟨⟨r, hr⟩, Subtype.ext he⟩

end Relations

section Evaluation

variable {R S A A' T V : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing A']
  [Algebra R S] [Algebra R A] [Algebra R A'] [Algebra S A'] [IsScalarTower R S A']

private theorem mapMarkedPresentationEvaluation (g : A →ₐ[R] A')
    (a : T → MvPolynomial V A) (r : MvPolynomial T R) :
    MvPolynomial.map g.toRingHom (eval₂Hom (C.comp (algebraMap R A)) a r) =
      eval₂Hom (C.comp (algebraMap S A')) (fun i => MvPolynomial.map g.toRingHom (a i))
        (MvPolynomial.map (algebraMap R S) r) := by
  have h : (MvPolynomial.map g.toRingHom).comp (eval₂Hom (C.comp (algebraMap R A)) a) =
      (eval₂Hom (C.comp (algebraMap S A')) (fun i => MvPolynomial.map g.toRingHom (a i))).comp
        (MvPolynomial.map (algebraMap R S)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, eval₂Hom_C, MvPolynomial.map_C]
      exact congrArg (C : A' →+* MvPolynomial V A')
        ((g.commutes c).trans (IsScalarTower.algebraMap_apply R S A' c))
    · intro i
      simp only [RingHom.comp_apply, eval₂Hom_X', MvPolynomial.map_X]
  exact DFunLike.congr_fun h r

private theorem mapMarkedInverseEquation [Fintype T]
    (g : A →ₐ[R] A') (v : T → V)
    (f : T → MvPolynomial V A) (f' : T → MvPolynomial V A') (a : A)
    (h : ∀ i, MvPolynomial.map g.toRingHom (f i) = f' i) :
    MvPolynomial.map g.toRingHom ((∑ i, X (v i) * f i) - C a) =
      (∑ i, X (v i) * f' i) - C (g a) := by
  simp only [map_sub, map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.map_C,
    h]
  rfl

end Evaluation

section Equations

variable {R S A A' I J : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing A']
  [Algebra R S] [Algebra R A] [Algebra R A'] [Algebra S A'] [IsScalarTower R S A']
  [Fintype I] [Fintype J]

omit [Fintype I] in
private theorem mapMarkedForwardImage (g : A →ₐ[R] A') (b : J → A) (i : I) :
    MvPolynomial.map g.toRingHom (markedIsomForwardImage b i) =
      markedIsomForwardImage (g ∘ b) i := by
  simp only [markedIsomForwardImage, map_sum, map_mul, MvPolynomial.map_X,
    MvPolynomial.map_C, Function.comp_apply]
  rfl

omit [Fintype J] in
private theorem mapMarkedInverseImage (g : A →ₐ[R] A') (a : I → A) (j : J) :
    MvPolynomial.map g.toRingHom (markedIsomInverseImage a j) =
      markedIsomInverseImage (g ∘ a) j := by
  simp only [markedIsomInverseImage, map_sum, map_mul, MvPolynomial.map_X,
    MvPolynomial.map_C, Function.comp_apply]
  rfl

/-- Scalar-changing the original first chart equations gives the actual first
chart equations on the mapped presentation, with its supplied relation index. -/
theorem map_markedIsomFirstAlgebraEquation [DecidableEq (MvPolynomial J S)]
    (g : A →ₐ[R] A') (a : I → A) (rb : Finset (MvPolynomial J R))
    (k : {r // r ∈ rb} ⊕ I) :
    MvPolynomial.map g.toRingHom (markedIsomFirstAlgebraEquation a rb k) =
      markedIsomFirstAlgebraEquation (R := S) (g ∘ a)
        (rb.image (MvPolynomial.map (algebraMap R S)))
        (Sum.map (markedRelationIndexScalarMap (S := S) rb) id k) := by
  cases k with
  | inl r =>
    change MvPolynomial.map g.toRingHom
      (eval₂Hom (C.comp (algebraMap R A)) (markedIsomInverseImage a) r.val) =
      eval₂Hom (C.comp (algebraMap S A')) (markedIsomInverseImage (g ∘ a))
        (MvPolynomial.map (algebraMap R S) r.val)
    rw [mapMarkedPresentationEvaluation (S := S)]
    simp only [mapMarkedInverseImage]
  | inr i =>
    exact mapMarkedInverseEquation g (fun j => (Sum.inl (i, j) : MarkedIsomVariable I J))
      (markedIsomInverseImage a) (markedIsomInverseImage (g ∘ a)) (a i)
      (mapMarkedInverseImage g a)

/-- Scalar-changing the original second chart equations gives the actual
second chart equations on the mapped presentation. -/
theorem map_markedIsomSecondAlgebraEquation [DecidableEq (MvPolynomial I S)]
    (g : A →ₐ[R] A') (b : J → A) (ra : Finset (MvPolynomial I R))
    (k : {r // r ∈ ra} ⊕ J) :
    MvPolynomial.map g.toRingHom (markedIsomSecondAlgebraEquation b ra k) =
      markedIsomSecondAlgebraEquation (R := S) (g ∘ b)
        (ra.image (MvPolynomial.map (algebraMap R S)))
        (Sum.map (markedRelationIndexScalarMap (S := S) ra) id k) := by
  cases k with
  | inl r =>
    change MvPolynomial.map g.toRingHom
      (eval₂Hom (C.comp (algebraMap R A)) (markedIsomForwardImage b) r.val) =
      eval₂Hom (C.comp (algebraMap S A')) (markedIsomForwardImage (g ∘ b))
        (MvPolynomial.map (algebraMap R S) r.val)
    rw [mapMarkedPresentationEvaluation (S := S)]
    simp only [mapMarkedForwardImage]
  | inr j =>
    exact mapMarkedInverseEquation g (fun i => (Sum.inr (j, i) : MarkedIsomVariable I J))
      (markedIsomForwardImage b) (markedIsomForwardImage (g ∘ b)) (b j)
      (mapMarkedForwardImage g b)

end Equations

end AnabelianGeometry.WeightFiltration
