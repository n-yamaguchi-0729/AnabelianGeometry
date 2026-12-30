/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.SemilinearFunctionFieldIso
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FiniteMarkedProperCurveIsomorphisms
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FiniteProperCurveIsomorphisms
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueBoundaryMarkEquiv

/-! # Finiteness of geometric open-curve isomorphisms with split boundary -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace AnabelianGeometry.WeightFiltration

universe u

private theorem nonempty_singlePoleComplement_of_originalOpen
    {K I : Type u} [Field K] {X U : Scheme.{u}} [Nonempty U]
    (c : X ⟶ Spec (.of K)) (i : U ⟶ X)
    (s : I → (Spec (.of K) ⟶ X)) (hs : ∀ j, s j ≫ c = 𝟙 _)
    (h : (Set.range i)ᶜ = ⋃ j, Set.range (s j)) (m : I) :
    Nonempty (s m).ker.supportComplement := by
  let : IsClosedImmersion (s m) := isClosedImmersion_of_comp_eq_id c (s m) (hs m)
  obtain ⟨u⟩ := (inferInstance : Nonempty U)
  refine ⟨⟨i u, ?_⟩⟩
  change i u ∉ ((s m).ker.support : Set X)
  rw [Scheme.Hom.support_ker, (s m).isClosedEmbedding.isClosed_range.closure_eq]
  intro hu
  have hm : i u ∈ ⋃ j, Set.range (s j) := Set.mem_iUnion.mpr ⟨m, hu⟩
  rw [← h] at hm
  exact hm ⟨u, rfl⟩

/-- The original geometric open curves have finitely many coefficient-linear
isomorphisms. Their compactifications give finitely many permutations of
split marks and a fixed marked proper isomorphism for each choice. -/
theorem finite_splitMarkedOpenCurveIso_of_hyperbolic
    {K I J : Type u} [Field K] [IsAlgClosed K] [CharZero K] [Fintype I] [Finite J]
    {X Y U V : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [Nonempty U] [Nonempty V]
    (c : X ⟶ Spec (.of K)) (d : Y ⟶ Spec (.of K)) [IsProper c] [IsProper d]
    [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (i : U ⟶ X) (j : V ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
    (s : I → (Spec (.of K) ⟶ X)) (t : J → (Spec (.of K) ⟶ Y))
    (hs : ∀ m, s m ≫ c = 𝟙 _) (ht : ∀ m, t m ≫ d = 𝟙 _)
    (hDistinctS : Function.Injective (fun m => s m (IsLocalRing.closedPoint K)))
    (hDistinctT : Function.Injective (fun m => t m (IsLocalRing.closedPoint K)))
    (hX : (Set.range i)ᶜ = ⋃ m, Set.range (s m))
    (hY : (Set.range j)ᶜ = ⋃ m, Set.range (t m))
    (hHyper : 2 < 2 * SmoothProperCurve.geometricGenus K c + Fintype.card I) :
    Finite {F : V ≅ U // F.hom ≫ (i ≫ c) = j ≫ d} := by
  let ModelIso (τ : I ≃ J) := {E : Y ≅ X // E.hom ≫ c = d ∧ ∀ k, t (τ k) ≫ E.hom = s k}
  let : ∀ τ : I ≃ J, Finite (ModelIso τ) := fun τ => by
    rcases isEmpty_or_nonempty I with he | hm
    · have hc : Fintype.card I = 0 := Fintype.card_eq_zero
      have hg : 2 ≤ SmoothProperCurve.geometricGenus K c := by omega
      have : Finite {E : Y ≅ X // E.hom ≫ c = d} :=
        finite_properCurveIso_of_two_le_geometricGenus c d hg
      let forget : ModelIso τ → {E : Y ≅ X // E.hom ≫ c = d} :=
        fun E => ⟨E.val, E.property.1⟩
      refine Finite.of_injective forget fun _ _ h => Subtype.ext ?_
      exact congrArg (fun e : {E : Y ≅ X // E.hom ≫ c = d} => e.val) h
    obtain ⟨m⟩ := hm
    let : Nonempty (s m).ker.supportComplement :=
      nonempty_singlePoleComplement_of_originalOpen c i s hs hX m
    let : Nonempty ((t ∘ ⇑τ) m).ker.supportComplement :=
      nonempty_singlePoleComplement_of_originalOpen d j t ht hY (τ m)
    exact finite_markedProperCurveIso_of_hyperbolic c d s (t ∘ τ) hs (fun k => ht (τ k))
      hDistinctS (hDistinctT.comp τ.injective) m hHyper
  let OpenIso := {F : V ≅ U // F.hom ≫ (i ≫ c) = j ≫ d}
  have hid : Spec.map (CommRingCat.ofHom (RingEquiv.refl K).toRingHom) = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom (RingHom.id K)) = _
    rw [CommRingCat.ofHom_id, Spec.map_id]
  have hModels (F : OpenIso) : ∃ E : Y ≅ X, j ≫ E.hom = F.val.hom ≫ i ∧ E.hom ≫ c = d := by
    have hF : F.val.hom ≫ (i ≫ c) ≫ Spec.map
        (CommRingCat.ofHom (RingEquiv.refl K).toRingHom) = j ≫ d := by
      rw [hid, Category.comp_id]
      exact F.property
    obtain ⟨E, hJ, hE⟩ := Scheme.exists_semilinear_compactificationIso
      d c j i F.val (RingEquiv.refl K) hF
    rw [hid, Category.comp_id] at hE
    exact ⟨E, hJ, hE⟩
  choose E hJ hE using hModels
  have hPerm (F : OpenIso) := exists_markEquiv_of_splitBoundaryIso d c j i (E F) F.val
    (hE F) (hJ F).symm t s ht hs hDistinctT hDistinctS hY hX
  choose τ hτ using hPerm
  let embed (F : OpenIso) : Σ τ : I ≃ J, ModelIso τ :=
    ⟨(τ F).symm, E F, hE F, fun k => (hτ F ((τ F).symm k)).trans
      (congrArg s ((τ F).apply_symm_apply k))⟩
  refine Finite.of_injective embed fun F G h => ?_
  have hEq : E F = E G := congrArg (fun q : Σ τ : I ≃ J, ModelIso τ => q.2.val) h
  apply Subtype.ext
  apply Iso.ext
  apply (cancel_mono i).mp
  exact (hJ F).symm.trans ((congrArg (fun q : Y ≅ X => j ≫ q.hom) hEq).trans (hJ G))

/-- The original geometric open curves have finitely many coefficient-linear
isomorphisms. Their compactifications give finitely many permutations of
split marks and a fixed marked proper isomorphism for each choice. -/
theorem finite_splitMarkedOpenCurveIso
    {K I J : Type u} [Field K] [IsAlgClosed K] [CharZero K] [Fintype I] [Finite J]
    {X Y U V : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [Nonempty U] [Nonempty V]
    (c : X ⟶ Spec (.of K)) (d : Y ⟶ Spec (.of K)) [IsProper c] [IsProper d]
    [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (i : U ⟶ X) (j : V ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
    (s : I → (Spec (.of K) ⟶ X)) (t : J → (Spec (.of K) ⟶ Y))
    (hs : ∀ m, s m ≫ c = 𝟙 _) (ht : ∀ m, t m ≫ d = 𝟙 _)
    (hDistinctS : Function.Injective (fun m => s m (IsLocalRing.closedPoint K)))
    (hDistinctT : Function.Injective (fun m => t m (IsLocalRing.closedPoint K)))
    (hX : (Set.range i)ᶜ = ⋃ m, Set.range (s m))
    (hY : (Set.range j)ᶜ = ⋃ m, Set.range (t m))
    (_m : I) (hCard : 3 ≤ Fintype.card I) :
    Finite {F : V ≅ U // F.hom ≫ (i ≫ c) = j ≫ d} := by
  exact finite_splitMarkedOpenCurveIso_of_hyperbolic c d i j s t hs ht hDistinctS hDistinctT
    hX hY (by omega)

end AnabelianGeometry.WeightFiltration
