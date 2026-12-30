/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedFibreGenus
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart

/-!
# Genus of a model identified on its generic open

The original generic open and the integral open are related by a
common pullback over the field of definition. After extension to the
completed geometric field this open computes the genus on both proper
models. Constancy on the completed family gives the residue genus.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups.Tame IsLocalRing

namespace AnabelianGeometry.WeightFiltration

/-- Good reduction preserves the geometric genus of the actual original
compactification, using only the identifications on the common open. -/
theorem geometricGenus_eq_of_completedOriginalOpen
    {k K F L : Type} [Field k] [Field K] [Field F] [Field L] [IsAlgClosed L]
    [Algebra k K] [Algebra k F] [Algebra F K] [IsScalarTower k F K] [Algebra K L]
    {R : Type} [CommRing R] [IsDomain R] [HenselianLocalRing R] [IsNoetherianRing R]
    [IsAlgClosed (ResidueField R)] [Algebra R L]
    {X CX XF U C S : Scheme} [IsIntegral X]
    (cX : CX ⟶ Spec (.of k)) [IsProper cX] [SmoothOfRelativeDimension 1 cX]
    [GeometricallyIntegral cX] (jX : X ⟶ CX) [IsOpenImmersion jX]
    (g : XF ⟶ Spec (.of F)) (p : XF ⟶ X)
    (hX : IsPullback g p (Spec.algebraMap k F) (jX ≫ cX))
    (c : C ⟶ S) (i : U ⟶ C) [IsOpenImmersion i] (u : XF ⟶ U)
    (a : Spec (.of F) ⟶ S) (hU : IsPullback g u a (i ≫ c)) (b : Spec (.of R) ⟶ S)
    [IsProper (pullback.snd c b)] [SmoothOfRelativeDimension 1 (pullback.snd c b)]
    [GeometricallyIntegral (pullback.snd c b)] [GeometricallyConnected (pullback.snd c b)]
    (hη : Spec.algebraMap R L ≫ b = Spec.algebraMap K L ≫ Spec.algebraMap F K ≫ a)
    {kₛ : Type} [Field kₛ] (s : Spec (.of kₛ) ⟶ S)
    [IsIntegral (pullback s c : Scheme)] [IsProper (pullback.fst s c)]
    [SmoothOfRelativeDimension 1 (pullback.fst s c)] [GeometricallyIntegral (pullback.fst s c)]
    [Algebra kₛ (ResidueField R)]
    (hs : Spec.map (CommRingCat.ofHom (residue R)) ≫ b =
      Spec.algebraMap kₛ (ResidueField R) ≫ s) :
    geometricGenus k cX = geometricGenus kₛ (pullback.fst s c) := by
  let : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
  let t := Spec.algebraMap K L ≫ Spec.algebraMap F K
  have ht : Spec.algebraMap k L = t ≫ Spec.algebraMap k F := by
    have hf : Spec.algebraMap F K ≫ Spec.algebraMap k F = Spec.algebraMap k K := by
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq k F K).symm)
    unfold t
    rw [Category.assoc, hf, ← Spec.map_comp]
    rfl
  have hη' : Spec.algebraMap R L ≫ b = t ≫ a := hη.trans (Category.assoc _ _ _).symm
  let W := pullback t g
  let w := pullback.fst t g
  let q := pullback.snd t g
  have hWX : IsPullback w (q ≫ p) (Spec.algebraMap k L) (jX ≫ cX) := by
    rw [ht]
    exact (IsPullback.of_hasPullback t g).paste_vert hX
  have hWU : IsPullback w (q ≫ u) (t ≫ a) (i ≫ c) :=
    (IsPullback.of_hasPullback t g).paste_vert hU
  have : IsIntegral CX := GeometricallyIntegral.isIntegral_of_subsingleton cX
  have : IsIntegral (pullback (Spec.algebraMap k L) (jX ≫ cX) : Scheme) :=
    originalGeometricOpen_isIntegral k L cX jX
  have : Nonempty W := ⟨hWX.isoPullback.inv (Classical.choice inferInstance)⟩
  have : IsIntegral W := isIntegral_of_isOpenImmersion hWX.isoPullback.hom
  let cR := pullback.snd c b
  let η := Spec.algebraMap R L
  have hD : IsPullback (pullback.snd cR η) (pullback.fst cR η ≫ pullback.fst c b)
      (t ≫ a) c :=
    hη' ▸ (IsPullback.of_hasPullback cR η).flip.paste_vert (IsPullback.of_hasPullback c b).flip
  exact (geometricGenus_eq_genusFF_of_open_fibre k L cX jX hWX).trans
    ((genusFF_eq_of_open_fibre i hD hWU).symm.trans
      (genusFF_eq_geometricGenus_of_completedFibre c b s hs L))

end AnabelianGeometry.WeightFiltration
