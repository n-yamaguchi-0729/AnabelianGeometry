/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.SchemeTheory.Modules.FiniteType.FiniteBySections
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Projective.InvertibleTensorPow
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackUnitComposition
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.EqSumSmulPullbackSectionSubsingletonHSucc
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Frames.BasicOpenFrameFramePullback
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjPresentationFiniteBySectionsPullback
public import Nyll.SchemeTheory.Modules.Frames.FrameLinearCombination
public import Nyll.SchemeTheory.Modules.Frames.FrameLocality
public import Nyll.SchemeTheory.Modules.Frames.PullbackFrame
public import Nyll.SchemeTheory.Modules.Frames.ProjectivePresentationFromFrames
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentationIso
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentationBaseChange
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Projective.ProjPresentationLocallyQuasiFinite
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.BaseChange
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Projective.FiniteBySectionsFiniteBySectionsUnit

import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentationCharts
import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackLocalSection

/-!
# Spreading a finite linear system from a geometric fibre

The lifted coordinates may outnumber the coordinates on the fibre. First take
the union of all frame neighborhoods for each lift. After restricting to where
these unions cover, the comparison of linear systems controls the quasi-finite
locus. A second principal localization is absorbed into the first by taking
the numerator of its defining element.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsFrameOn_pullbackLocalSection.PicTanH
  (pullbackComp_hom_app_app_pullbackLocalSection)

namespace AlgebraicGeometry.Scheme.Modules

open AlgebraicGeometry.Scheme.TwoAffineOpenCover (specMap)

attribute [local instance] MvPolynomial.gradedAlgebra

section

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

private theorem factorBaseChange (B C : Type u) [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] [Algebra B C] [IsScalarTower R B C] :
    ∃ q : Limits.pullback f (specMap R C) ⟶ Limits.pullback f (specMap R B),
      q ≫ Limits.pullback.fst f (specMap R B) = Limits.pullback.fst f (specMap R C) ∧
      IsPullback q (Limits.pullback.snd f (specMap R C)) (Limits.pullback.snd f (specMap R B))
        (specMap B C) := by
  have triangle : specMap B C ≫ specMap R B = specMap R C := by
    unfold specMap
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  let p := Limits.pullback.fst f (specMap R C)
  let g := Limits.pullback.snd f (specMap R C)
  have comm : p ≫ f = (g ≫ specMap B C) ≫ specMap R B := by
    rw [Category.assoc, triangle]
    exact Limits.pullback.condition
  refine ⟨Limits.pullback.lift p _ comm, Limits.pullback.lift_fst _ _ _, ?_⟩
  apply IsPullback.of_right _ (Limits.pullback.lift_snd _ _ comm)
    (IsPullback.of_hasPullback f (specMap R B))
  rw [Limits.pullback.lift_fst, triangle]
  exact IsPullback.of_hasPullback f _

private theorem presentFromFrames {M : X.Modules} {d : ℕ}
    (v : Fin (d + 1) → Γ(M, ⊤))
    (cover : ∀ x : X, ∃ i W, x ∈ W ∧ IsFrameOn (v i) W) :
    ∃ Q : M.ProjPresentation f d, Q.σ = v := by
  let U (i : Fin (d + 1)) := ⨆ W : {W : X.Opens // IsFrameOn (v i) W}, W.val
  have full : ⊤ ≤ iSup U := by
    intro x _
    obtain ⟨i, W, hx, frame⟩ := cover x
    exact (le_iSup U i) ((le_iSup (fun W : {W : X.Opens // IsFrameOn (v i) W} =>
      W.val) ⟨W, frame⟩) hx)
  have localFrame (i) : IsFrameOn (v i) (U i) := IsFrameOn.of_iSup _ (fun W => W.property)
  obtain ⟨Q, eq, _⟩ := exists_projPresentation_of_iSup_eq_top f M d v U (top_unique full)
    (fun i _ le => (localFrame i).bijective le_top le)
  exact ⟨Q, eq⟩

private theorem finiteAtField [IsProper f] {d : ℕ}
    {Y : Scheme.{u}} (p : X ⟶ Y) (L : Y.Modules)
    (Q : ((Modules.pullback p).obj L).ProjPresentation f d) {K : Type u} [Field K] [Algebra R K]
    {Z : Scheme.{u}} {q : Z ⟶ X} {g : Z ⟶ Spec (.of K)}
    (base : IsPullback q g f (specMap R K))
    (r : Z ⟶ Y) (hr : q ≫ p = r)
    {n : ℕ} (P : ((Modules.pullback r).obj L).ProjPresentation g n)
    [IsFinite P.toProj] (v : Fin (d + 1) → Γ(L, ⊤))
    (hv : ∀ i, Q.σ i = pullbackLocalSection p (v i))
    (c : Fin (n + 1) → Fin (d + 1) → K)
    (coeff : ∀ i, P.σ i = ∑ j, g.appTop ((Scheme.ΓSpecIso (.of K)).inv (c i j)) •
      (show Γ((Modules.pullback r).obj L, ⊤) from pullbackLocalSection r (v j))) :
    ∀ x : X, f x = specMap R K (⊥ : PrimeSpectrum K) → Q.toProj.QuasiFiniteAt x := by
  subst r
  obtain ⟨T, ht, _, cart⟩ := ProjPresentation.exists_baseChange_of_isPullback base Q
  let D := T.changeModule ((pullbackComp q p).app L)
  have compare (j) : D.σ j = pullbackLocalSection (q ≫ p) (v j) := by
    change ((pullbackComp q p).hom.app L).app ⊤ (T.σ j) = _
    rw [ht, hv]
    exact pullbackComp_hom_app_app_pullbackLocalSection q p L ⊤ (v j)
  have small : LocallyQuasiFinite T.toProj := by
    apply ProjPresentation.locallyQuasiFinite_of_forall_exists_eq_sum_smul P D
    intro i
    exact ⟨c i, by simp only [compare, coeff i]⟩
  have : IsProper (Q.toProj ≫ ProjSpace.π R d) := by rw [Q.toProj_π]; infer_instance
  have : IsProper Q.toProj := IsProper.of_comp _ (ProjSpace.π R d)
  have ft : LocallyOfFiniteType T.toProj :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) cart inferInstance
  intro x hx
  obtain ⟨w, hw, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := specMap R K)
    x (⊥ : PrimeSpectrum K) hx
  have mem := (mem_quasiFiniteLocus_iff _ _).mpr
    ((forall_quasiFiniteAt_iff T.toProj).mpr ⟨ft, small⟩ (base.isoPullback.inv w))
  rw [quasiFiniteLocus_eq_preimage_of_isPullback cart] at mem
  change q (base.isoPullback.inv w) ∈ quasiFiniteLocus Q.toProj at mem
  rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst, hw] at mem
  exact ((mem_quasiFiniteLocus_iff _ _).mp mem).2

end

theorem exists_away_finiteBySections_tensorPow_of_forall_geometricFibre
    (R : Type u) [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    [IsProper f] [Flat f] (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (hfin : ∀ (𝒰 : X.OrderedAffineCover) (n : ℕ), (toOModulePresheaf f (L.tensorPow
      n)).CechFinite 𝒰)
    (hfib : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K], ∃ n : ℕ,
      Scheme.Modules.FiniteBySections
          ((Scheme.Modules.pullback
              (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R K))))).obj
                (L.tensorPow n))
          (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ∧
      ∀ 𝒲 : (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap R K)))).OrderedAffineCover,
        Subsingleton
          ((toOModulePresheaf (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom
            (algebraMap R K))))
              ((Scheme.Modules.pullback
                  (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R K))))).obj
                (L.tensorPow n))).HSucc 𝒲 0))
    (𝔭 : PrimeSpectrum R) :
    ∃ g : R, g ∉ 𝔭.asIdeal ∧ ∃ n : ℕ, 0 < n ∧ Scheme.Modules.FiniteBySections
        ((Scheme.Modules.pullback (Limits.pullback.fst f
            (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g)))))).obj (L.tensorPow
              n))
        (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g)))))
          := by
  classical
  let K := AlgebraicClosure 𝔭.asIdeal.ResidueField
  have ker : RingHom.ker (algebraMap R K) = 𝔭.asIdeal := by
    ext x
    rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply R 𝔭.asIdeal.ResidueField K,
      map_eq_zero_iff _ (algebraMap 𝔭.asIdeal.ResidueField K).injective,
      ← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]
  obtain ⟨n, ⟨k, P, finite⟩, vanish⟩ := hfib K
  let M := L.tensorPow n
  have line : IsInvertible M := hL.tensorPow n
  obtain ⟨d, v, c, lin⟩ := exists_eq_sum_smul_pullbackSection_of_subsingleton_HSucc
    R f M line (fun U => hfin U n) K vanish P.σ
  let r := Limits.pullback.fst f (specMap R K)
  let g := Limits.pullback.snd f (specMap R K)
  obtain ⟨a, ha, gen⟩ := exists_basicOpen_forall_exists_frame_of_frame_pullback
      f M line v K 𝔭 ker (by
    intro z
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (P.chartOpen_cover.ge (show z ∈ ⊤ from trivial))
    apply exists_frame_of_frame_sum_smul ((Modules.pullback r).obj M)
      (fun j => g.appTop ((Scheme.ΓSpecIso (.of K)).inv (c i j)))
      (fun j => pullbackLocalSection r (v j)) z
    refine ⟨P.chartOpen i, hi, fun V hV => ?_⟩
    have fr := P.frame i V hV
    rw [lin i] at fr
    exact fr)
  let B := Localization.Away a
  let p := Limits.pullback.fst f (specMap R B)
  let b := Limits.pullback.snd f (specMap R B)
  let w (i : Fin (d + 1)) : Γ((Modules.pullback p).obj M, ⊤) := pullbackLocalSection p (v i)
  obtain ⟨Q, hQ⟩ := presentFromFrames b w (by
    intro x
    have inside : f (p x) ∈ PrimeSpectrum.basicOpen a := by
      dsimp only [p]
      rw [← Scheme.Hom.comp_apply, Limits.pullback.condition, Scheme.Hom.comp_apply]
      have range : specMap R B (b x) ∈ Set.range (PrimeSpectrum.comap (algebraMap R B)) :=
        ⟨b x, (Spec.map_apply (CommRingCat.ofHom (algebraMap R B)) (b x)).symm⟩
      rw [PrimeSpectrum.localization_away_comap_range B a] at range
      exact range
    obtain ⟨i, U, hx, frame⟩ := gen (p x) inside
    have h : IsFrameOn (v i) U := fun V _ hV => frame V hV
    exact ⟨i, _, hx, h.pullbackLocalSection p⟩)
  have unit : IsUnit (algebraMap R K a) := isUnit_iff_ne_zero.mpr fun zero =>
    ha (ker ▸ (show a ∈ RingHom.ker (algebraMap R K) from zero))
  let : Algebra B K := (IsLocalization.Away.lift a unit).toAlgebra
  have : IsScalarTower R B K :=
    IsScalarTower.of_algebraMap_eq fun y => (IsLocalization.Away.lift_eq a unit y).symm
  obtain ⟨q, eq, square⟩ := factorBaseChange f B K
  have fibre := finiteAtField b p M Q square r eq P v (fun i => congrFun hQ i) c lin
  obtain ⟨u, hu, spread⟩ := Q.exists_finiteBySections_pullback_of_quasiFiniteAt _ fibre
  obtain ⟨m, y, numerator⟩ := IsLocalization.Away.surj a u
  have uK : IsUnit (algebraMap B K u) := isUnit_iff_ne_zero.mpr fun h => hu
    (show algebraMap B K u ∈ (⊥ : Ideal K) from Ideal.mem_bot.mpr h)
  have yK : IsUnit (algebraMap R K y) := by
    rw [IsScalarTower.algebraMap_apply R B K, ← numerator, map_mul, map_pow,
      ← IsScalarTower.algebraMap_apply]
    exact uK.mul (unit.pow m)
  refine ⟨a * y, ?_, ?_⟩
  · rw [← ker, RingHom.mem_ker, map_mul]
    exact (unit.mul yK).ne_zero
  let A := Localization.Away (a * y)
  have product : IsUnit (algebraMap R A a * algebraMap R A y) := by
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (a * y)
  have ua := isUnit_of_mul_isUnit_left product
  let : Algebra B A := (IsLocalization.Away.lift a ua).toAlgebra
  have : IsScalarTower R B A :=
    IsScalarTower.of_algebraMap_eq fun z => (IsLocalization.Away.lift_eq a ua z).symm
  have uy := isUnit_of_mul_isUnit_right product
  rw [IsScalarTower.algebraMap_apply R B A, ← numerator, map_mul] at uy
  obtain ⟨t, ht, cart⟩ := factorBaseChange f B A
  have result := FiniteBySections.of_iso
    (((pullbackComp t p).app M) ≪≫ (pullbackCongr ht).app M)
    (spread A (isUnit_of_mul_isUnit_left uy) t _ cart)
  cases n with
  | succ j => exact ⟨_, Nat.succ_pos j, result⟩
  | zero =>
    exact ⟨1, one_pos, FiniteBySections.of_finiteBySections_unit _
      (FiniteBySections.of_iso (pullbackUnitIso _) result) _ ((hL.tensorPow 1).pullback _)⟩

end AlgebraicGeometry.Scheme.Modules
