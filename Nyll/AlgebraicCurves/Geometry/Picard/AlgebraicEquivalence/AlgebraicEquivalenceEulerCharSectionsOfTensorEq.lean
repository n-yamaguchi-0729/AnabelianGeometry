/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.FibreRank
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.TwoAffineFibreCechRank
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.TwoAffineEulerCharacteristicConstancy
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.SchemeTheory.Morphisms.GeometricallyIntegralDescent
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase

/-! # Euler numbers in a connected family -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open MonoidalCategory
open scoped TensorProduct

section Evaluation

variable {R : Type u} [CommRing R] {C T : Scheme.{u}} (c : C ⟶ Spec (.of R))
  (t : T ⟶ Spec (.of R))

/-- The fibre Euler characteristic computed on a specified two-affine cover. -/
noncomputable def fibreEulerOn (M : (pullback c t).Modules)
    {k : Type u} [Field k] (s : Spec (.of k) ⟶ T)
    (V : (pullback (pullback.snd c t) s).TwoAffineOpenCover) : ℤ :=
  (Module.finrank k (V.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H0 : ℤ) -
    Module.finrank k (V.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H1

/-- A single integer works on an open neighbourhood for every field
extension and for every choice of two affine charts. -/
theorem localFibreEuler [IsLocallyNoetherian T] [IsProper c] [Flat c]
    (V : C.TwoAffineOpenCover) {M : (pullback c t).Modules}
    (line : Scheme.Modules.IsInvertible M) (x : T) :
    ∃ (U : Set T) (d : ℤ), IsOpen U ∧ x ∈ U ∧
      ∀ (k : Type u) [Field k] (s : Spec (.of k) ⟶ T), s (IsLocalRing.closedPoint k) ∈ U →
        Nonempty (pullback (pullback.snd c t) s).TwoAffineOpenCover ∧
          ∀ W, fibreEulerOn c t M s W = d := by
  obtain ⟨U, aff, mem, _⟩ :=
    exists_isAffineOpen_mem_and_subset (x := x) (U := (⊤ : T.Opens)) trivial
  let A : Type u := Γ(T, U)
  have : IsOpenImmersion aff.fromSpec := aff.isOpenImmersion_fromSpec
  let : Algebra R A := Scheme.TwoAffineOpenCover.algebraOfHom t U
  have : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U, aff⟩
  let y := pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)
  let D := V.pullback c A
  obtain ⟨i, sq, _⟩ :=
    Scheme.TwoAffineOpenCover.exists_isPullback_snd_specMap_algebraOfHom c t U aff
  let χ (L : (pullback c t).Modules) (q : PrimeSpectrum A) : ℤ :=
    let S := D.sectionsOf y ((Scheme.Modules.pullback i).obj L)
    let d := S.cechDiff.baseChange q.asIdeal.ResidueField
    (Module.finrank q.asIdeal.ResidueField (LinearMap.ker d) : ℤ) -
      Module.finrank q.asIdeal.ResidueField
        ((q.asIdeal.ResidueField ⊗[A] S.M01) ⧸ LinearMap.range d)
  have localχ (L : (pullback c t).Modules) (line : Scheme.Modules.IsInvertible L) :
      IsLocallyConstant (χ L) :=
    Scheme.TwoAffineOpenCover.isLocallyConstant_finrank_ker_sub_finrank_coker_cechDiff_baseChange
      y D _ (line.pullback i)
  obtain ⟨p, hp⟩ : x ∈ Set.range aff.fromSpec := by rw [aff.range_fromSpec]; exact mem
  let level := {q | χ M q = χ M p}
  refine ⟨aff.fromSpec '' level, χ M p,
    aff.fromSpec.isOpenEmbedding.isOpenMap _ ((localχ M line).isOpen_fiber _),
    ⟨p, rfl, hp⟩, ?_⟩
  rintro k _ s ⟨q, hq, e⟩
  obtain ⟨W, all⟩ :=
    exists_twoAffineOpenCover_fibre_finrank_eq_finrank_cechDiff_baseChange_residueField
      c t aff.fromSpec y i sq D q s e.symm
  refine ⟨⟨W⟩, fun W' => ?_⟩
  have : IsSeparated (fibreAt c t s) :=
    inferInstanceAs (IsSeparated (pullback.snd (pullback.snd c t) s))
  have dims := FibreRank.independent (fibreAt c t s) (fibreModule c t s M)
    (line.pullback _) W' W
  exact (congrArg₂ (fun a b : ℕ => (a : ℤ) - b)
    ((dims 0).trans (all M line).1) ((dims 1).trans (all M line).2)).trans hq

theorem fibreEuler_equal [IsLocallyNoetherian T] [PreirreducibleSpace T]
    [IsProper c] [Flat c] (V : C.TwoAffineOpenCover) {M : (pullback c t).Modules}
    (line : Scheme.Modules.IsInvertible M)
    {k k' : Type u} [Field k] [Field k'] (s : Spec (.of k) ⟶ T) (s' : Spec (.of k') ⟶ T)
    (W : (pullback (pullback.snd c t) s).TwoAffineOpenCover)
    (W' : (pullback (pullback.snd c t) s').TwoAffineOpenCover) :
    fibreEulerOn c t M s W = fibreEulerOn c t M s' W' := by
  obtain ⟨U, d, a, x, u⟩ := localFibreEuler c t V line (s (IsLocalRing.closedPoint k))
  obtain ⟨U', d', b, y, v⟩ := localFibreEuler c t V line (s' (IsLocalRing.closedPoint k'))
  obtain ⟨z, left, right⟩ := nonempty_preirreducible_inter a b ⟨_, x⟩ ⟨_, y⟩
  have atZ := Scheme.fromSpecResidueField_apply z (IsLocalRing.closedPoint (T.residueField z))
  obtain ⟨⟨B⟩, i⟩ := u _ (T.fromSpecResidueField z) (atZ.symm ▸ left)
  have j := (v _ (T.fromSpecResidueField z) (atZ.symm ▸ right)).2 B
  exact ((u k s x).2 W).trans (((i B).symm.trans j).trans ((v k' s' y).2 W').symm)

end Evaluation

section Endpoints

variable {k : Type u} [Field k] {A T : Scheme.{u}} {a : A ⟶ Spec (.of k)}
  {t : T ⟶ Spec (.of k)}

/-- Evaluate a family at a rational point without changing its base field. -/
theorem endpointEuler (V : A.TwoAffineOpenCover) (s : SchemeHomOver (𝟙 _) t)
    (F : (pullback a t).Modules) (L : A.Modules)
    (i : (Scheme.Modules.pullback (baseChangeSnd a s)).obj F ≅
      (Scheme.Modules.pullback (pullback.fst a (𝟙 _))).obj L) :
    ∃ W, fibreEulerOn a t F s.val W =
      (Module.finrank k (V.sectionsOf a L).H0 : ℤ) - Module.finrank k (V.sectionsOf a L).H1 := by
  let e := fibreIso a t s.val (𝟙 _) s.property
  let φ := e ≪≫ asIso (pullback.fst a (𝟙 _))
  have rel : φ.hom ≫ a = fibreAt a t s.val := by
    change (e.hom ≫ pullback.fst a (𝟙 _)) ≫ a = _
    rw [Category.assoc, pullback.condition, Category.comp_id]
    exact fibreIso_hom_snd a t s.val (𝟙 _) s.property
  let iden : fibreModule a t s.val F ≅ (Scheme.Modules.pullback φ.hom).obj L :=
    fibreModuleIso a t s.val (𝟙 _) s.property F ≪≫ (Scheme.Modules.pullback e.hom).mapIso i ≪≫
      (Scheme.Modules.pullbackComp _ _).app L
  obtain ⟨W, _, _, ⟨u⟩, ⟨v⟩⟩ := Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso
    (fibreAt a t s.val) a φ rel V L _ iden
  exact ⟨W, congrArg₂ (fun x y : ℕ => (x : ℤ) - y) u.finrank_eq v.finrank_eq⟩

end Endpoints

theorem IsAlgEquivZero.eulerChar_sectionsOf_tensor_eq
    {k : Type u} [Field k] {A : Scheme.{u}} (a : A ⟶ Spec (CommRingCat.of k)) [IsProper a]
    (𝒱 : A.TwoAffineOpenCover) (L M : A.Modules)
    (_hL : Scheme.Modules.IsInvertible L) (hM : Scheme.Modules.IsInvertible M)
    (h0 : RelPicard.IsAlgEquivZero a L) :
    (Module.finrank k (𝒱.sectionsOf a (L ⊗ M)).H0 : ℤ) - Module.finrank k (𝒱.sectionsOf a (L ⊗
        M)).H1
      = (Module.finrank k (𝒱.sectionsOf a M).H0 : ℤ) - Module.finrank k (𝒱.sectionsOf a M).H1 := by
  obtain ⟨T, t, ft, gi, N, inv, x, y, ⟨i⟩, ⟨j⟩⟩ := h0
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian t
  have : IsIntegral T := GeometricallyIntegral.isIntegral_of_flat_of_universallyOpen t
  let F := N ⊗ (Scheme.Modules.pullback (pullback.fst a t)).obj M
  have line : Scheme.Modules.IsInvertible F := inv.tensor (hM.pullback _)
  let P := Scheme.Modules.pullback (pullback.fst a (𝟙 (Spec (.of k))))
  let factor (s : SchemeHomOver (𝟙 _) t) :
      (Scheme.Modules.pullback (baseChangeSnd a s)).obj F ≅
        (Scheme.Modules.pullback (baseChangeSnd a s)).obj N ⊗ P.obj M :=
    Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫
      (Iso.refl _ ⊗ᵢ ((Scheme.Modules.pullbackComp _ _).app M ≪≫
        (Scheme.Modules.pullbackCongr (baseChangeSnd_over_curve a s)).app M))
  obtain ⟨U, left⟩ := endpointEuler 𝒱 y F (L ⊗ M)
    (factor y ≪≫ (j ⊗ᵢ Iso.refl _) ≪≫ (Scheme.Modules.pullbackTensorObjIso _ _ _).symm)
  obtain ⟨W, right⟩ := endpointEuler 𝒱 x F M (factor x ≪≫ (i ⊗ᵢ Iso.refl _) ≪≫ (λ_ _))
  exact left.symm.trans ((fibreEuler_equal a t 𝒱 line y.val x.val U W).trans right)

end AlgebraicGeometry.RelPicard

end
