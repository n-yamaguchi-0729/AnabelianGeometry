/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.InvertibleTwistModulePullbackIso

public import Nyll.AlgebraicCurves.Geometry.Picard.Divisors.RelativeDivisorEqPullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Divisors.RelativeDivisorTwistModuleIso
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.RelativeDivisorAlgebraicEquivalenceTwistModuleFibre
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.OpensRangeSubsetIffSubsingletonH1Fibre
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapDataIsAffineOpenLePreimage
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.IdealProductDivisor
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.IsUniversalProper
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.IsUniversal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealMulLeftCancel
public import Nyll.SchemeTheory.CategoryTheory.OverTotalPresheaf

/-! # Pullback of the open chart of the degree-zero Picard functor

The chart map is the restriction of a class on the entire divisor scheme. We
test equality in a common slice and identify maps to the divisor scheme by
cancelling the fixed summand in a family of divisors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open NeronModelInfra AlgebraicGeometry.SmoothProperCurve

universe u

namespace AlgebraicGeometry.RelPicard

section

variable {R : Type u} [CommRing R] {C T Y Z : Scheme.{u}} {c : C ⟶ Spec (.of R)}
  {ε : SchemeHomOver (𝟙 _) c} {t : T ⟶ Spec (.of R)} {y : Y ⟶ Spec (.of R)}
  {z : Z ⟶ Spec (.of R)}

/-- The classifying map of a fibrewise algebraically trivial bundle. -/
noncomputable def classArrow (L : RigidifiedLineBundle c ε t)
    (hL : FibrewiseAlgEquivZero L) :
    uliftYoneda.{u + 1}.obj T ⟶ (relSubPicPresheaf c ε (algEquivZeroCut c ε)).overTotal :=
  uliftYonedaEquiv.symm ⟨t, ⟨Quotient.mk _ L, hL⟩⟩

private theorem restrictClass (L : RigidifiedLineBundle c ε t) (hL : FibrewiseAlgEquivZero L)
    (a : SchemeHomOver z t) :
    uliftYonedaEquiv (uliftYoneda.{u + 1}.map a.val ≫ classArrow L hL) =
      Functor.OverTotal.ofFibre (G := relSubPicPresheaf c ε (algEquivZeroCut c ε))
        (Over.mk z) ⟨Quotient.mk _ (L.pullbackAlong a),
          (algEquivZeroCut c ε).pullback_mem _ _ a L hL⟩ := by
  let f : Over.mk z ⟶ Over.mk t := Over.homMk a.val a.property
  let q : (relSubPicPresheaf c ε (algEquivZeroCut c ε)).obj (op (Over.mk t)) :=
    ⟨Quotient.mk _ L, hL⟩
  erw [← uliftYonedaEquiv_naturality _ a.val.op, classArrow, Equiv.apply_symm_apply]
  erw [← Functor.OverTotal.ofFibre_mk (G := relSubPicPresheaf c ε (algEquivZeroCut c ε)) t q]
  refine (Functor.OverTotal.map_ofFibre
    (G := relSubPicPresheaf c ε (algEquivZeroCut c ε)) f q).trans ?_
  apply congrArg (Functor.OverTotal.ofFibre (G := relSubPicPresheaf c ε (algEquivZeroCut c ε))
    (Over.mk z))
  apply Subtype.ext
  rw [relSubPicPresheaf_map_coe]
  rfl

theorem compareClasses (M : RigidifiedLineBundle c ε y) (hm : FibrewiseAlgEquivZero M)
    (L : RigidifiedLineBundle c ε t) (hl : FibrewiseAlgEquivZero L)
    (a : SchemeHomOver z y) (b : SchemeHomOver z t) :
    uliftYoneda.{u + 1}.map a.val ≫ classArrow M hm =
      uliftYoneda.{u + 1}.map b.val ≫ classArrow L hl ↔
        Nonempty ((M.pullbackAlong a).L ≅ (L.pullbackAlong b).L) := by
  erw [← (uliftYonedaEquiv.{u + 1, u, u + 1}).injective.eq_iff, restrictClass, restrictClass,
    (Functor.OverTotal.ofFibre_injective (G := relSubPicPresheaf c ε (algEquivZeroCut c ε))
      (Over.mk z)).eq_iff]
  exact ⟨fun e => Quotient.exact (congrArg Subtype.val e), fun i => Subtype.ext (Quotient.sound i)⟩

variable [IsProper c] [SmoothOfRelativeDimension 1 c] (n : ℕ)
  {e : ℕ} (B : RelEffCartierDiv c e (𝟙 _))

/-- Vanishing of first cohomology on the twisted fibre. -/
abbrev hOneVanishes (L : RigidifiedLineBundle c ε t) {k : Type u} [Field k]
    (s : Spec (.of k) ⟶ T) :=
  ∀ W : (pullback (pullback.snd c t) s).TwoAffineOpenCover,
    Subsingleton (W.sectionsOf (fibreAt c t s)
      (fibreModule c t s (L.L ⊗ chartFactor ε n B t))).H1

omit [IsProper c] [SmoothOfRelativeDimension 1 c] in
private theorem vanishingIso {L M : RigidifiedLineBundle c ε t} (i : L.L ≅ M.L)
    {k : Type u} [Field k] (s : Spec (.of k) ⟶ T) :
    hOneVanishes n B L s → hOneVanishes n B M s := by
  intro h W
  let j := (Scheme.Modules.pullback (pullback.fst (pullback.snd c t) s)).mapIso
    (i ⊗ᵢ Iso.refl (chartFactor ε n B t))
  obtain ⟨V, _, _, _, ⟨e₁⟩⟩ := Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso
    (fibreAt c t s) (fibreAt c t s) (Iso.refl _) (Category.id_comp _) W _ _
    (j ≪≫ ((Scheme.Modules.pullbackId _).app _).symm)
  have := h V
  exact e₁.symm.toEquiv.subsingleton

private theorem vanishingAlong (L : RigidifiedLineBundle c ε t) (a : SchemeHomOver z t)
    {k : Type u} [Field k] (s : Spec (.of k) ⟶ Z) :
    hOneVanishes n B (L.pullbackAlong a) s ↔ hOneVanishes n B L (s ≫ a.val) := by
  obtain ⟨f, g⟩ := chartFibreCovers ε n B a L s
  constructor
  · intro h W
    obtain ⟨V, _, ⟨i⟩⟩ := g W
    have := h V
    exact i.symm.toEquiv.subsingleton
  · intro h W
    obtain ⟨V, _, ⟨i⟩⟩ := f W
    have := h V
    exact i.symm.toEquiv.subsingleton

private theorem vanishingRange (L : RigidifiedLineBundle c ε t) (U : T.Opens)
    (test : ∀ (k : Type u) [Field k] (s : Spec (.of k) ⟶ T),
      Set.range ⇑s ⊆ (U : Set T) ↔ hOneVanishes n B L s)
    (a : SchemeHomOver z t) :
    Set.range ⇑a.val ⊆ Set.range ⇑U.ι ↔
      ∀ (k : Type u) [Field k] (s : Spec (.of k) ⟶ Z),
        hOneVanishes n B (L.pullbackAlong a) s := by
  rw [Scheme.Opens.range_ι]
  constructor
  · intro h k _ s
    apply (vanishingAlong n B L a s).2
    apply (test k _).1
    rintro _ ⟨p, rfl⟩
    exact h ⟨s p, (Scheme.Hom.comp_apply _ _ p).symm⟩
  · rintro h _ ⟨p, rfl⟩
    let s := Z.fromSpecResidueField p
    have hs : p ∈ Set.range ⇑s := by
      change p ∈ Set.range ⇑(Z.fromSpecResidueField p)
      rw [Scheme.range_fromSpecResidueField]
      exact rfl
    obtain ⟨q, hq⟩ := hs
    exact (test _ _).2 ((vanishingAlong n B L a s).1 (h _ s))
      ⟨q, (Scheme.Hom.comp_apply _ _ q).trans (congrArg a.val hq)⟩

private theorem distinguish {g r : ℕ} (P : RelEffCartierDiv c r y)
    (A : RelEffCartierDiv c g y) (univ : A.IsUniversal)
    (eq : P.I = A.I * (B.pullbackAlong y (Category.comp_id y)).I)
    (a b : SchemeHomOver z y)
    (same : P.pullbackAlong a.val a.property = P.pullbackAlong b.val b.property) :
    a.val = b.val := by
  have prod := congrArg RelEffCartierDiv.I same
  rw [residualFamily B P A eq a, residualFamily B P A eq b, mul_comm,
    mul_comm (A.pullbackAlong b.val b.property).I] at prod
  have h := (B.pullbackAlong z (Category.comp_id z)).isInvertible_I.mul_left_cancel prod
  exact (univ.eq_lift (D := A.pullbackAlong b.val b.property) a.property h).trans
    (univ.eq_lift b.property (pullsBackOver_pullbackAlong A b.val b.property)).symm

end

/-- The pullback property for a specified universal divisor and its specified vanishing open. -/
theorem divisorChart_pullback
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (g e : ℕ) (Dγ : RelEffCartierDiv c e (𝟙 (Spec (CommRingCat.of R))))
    (hχ : ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
      (𝒲 : (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R)))) x).TwoAffineOpenCover),
      (Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
          (fibreModule c (𝟙 _) x (sectionTwist c ε (𝟙 _) (g + e) ⊗ Dγ.idealModule))).H0 : ℤ) -
        Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
          (fibreModule c (𝟙 _) x (sectionTwist c ε (𝟙 _) (g + e) ⊗ Dγ.idealModule))).H1 = 1)
    {Y : Scheme.{u}} (y : Y ⟶ Spec (.of R)) (A : RelEffCartierDiv c g y)
    (universal : A.IsUniversal) (P : RelEffCartierDiv c (g + e) y)
    (splitP : P.I = A.I * (Dγ.pullbackAlong y (Category.comp_id y)).I)
    (M : RigidifiedLineBundle c ε y) (hm : FibrewiseAlgEquivZero M)
    (model : M.L ≅ P.twistModule c ε) (V : Y.Opens)
    (vtest : ∀ (k : Type u) [Field k] (s : Spec (.of k) ⟶ Y),
      Set.range ⇑s ⊆ (V : Set Y) ↔ hOneVanishes (g + e) Dγ M s) :
      ∀ ⦃T : Scheme.{u}⦄
        (x : uliftYoneda.{u + 1}.obj T ⟶ (relSubPicPresheaf c ε (algEquivZeroCut c ε)).overTotal),
        LocallyOfFiniteType (uliftYonedaEquiv x).1 →
        ∃ (U : T.Opens) (φ : (↑U : Scheme.{u}) ⟶ V.toScheme),
          (∀ (L : RigidifiedLineBundle c ε (uliftYonedaEquiv x).1),
              Quotient.mk _ L = (uliftYonedaEquiv x).2.val →
            ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T),
              Set.range ⇑s ⊆ (U : Set T) ↔
                ∀ (𝒲 : (pullback (pullback.snd c (uliftYonedaEquiv x).1) s).TwoAffineOpenCover),
                  Subsingleton (𝒲.sectionsOf (fibreAt c (uliftYonedaEquiv x).1 s)
                      (fibreModule c (uliftYonedaEquiv x).1 s
                    (L.L ⊗ (sectionTwist c ε (uliftYonedaEquiv x).1 (g + e) ⊗
                      (Dγ.pullbackAlong (uliftYonedaEquiv x).1
                          (Category.comp_id _)).idealModule)))).H1) ∧
          uliftYoneda.{u + 1}.map φ ≫ uliftYoneda.{u + 1}.map V.ι ≫ classArrow M hm =
              uliftYoneda.{u + 1}.map U.ι ≫ x ∧
          ∀ ⦃T' : Scheme.{u}⦄ (ψ : T' ⟶ T) (φ' : T' ⟶ V.toScheme),
            LocallyOfFiniteType (ψ ≫ (uliftYonedaEquiv x).1) →
            uliftYoneda.{u + 1}.map φ' ≫ uliftYoneda.{u + 1}.map V.ι ≫ classArrow M hm =
              uliftYoneda.{u + 1}.map ψ ≫ x →
            ∃ χ : T' ⟶ ↑U, χ ≫ U.ι = ψ ∧ χ ≫ φ = φ' := by
  intro T x hx
  obtain ⟨q, rfl⟩ := uliftYonedaEquiv.symm.surjective x
  rw [Equiv.apply_symm_apply] at hx ⊢
  change (relSubPicPresheaf c ε (algEquivZeroCut c ε)).OverTotal T at q
  obtain ⟨t, ξ, hξ⟩ := q
  obtain ⟨L, rfl⟩ := Quotient.exists_rep ξ
  change FibrewiseAlgEquivZero L at hξ
  have finite : LocallyOfFiniteType t := hx
  obtain ⟨U, utest⟩ := exists_opens_range_subset_iff_forall_subsingleton_H1_fibre R c ε h𝔉 t
    _ (L.isInvertible.tensor (chartFactor_line ε (g + e) Dγ t))
  obtain ⟨D, E, splitD, ⟨tw⟩⟩ :=
    exists_relEffCartierDiv_twistModule_iso_of_subsingleton_H1 R c ε h𝔉 g e _ rfl Dγ hχ
      t L hξ U (fun k _ s => (utest k s).mp)
  let a : SchemeHomOver (U.ι ≫ t) y := ⟨universal.lift E, universal.lift_comp E⟩
  let b : SchemeHomOver (U.ι ≫ t) t := ⟨U.ι, rfl⟩
  have recover : P.pullbackAlong a.val a.property = D := by
    apply RelEffCartierDiv.ext
    rw [residualFamily Dγ P A splitP a, splitD]
    exact congrArg (fun H : RelEffCartierDiv c g (U.ι ≫ t) =>
      H.I * (Dγ.pullbackAlong (U.ι ≫ t) (Category.comp_id _)).I) (universal.pullbackAlong_lift E)
  obtain ⟨i⟩ := RelEffCartierDiv.nonempty_twistModule_pullbackAlong_iso_pullback c ε a P
  rw [recover] at i
  let j : (M.pullbackAlong a).L ≅ (L.pullbackAlong b).L :=
    (Scheme.Modules.pullback (baseChangeSnd c a)).mapIso model ≪≫ i.symm ≪≫ tw
  have good := (vanishingRange (g + e) Dγ L U utest b).mp (Set.Subset.refl _)
  have into := (vanishingRange (g + e) Dγ M V vtest a).mpr
    (fun k _ s => vanishingIso (g + e) Dγ j.symm s (good k s))
  let f := IsOpenImmersion.lift V.ι a.val into
  have fac : f ≫ V.ι = a.val := IsOpenImmersion.lift_fac _ _ _
  refine ⟨U, f, ?_, ?_, ?_⟩
  · intro L' h k _ s
    obtain ⟨e'⟩ : Nonempty (L'.L ≅ L.L) := Quotient.exact h
    exact (utest k s).trans ⟨vanishingIso _ Dγ e'.symm s, vanishingIso _ Dγ e' s⟩
  · rw [← Category.assoc, ← Functor.map_comp, fac]
    exact (compareClasses M hm L hξ a b).mpr ⟨j⟩
  intro Z p w hp hw
  rw [← Category.assoc, ← Functor.map_comp] at hw
  change uliftYoneda.map (w ≫ V.ι) ≫ classArrow M hm =
    uliftYoneda.map p ≫ classArrow L hξ at hw
  have base : (w ≫ V.ι) ≫ y = p ≫ t := by
    have eq := congrArg uliftYonedaEquiv.{u + 1, u, u + 1} hw
    erw [← uliftYonedaEquiv_naturality _ (w ≫ V.ι).op, ← uliftYonedaEquiv_naturality _ p.op,
      classArrow, classArrow, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at eq
    exact congrArg Sigma.fst eq
  let u : SchemeHomOver (p ≫ t) y := ⟨w ≫ V.ι, base⟩
  let v : SchemeHomOver (p ≫ t) t := ⟨p, rfl⟩
  obtain ⟨iso⟩ := (compareClasses M hm L hξ u v).mp hw
  have inside : Set.range ⇑u.val ⊆ Set.range ⇑V.ι := by
    rintro _ ⟨z, rfl⟩
    exact ⟨w z, (Scheme.Hom.comp_apply w V.ι z).symm⟩
  have vanish := (vanishingRange (g + e) Dγ M V vtest u).mp inside
  obtain ⟨comparison⟩ :=
    RelEffCartierDiv.nonempty_twistModule_pullbackAlong_iso_pullback c ε u P
  have ft : LocallyOfFiniteType (p ≫ t) := hp
  obtain ⟨rangeP, unique⟩ := relEffCartierDiv_eq_pullbackAlong_of_twistModule_iso
    R c ε h𝔉 g e _ rfl Dγ hχ t L hξ U (fun k _ s => (utest k s).mpr)
    D E splitD ⟨tw⟩ _ v _ _ (residualFamily Dγ P A splitP u) ⟨comparison ≪≫
      (Scheme.Modules.pullback (baseChangeSnd c u)).mapIso model.symm ≪≫ iso⟩
    (fun k _ s => vanishingIso (g + e) Dγ iso s (vanish k s))
  have sub : Set.range ⇑p ⊆ Set.range ⇑U.ι := by rw [Scheme.Opens.range_ι]; exact rangeP
  let l := IsOpenImmersion.lift U.ι p sub
  have hl : l ≫ U.ι = p := IsOpenImmersion.lift_fac _ _ _
  refine ⟨l, hl, (cancel_mono V.ι).mp ?_⟩
  rw [Category.assoc, fac]
  let r : SchemeHomOver (p ≫ t) y :=
    ⟨l ≫ a.val, by rw [Category.assoc, a.property, ← Category.assoc, hl]⟩
  apply distinguish Dγ P A universal splitP r u
  have e' := unique l hl
  rw [← recover, RelEffCartierDiv.pullbackAlong_comp] at e'
  exact e'.symm

theorem exists_openChart_relSubPicPresheaf_algEquivZeroCut_of_relEffCartierDiv
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (g e r : ℕ) (hr : g + e = r) (Dγ : RelEffCartierDiv c e (𝟙 (Spec (CommRingCat.of R))))
    (hχ : ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
      (𝒲 : (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R)))) x).TwoAffineOpenCover),
      (Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
          (fibreModule c (𝟙 _) x (sectionTwist c ε (𝟙 _) r ⊗ Dγ.idealModule))).H0 : ℤ) -
        Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
          (fibreModule c (𝟙 _) x (sectionTwist c ε (𝟙 _) r ⊗ Dγ.idealModule))).H1 = 1) :
    ∃ (X : Scheme.{u})
      (f : uliftYoneda.{u + 1}.obj X ⟶ (relSubPicPresheaf c ε (algEquivZeroCut c ε)).overTotal),
      LocallyOfFiniteType (uliftYonedaEquiv f).1 ∧
      ∀ ⦃T : Scheme.{u}⦄
        (x : uliftYoneda.{u + 1}.obj T ⟶ (relSubPicPresheaf c ε (algEquivZeroCut c ε)).overTotal),
        LocallyOfFiniteType (uliftYonedaEquiv x).1 →
        ∃ (U : T.Opens) (φ : (↑U : Scheme.{u}) ⟶ X),
          (∀ (L : RigidifiedLineBundle c ε (uliftYonedaEquiv x).1),
              Quotient.mk _ L = (uliftYonedaEquiv x).2.val →
            ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T),
              Set.range ⇑s ⊆ (U : Set T) ↔
                ∀ (𝒲 : (pullback (pullback.snd c (uliftYonedaEquiv x).1) s).TwoAffineOpenCover),
                  Subsingleton (𝒲.sectionsOf (fibreAt c (uliftYonedaEquiv x).1 s)
                      (fibreModule c (uliftYonedaEquiv x).1 s
                    (L.L ⊗ (sectionTwist c ε (uliftYonedaEquiv x).1 r ⊗
                      (Dγ.pullbackAlong (uliftYonedaEquiv x).1
                          (Category.comp_id _)).idealModule)))).H1) ∧
          uliftYoneda.{u + 1}.map φ ≫ f = uliftYoneda.{u + 1}.map U.ι ≫ x ∧
          ∀ ⦃T' : Scheme.{u}⦄ (ψ : T' ⟶ T) (φ' : T' ⟶ X),
            LocallyOfFiniteType (ψ ≫ (uliftYonedaEquiv x).1) →
            uliftYoneda.{u + 1}.map φ' ≫ f = uliftYoneda.{u + 1}.map ψ ≫ x →
            ∃ χ : T' ⟶ ↑U, χ ≫ U.ι = ψ ∧ χ ≫ φ = φ' := by
  subst r
  obtain ⟨d, _⟩ := h𝔉 g
  obtain ⟨Y, y, A, universal⟩ :=
    RelEffCartierDiv.exists_isUniversal c d.exists_isAffineOpen_le_preimage_of_finset g
  have proper : IsProper y := universal.isProper
  obtain ⟨P, splitP⟩ := RelEffCartierDiv.exists_I_eq_mul A (Dγ.pullbackAlong y (Category.comp_id y))
  obtain ⟨line, marked⟩ := P.isInvertible_twistModule_and_nonempty_pullback_iso c ε
  let M : RigidifiedLineBundle c ε y := ⟨P.twistModule c ε, line, marked⟩
  have hm : FibrewiseAlgEquivZero M := fun k _ _ s =>
    P.isAlgEquivZero_twistModule_fibre c ε k s
  obtain ⟨V, vtest⟩ := exists_opens_range_subset_iff_forall_subsingleton_H1_fibre R c ε h𝔉 y
    _ (M.isInvertible.tensor (chartFactor_line ε (g + e) Dγ y))
  refine ⟨V, uliftYoneda.map V.ι ≫ classArrow M hm, ?_, ?_⟩
  · erw [← uliftYonedaEquiv_naturality _ V.ι.op, classArrow, Equiv.apply_symm_apply]
    change LocallyOfFiniteType (V.ι ≫ y)
    infer_instance
  exact divisorChart_pullback R c ε h𝔉 g e Dγ hχ y A universal P splitP M hm (Iso.refl _) V vtest

end AlgebraicGeometry.RelPicard
