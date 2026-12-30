/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.FinrankH0FibreEqOneSubsingletonH1
public import Nyll.AlgebraicCurves.Geometry.Picard.Divisors.RelativeDivisorIEqLineBundleIsoTensorPullback
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.TwistModulePullbackIsoPullback
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealMulInvModuleIsoTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackDual
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap

/-! # Uniqueness of the divisor on a Picard chart -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

namespace AlgebraicGeometry.RelPicard

/-- Fibre cohomology can be computed on matching covers in either presentation. -/
abbrev MatchingCovers {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) (A : X.Modules) (q : Y ⟶ Spec (.of k)) (B : Y.Modules) :=
  ∀ V : Y.TwoAffineOpenCover, ∃ U : X.TwoAffineOpenCover,
    Nonempty ((U.sectionsOf p A).H0 ≃ₗ[k] (V.sectionsOf q B).H0) ∧
    Nonempty ((U.sectionsOf p A).H1 ≃ₗ[k] (V.sectionsOf q B).H1)

private theorem matchCovers {k : Type u} [Field k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {A : X.Modules} {q : Y ⟶ Spec (.of k)} {B : Y.Modules}
    (i : X ≅ Y) (hi : i.hom ≫ q = p) (e : A ≅ (Scheme.Modules.pullback i.hom).obj B) :
    MatchingCovers p A q B := by
  intro V
  obtain ⟨U, _, _, cmp⟩ :=
    Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso p q i hi V B A e
  exact ⟨U, cmp⟩

theorem chartFibreCovers {R : Type u} [CommRing R] {C T Y : Scheme.{u}}
    {c : C ⟶ Spec (.of R)} [IsSeparated c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 _) c) (n : ℕ) {d : ℕ} (D : RelEffCartierDiv c d (𝟙 _))
    {t : T ⟶ Spec (.of R)} {y : Y ⟶ Spec (.of R)} (ψ : SchemeHomOver y t)
    (L : RigidifiedLineBundle c ε t) {k : Type u} [Field k] (s : Spec (.of k) ⟶ Y) :
    let A := fibreModule c t (s ≫ ψ.val) (L.L ⊗ chartFactor ε n D t)
    let B := fibreModule c y s ((L.pullbackAlong ψ).L ⊗ chartFactor ε n D y)
    MatchingCovers (fibreAt c t (s ≫ ψ.val)) A (fibreAt c y s) B ∧
      MatchingCovers (fibreAt c y s) B (fibreAt c t (s ≫ ψ.val)) A := by
  obtain ⟨f, rfl⟩ := ψ
  let a : SchemeHomOver (f ≫ t) t := ⟨f, rfl⟩
  have restrict : Nonempty ((Scheme.Modules.pullback (baseChangeSnd c a)).obj
      (chartFactor ε n D t) ≅ chartFactor ε n D (f ≫ t)) := by
    simpa only [chartFactor, RelEffCartierDiv.pullbackAlong_comp] using
      chartRestriction c ε n (D.pullbackAlong t (Category.comp_id t)) f rfl
  obtain ⟨i, hi, _, h⟩ := Scheme.Modules.exists_iso_pullback_of_isPullback
    _ _ _ _ (isPullback_baseChangeSnd c a) s
  obtain ⟨e⟩ := h (L.L ⊗ chartFactor ε n D t)
  let tensor := Scheme.Modules.pullbackTensorObjIso (baseChangeSnd c a) L.L
    (chartFactor ε n D t) ≪≫ whiskerLeftIso _ restrict.some
  let j := e ≪≫ (Scheme.Modules.pullback i.hom).mapIso
    ((Scheme.Modules.pullback (pullback.fst (pullback.snd c (f ≫ t)) s)).mapIso tensor)
  exact ⟨matchCovers i hi j, matchCovers i.symm (by
    rw [Iso.symm_hom, Iso.inv_comp_eq]
    exact hi.symm)
    (Scheme.Modules.isoPullbackInvOfIso i j)⟩

/-- Pulling back a residual divisor decomposition transports the fixed
divisor from the base directly to the new parameter scheme. -/
theorem residualFamily {C S Y Z : Scheme.{u}} {c : C ⟶ S} {y : Y ⟶ S} {z : Z ⟶ S}
    {e : ℕ} (B : RelEffCartierDiv c e (𝟙 S)) {g r : ℕ} (P : RelEffCartierDiv c r y)
    (A : RelEffCartierDiv c g y)
    (eq : P.I = A.I * (B.pullbackAlong y (Category.comp_id y)).I)
    (a : SchemeHomOver z y) :
    (P.pullbackAlong a.val a.property).I = (A.pullbackAlong a.val a.property).I *
      (B.pullbackAlong z (Category.comp_id z)).I := by
  have hB : (B.pullbackAlong y (Category.comp_id y)).pullbackAlong a.val a.property =
      B.pullbackAlong z (Category.comp_id z) := by
    obtain ⟨φ, rfl⟩ := a
    exact RelEffCartierDiv.pullbackAlong_comp B y (Category.comp_id y) φ rfl
  rw [← hB]
  change P.I.comap _ = A.I.comap _ * (B.pullbackAlong y (Category.comp_id y)).I.comap _
  rw [eq, Stacks.IdealSheaf.comap_mul]

private noncomputable def dropLast {X : Scheme.{u}} {A B : X.Modules}
    (M : X.Modules) (e : A ⊗ B ≅ 𝟙_ X.Modules) : (M ⊗ A) ⊗ B ≅ M :=
  α_ _ _ _ ≪≫ whiskerLeftIso M e ≪≫ ρ_ M

/-- The residual divisor represents the chart bundle up to the restriction
of the untwisted family to the marked section. -/
private theorem chartPresentation {R : Type u} [CommRing R] {C T : Scheme.{u}}
    {c : C ⟶ Spec (.of R)} [IsSeparated c] [SmoothOfRelativeDimension 1 c]
    {ε : SchemeHomOver (𝟙 _) c} {t : T ⟶ Spec (.of R)} (L : RigidifiedLineBundle c ε t)
    {r g e : ℕ} (A : RelEffCartierDiv c g t) (B : RelEffCartierDiv c e t)
    (D : RelEffCartierDiv c r t) (eq : D.I = A.I * B.I)
    (i : D.twistModule c ε ≅ L.L) :
    ∃ N : T.Modules, Scheme.Modules.IsInvertible N ∧ Nonempty (A.lineBundle ≅
      (L.L ⊗ (sectionTwist c ε t r ⊗ B.idealModule)) ⊗
        (Scheme.Modules.pullback (pullback.snd c t)).obj N) := by
  let J := sectionIdeal c ε t ^ r
  have line : J.IsInvertible := (sectionIdeal_line c ε t).pow _
  let F := D.lineBundle ⊗ J.module
  let N := (Scheme.Modules.pullback (rigSection c t ε)).obj F
  have hn : Scheme.Modules.IsInvertible N :=
    (D.isInvertible_I.isInvertible_invModule.tensor line.isInvertible_module).pullback _
  let p := pullback.snd c t
  obtain ⟨eval⟩ := hn.dual.2
  let pair := (Scheme.Modules.pullbackTensorObjIso p (Scheme.Modules.tensorDual N) N).symm ≪≫
    (Scheme.Modules.pullback p).mapIso (β_ _ _ ≪≫ eval) ≪≫ Scheme.Modules.pullbackUnitIso p
  rw [RelEffCartierDiv.twistModule_def, Scheme.Modules.rigidify_def] at i
  let recover : L.L ⊗ (Scheme.Modules.pullback p).obj N ≅ F :=
    whiskerRightIso i.symm _ ≪≫ dropLast F pair
  obtain ⟨split⟩ := A.isInvertible_I.nonempty_mul_invModule_iso_tensor B.isInvertible_I
  let ab := eqToIso (congrArg Scheme.IdealSheafData.invModule eq) ≪≫ split
  obtain ⟨evB⟩ := B.isInvertible_I.isInvertible_module.dual.2
  let residual : D.lineBundle ⊗ B.idealModule ≅ A.lineBundle :=
    whiskerRightIso ab _ ≪≫ dropLast _ (β_ _ _ ≪≫ evB)
  let untwist := dropLast D.lineBundle line.isInvertible_module.dual.2.some
  let finish := (α_ F (sectionTwist c ε t r) B.idealModule).symm ≪≫
    whiskerRightIso untwist _ ≪≫ residual
  refine ⟨N, hn, ⟨Iso.symm ?_⟩⟩
  exact α_ _ _ _ ≪≫ whiskerLeftIso _ (β_ _ _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso recover _ ≪≫ finish

theorem relEffCartierDiv_eq_pullbackAlong_of_twistModule_iso
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec
      (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (g e r : ℕ) (_hr : g + e = r) (Dγ : RelEffCartierDiv c e (𝟙 (Spec (CommRingCat.of R))))
    (hχ : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ Spec
      (CommRingCat.of R))
      (𝒲 : (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R)))) x).TwoAffineOpenCover),
      (Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
          (fibreModule c (𝟙 _) x (sectionTwist c ε (𝟙 _) r ⊗ Dγ.idealModule))).H0 : ℤ) -
        Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
          (fibreModule c (𝟙 _) x (sectionTwist c ε (𝟙 _) r ⊗ Dγ.idealModule))).H1 = 1)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (L : RigidifiedLineBundle c ε t) (hL : FibrewiseAlgEquivZero L) (U : T.Opens)
    (hUmax : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T),
      (∀ (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
        Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s
          (L.L ⊗ (sectionTwist c ε t r ⊗ (Dγ.pullbackAlong t
            (Category.comp_id t)).idealModule)))).H1) → Set.range ⇑s ⊆ (U : Set T))
    (D : RelEffCartierDiv c r (U.ι ≫ t)) (D₀ : RelEffCartierDiv c g (U.ι ≫ t))
    (hD : D.I = D₀.I * (Dγ.pullbackAlong (U.ι ≫ t) (Category.comp_id _)).I)
    (hDL : Nonempty (D.twistModule c ε ≅ (L.pullbackAlong (⟨U.ι, rfl⟩ : SchemeHomOver (U.ι ≫
      t) t)).L))
    {T' : Scheme.{u}} (t' : T' ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t'] (ψ :
      SchemeHomOver t' t)
    (D' : RelEffCartierDiv c r t') (D₀' : RelEffCartierDiv c g t')
    (hD' : D'.I = D₀'.I * (Dγ.pullbackAlong t' (Category.comp_id _)).I)
    (hD'L : Nonempty (D'.twistModule c ε ≅ (L.pullbackAlong ψ).L))
    (h1' : ∀ (k : Type u) [Field k] (s' : Spec (CommRingCat.of k) ⟶ T')
      (𝒲 : (pullback (pullback.snd c t') s').TwoAffineOpenCover),
        Subsingleton (𝒲.sectionsOf (fibreAt c t' s') (fibreModule c t' s'
          ((L.pullbackAlong ψ).L ⊗ (sectionTwist c ε t' r ⊗ (Dγ.pullbackAlong t'
            (Category.comp_id t')).idealModule)))).H1) :
    Set.range ⇑ψ.val ⊆ (U : Set T) ∧
      ∀ (φ : T' ⟶ U) (hφ : φ ≫ U.ι = ψ.val),
        D' = D.pullbackAlong φ (by rw [← Category.assoc, hφ]; exact ψ.property) := by
  obtain ⟨f, rfl⟩ := ψ
  let a : SchemeHomOver (f ≫ t) t := ⟨f, rfl⟩
  let M := L.pullbackAlong a
  let B := Dγ.pullbackAlong (f ≫ t) (Category.comp_id _)
  constructor
  · rintro _ ⟨z, rfl⟩
    let s := T'.fromSpecResidueField z
    have inside := hUmax _ (s ≫ f) (fun W => by
      obtain ⟨V, _, ⟨j⟩⟩ := (chartFibreCovers ε r Dγ a L s).2 W
      have := h1' _ s V
      exact j.symm.toEquiv.subsingleton)
    have point : z ∈ Set.range s := by
      rw [Scheme.range_fromSpecResidueField]
      exact Set.mem_singleton _
    obtain ⟨w, hw⟩ := point
    exact inside ⟨w, (Scheme.Hom.comp_apply s f w).trans (congrArg f hw)⟩
  intro φ hφ
  let u : SchemeHomOver (U.ι ≫ t) t := ⟨U.ι, rfl⟩
  let b : SchemeHomOver (f ≫ t) (U.ι ≫ t) := ⟨φ, by rw [← Category.assoc, hφ]⟩
  have ab : postComp u b = a := Subtype.ext hφ
  let E := D.pullbackAlong φ b.property
  let A := D₀.pullbackAlong φ b.property
  have prod : E.I = A.I * B.I := residualFamily Dγ D D₀ hD b
  obtain ⟨base⟩ := RelEffCartierDiv.nonempty_twistModule_pullbackAlong_iso_pullback c ε b D
  have twist : E.twistModule c ε ≅ M.L :=
    base ≪≫ (Scheme.Modules.pullback _).mapIso hDL.some ≪≫ L.pullbackAlongPullbackAlongIso u b ≪≫
      eqToIso (congrArg (fun x => (L.pullbackAlong x).L) ab)
  obtain ⟨N, hn, ⟨left⟩⟩ := chartPresentation M D₀' B D' hD' hD'L.some
  obtain ⟨P, hp, ⟨right⟩⟩ := chartPresentation M A B E prod twist
  have equal := relEffCartierDiv_I_eq_of_lineBundle_iso_tensor_pullback_of_forall_fibre
    R c ε h𝔉 (f ≫ t) _ (M.isInvertible.tensor (chartFactor_line ε r Dγ (f ≫ t)))
    (fun k _ s V => ⟨h1' k s V, finrank_H0_fibre_eq_one_of_subsingleton_H1
      R c ε r e Dγ hχ _ M (hL.pullback a) k s V (h1' k s V)⟩)
    D₀' A N P hn hp left right
  exact RelEffCartierDiv.ext (hD'.trans ((congrArg (· * B.I) equal).trans prod.symm))

end AlgebraicGeometry.RelPicard
