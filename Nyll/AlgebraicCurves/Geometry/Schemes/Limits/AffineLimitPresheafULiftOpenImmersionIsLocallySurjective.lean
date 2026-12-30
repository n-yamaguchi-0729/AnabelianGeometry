/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.Tactic.Set
public import Nyll.SchemeTheory.CategoryTheory.OverTotalPresheaf
public import Nyll.SchemeTheory.LocalGeometry.LocalRepresentabilityULift
public import Nyll.AlgebraicCurves.Geometry.Schemes.Limits.AffineLimit
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OpenImmersionPresheafOverTotal

/-! # Extending open atlases from finite type test schemes

For two affine probes with the same image, descend the pair of morphisms
and the equality together. The universal property on that finite test
scheme gives the full lift and uniqueness on arbitrary affine probes.
The sieve criterion then provides the charts on all schemes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.AffineLimit

open Scheme.Atlas

variable {R : Type u} [CommRing R] {G : (Over (Spec (.of R)))ᵒᵖ ⥤ Type (u + 1)}

section

variable {A : Type u} [CommRing A] [Algebra R A] {B C : Subalgebra R A}

private theorem tower (h : B ≤ C) :
    (specOverOfSubalgebra R C).left ≫ (specOverOfLE R B C h).left =
      (specOverOfSubalgebra R B).left := by
  change (specOverMap C.val ≫ specOverMap (Subalgebra.inclusion h)).left = _
  rw [specOverMap_comp] ; rfl

/-- Detect equality in the total space by passing to one fibre in the slice. -/
private theorem detect (inj : IsLFPInj G) (fg : B.FG)
    (a b : G.OverTotal (specOver R B).left)
    (ha : a.1 = (specOver R B).hom) (hb : b.1 = (specOver R B).hom)
    (eq : G.overTotal.map (specOverOfSubalgebra R B).left.op a =
      G.overTotal.map (specOverOfSubalgebra R B).left.op b) :
    ∃ (C : Subalgebra R A) (_ : C.FG) (h : B ≤ C),
      G.overTotal.map (specOverOfLE R B C h).left.op a =
      G.overTotal.map (specOverOfLE R B C h).left.op b := by
  let u := Functor.OverTotal.toFibre (specOver R B) a ha
  let v := Functor.OverTotal.toFibre (specOver R B) b hb
  have compare {D : Over (Spec (.of R))} (m : D ⟶ specOver R B) :
      G.overTotal.map m.left.op a = G.overTotal.map m.left.op b ↔ G.map m.op u = G.map m.op v := by
    have left := Functor.OverTotal.map_ofFibre (G := G) m u
    have right := Functor.OverTotal.map_ofFibre (G := G) m v
    unfold u at left
    unfold v at right
    rw [Functor.OverTotal.ofFibre_toFibre] at left right
    rw [left, right]
    exact (Functor.OverTotal.ofFibre_injective (G := G) D).eq_iff
  obtain ⟨C, hc, h, same⟩ := inj A B fg u v ((compare (specOverOfSubalgebra R B)).mp eq)
  exact ⟨C, hc, h, (compare (specOverOfLE R B C h)).mpr same⟩

private theorem finite_stage (fg : B.FG) :
    LocallyOfFiniteType (specOver R B).hom := by
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R B)))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom]
  exact RingHom.finiteType_algebraMap.mpr ((Subalgebra.fg_iff_finiteType B).mp fg)

private theorem finite_source {D : Type u} [CommRing D] [Algebra R D] [Algebra.FiniteType R D]
    (k : Spec (.of A) ⟶ Spec (.of D)) (over : triangle (specOver R D).hom k) :
    descends (specOver R D).hom k := by
  obtain ⟨r, rfl⟩ := Spec.map_surjective k
  have comm : CommRingCat.ofHom (algebraMap R D) ≫ r = CommRingCat.ofHom (algebraMap R A) :=
    Spec.map_injective ((Spec.map_comp _ _).trans over)
  let φ : D →ₐ[R] A := { r.hom with commutes' := ConcreteCategory.congr_hom comm }
  have fg : φ.range.FG := by
    rw [← Algebra.map_top]
    exact Algebra.FiniteType.out.map φ
  refine ⟨φ.range, fg, (specOverMap φ.rangeRestrict).left, Over.w (specOverMap φ.rangeRestrict), ?_⟩
  change (specOverMap φ.range.val ≫ specOverMap φ.rangeRestrict).left = _
  rw [specOverMap_comp] ; rfl

/-- A pair over the same section descends to a pair over a common finite stage.
No separation condition on either target is involved. -/
private theorem pair_stage (inj : IsLFPInj G) {X Y : Scheme.{u}}
    (a : G.OverTotal X) (b : G.OverTotal Y)
    {g : Spec (.of A) ⟶ X} {k : Spec (.of A) ⟶ Y}
    (hg : descends a.1 g) (hk : descends b.1 k)
    (eq : G.overTotal.map g.op a = G.overTotal.map k.op b) :
    ∃ (C : Subalgebra R A) (_ : C.FG) (u : (specOver R C).left ⟶ X)
      (v : (specOver R C).left ⟶ Y),
      (specOverOfSubalgebra R C).left ≫ u = g ∧ (specOverOfSubalgebra R C).left ≫ v = k ∧
      v ≫ b.1 = (specOver R C).hom ∧ G.overTotal.map u.op a = G.overTotal.map v.op b := by
  obtain ⟨D, hd, g₀, baseG, facG⟩ := hg
  obtain ⟨E, he, k₀, baseK, facK⟩ := hk
  let B := D ⊔ E
  let l := specOverOfLE R D B le_sup_left
  let r := specOverOfLE R E B le_sup_right
  let u := l.left ≫ g₀
  let v := r.left ≫ k₀
  have gu : (specOverOfSubalgebra R B).left ≫ u = g :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g₀) (tower (B := D)
      (C := B) le_sup_left)).trans
      facG)
  have kv : (specOverOfSubalgebra R B).left ≫ v = k :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k₀) (tower (B := E)
      (C := B) le_sup_right)).trans
      facK)
  have ua : u ≫ a.1 = (specOver R B).hom := by
    unfold u
    rw [Category.assoc, show g₀ ≫ a.1 = (specOver R D).hom from baseG]
    exact Over.w l
  have vb : v ≫ b.1 = (specOver R B).hom := by
    unfold v
    rw [Category.assoc, show k₀ ≫ b.1 = (specOver R E).hom from baseK]
    exact Over.w r
  obtain ⟨C, hc, h, same⟩ := detect (B := B) inj (hd.sup he)
    (G.overTotal.map u.op a) (G.overTotal.map v.op b) ua vb (by
      erw [← G.overTotal.map_comp_apply, ← G.overTotal.map_comp_apply,
         ← op_comp, ← op_comp, gu, kv]
      exact eq)
  let j := specOverOfLE R B C h
  refine ⟨C, hc, j.left ≫ u, j.left ≫ v, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, show (specOverOfSubalgebra R C).left ≫ j.left = _ from tower h, gu]
  · rw [← Category.assoc, show (specOverOfSubalgebra R C).left ≫ j.left = _ from tower h, kv]
  · rw [Category.assoc, vb]
    exact Over.w j
  · simp only [op_comp, G.overTotal.map_comp] at same ⊢
    exact same

end

private theorem evaluate {X Y : Scheme.{u}} (a : uliftYoneda.{u + 1}.obj X ⟶ G.overTotal)
    (g : Y ⟶ X) : a.app (op Y) ⟨g⟩ = G.overTotal.map g.op (uliftYonedaEquiv a) := by
  rw [uliftYonedaEquiv_naturality, uliftYonedaEquiv_comp, uliftYonedaEquiv_uliftYoneda_map]
  rfl

variable {ι : Type u} {X : ι → Scheme.{u}}
    (f : ∀ i, uliftYoneda.{u + 1}.obj (X i) ⟶ G.overTotal)

private def FiniteAtlas : Prop :=
  ∀ (D : Type u) [CommRing D] [Algebra R D] [Algebra.FiniteType R D]
    (s : G.OverTotal (specOver R D).left), s.1 = (specOver R D).hom →
    ∃ (W : ι → (specOver R D).left.Opens) (m : ∀ i, (W i).toScheme ⟶ X i),
      (⨆ i, W i) = ⊤ ∧
      ∀ i, G.overTotal.map (m i).op (uliftYonedaEquiv (f i)) =
          G.overTotal.map (W i).ι.op s ∧
        ∀ {Y : Scheme.{u}} (u : Y ⟶ X i) (v : Y ⟶ (specOver R D).left),
          LocallyOfFiniteType (v ≫ s.1) →
          G.overTotal.map u.op (uliftYonedaEquiv (f i)) = G.overTotal.map v.op s →
          ∃ l : Y ⟶ (W i).toScheme, l ≫ (W i).ι = v ∧ l ≫ m i = u

private theorem probe (surj : IsLFPSurj G) (inj : IsLFPInj G)
    (lfp : ∀ i, HomIsLFP (uliftYonedaEquiv (f i)).1) (charts : FiniteAtlas f)
    (A : Type u) [CommRing A] (x : G.OverTotal (Spec (.of A))) :
    ∃ U : ι → (Spec (.of A)).Opens, (⨆ i, U i) = ⊤ ∧
      ∀ i (B : Type u) [CommRing B] (e : Spec (.of B) ⟶ Spec (.of A)),
        (G.overTotal.map e.op x ∈ Set.range ((f i).app (op (Spec (.of B)))) ↔
          Set.range e ⊆ U i) ∧
        ∀ a b : (uliftYoneda.{u + 1}.obj (X i)).obj (op (Spec (.of B))),
          (f i).app _ a = G.overTotal.map e.op x →
          (f i).app _ b = G.overTotal.map e.op x → a = b := by
  let α : Algebra R A := (Spec.preimage x.1).hom.toAlgebra
  have hx : x.1 = (specOver R A).hom := (Spec.map_preimage x.1).symm
  obtain ⟨D, hd, y, hy⟩ := surj A (Functor.OverTotal.toFibre (specOver R A) x hx)
  let d := (specOverOfSubalgebra R D).left
  let s := Functor.OverTotal.ofFibre (specOver R D) y
  have pull : G.overTotal.map d.op s = x := by
    exact (Functor.OverTotal.map_ofFibre (G := G) (specOverOfSubalgebra R D) y).trans
      ((congrArg (Functor.OverTotal.ofFibre (specOver R A)) hy).trans
        (Functor.OverTotal.ofFibre_toFibre (G := G) (specOver R A) x hx))
  have finite : Algebra.FiniteType R D := (Subalgebra.fg_iff_finiteType D).mp hd
  obtain ⟨W, m, jointly, lifts⟩ := charts D s rfl
  refine ⟨fun i => d ⁻¹ᵁ W i, ?_, ?_⟩
  · apply top_le_iff.mp
    intro z _
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show d z ∈ ⨆ i, W i from jointly.symm ▸
        (show d z ∈ (⊤ : (specOver R D).left.Opens) from trivial))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  intro i B _ e
  let k := e ≫ d
  let β : Algebra R B := (Spec.preimage (k ≫ s.1)).hom.toAlgebra
  have base : k ≫ s.1 = (specOver R B).hom := (Spec.map_preimage _).symm
  have target : G.overTotal.map e.op x = G.overTotal.map k.op s := by
    unfold k
    rw [op_comp, G.overTotal.map_comp]
    exact congrArg (G.overTotal.map e.op) pull.symm
  have factor (a : (uliftYoneda.{u + 1}.obj (X i)).obj (op (Spec (.of B))))
      (ha : (f i).app _ a = G.overTotal.map e.op x) :
      ∃ l : Spec (.of B) ⟶ (W i).toScheme, l ≫ (W i).ι = k ∧ l ≫ m i = a.down := by
    have eq := (evaluate (f i) a.down).symm.trans (ha.trans target)
    have over : triangle (uliftYonedaEquiv (f i)).1 a.down :=
      (congrArg Sigma.fst eq).trans base
    obtain ⟨C, hc, u, v, gu, kv, vb, same⟩ := pair_stage (A := B) inj (uliftYonedaEquiv (f i)) s
      ((lfp i).1 B a.down over) (finite_source (D := ↥D) (A := B) k base) eq
    obtain ⟨l, left, right⟩ := (lifts i).2 u v (vb.symm ▸ finite_stage hc) same
    exact ⟨(specOverOfSubalgebra R C).left ≫ l, by rw [Category.assoc, left, kv],
      by rw [Category.assoc, right, gu]⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨a, ha⟩ _ ⟨z, rfl⟩
    obtain ⟨l, hl, _⟩ := factor a ha
    change k z ∈ W i
    rw [← hl, Scheme.Hom.comp_apply]
    exact (l z).property
  · intro range
    have inside : Set.range k ⊆ Set.range (W i).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      exact range ⟨z, rfl⟩
    let l := IsOpenImmersion.lift (W i).ι k inside
    have hl : l ≫ (W i).ι = k := IsOpenImmersion.lift_fac _ _ _
    refine ⟨⟨l ≫ m i⟩, ?_⟩
    rw [evaluate, target, op_comp, G.overTotal.map_comp]
    exact (congrArg (G.overTotal.map l.op) (lifts i).1).trans
      (by rw [← hl, op_comp, G.overTotal.map_comp]; rfl)
  · intro a b ha hb
    obtain ⟨l, h, hl⟩ := factor a ha
    obtain ⟨r, h', hr⟩ := factor b hb
    have eq := (cancel_mono (W i).ι).mp (h.trans h'.symm)
    exact ULift.ext (hl.symm.trans ((congrArg (· ≫ m i) eq).trans hr))

private theorem open_of_test (hG : Presieve.IsSheaf Scheme.zariskiTopology G.overTotal)
    (i : ι) [monic : Mono (f i)]
    (test : ∀ T (x : G.OverTotal T), OnAffines ((Subfunctor.range (f i)).sieveOfSection x)) :
    MorphismProperty.presheafULift.{u + 1} @IsOpenImmersion (f i) := by
  apply MorphismProperty.relative.of_exists
  intro T g
  let x := uliftYonedaEquiv g
  let U := Scheme.Atlas.interior ((Subfunctor.range (f i)).sieveOfSection x)
  have repr : Presieve.IsSheaf Scheme.zariskiTopology (uliftYoneda.{u + 1}.obj (X i)) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have criterion := fun {Y : Scheme.{u}} (e : Y ⟶ T) => factor_image hG repr (f i) x (test T x) e
  obtain ⟨b, hb⟩ := (criterion U.ι).mpr ⟨𝟙 _, Category.id_comp _⟩
  have square : uliftYoneda.{u + 1}.map b.down ≫ f i = uliftYoneda.{u + 1}.map U.ι ≫ g := by
    apply uliftYonedaEquiv.injective
    rw [uliftYonedaEquiv_comp, uliftYonedaEquiv_uliftYoneda_map]
    exact hb.trans (uliftYonedaEquiv_naturality (X := op T) g U.ι.op)
  refine ⟨U.toScheme, uliftYoneda.{u + 1}.map b.down, U.ι, ?_, inferInstance⟩
  apply IsPullback.of_forall_isPullback_app
  rintro ⟨Y⟩
  refine (Types.isPullback_iff _ _ _ _).mpr ⟨NatTrans.congr_app square (op Y), ?_, ?_⟩
  · intro d e he
    exact ULift.ext ((cancel_mono U.ι).mp (congrArg ULift.down he.2))
  · intro a e he
    obtain ⟨l, hl⟩ := (criterion e.down).mp ⟨a, he.trans (evaluate g e.down)⟩
    have hit : (uliftYoneda.{u + 1}.map U.ι).app (op Y) ⟨l⟩ = e := ULift.ext hl
    have inj := (CategoryTheory.mono_iff_injective _).mp
      ((NatTrans.mono_iff_mono_app _).mp monic (op Y))
    refine ⟨⟨l⟩, inj ?_, hit⟩
    have app := NatTrans.congr_app square (op Y)
    rw [NatTrans.comp_app, NatTrans.comp_app] at app
    exact (ConcreteCategory.congr_hom app ⟨l⟩).trans
      ((congrArg (g.app (op Y)) hit).trans he.symm)

theorem presheafULift_isOpenImmersion_and_isLocallySurjective_of_locallyOfFiniteType
    (R : Type u) [CommRing R] (G : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type (u + 1))
    (hG : Presieve.IsSheaf Scheme.zariskiTopology G.overTotal)
    (hsurj : IsLFPSurj G) (hinj : IsLFPInj G)
    {ι : Type u} (X : ι → Scheme.{u}) (f : ∀ i, uliftYoneda.{u + 1}.obj (X i) ⟶ G.overTotal)
    (hX : ∀ i, HomIsLFP (uliftYonedaEquiv (f i)).1)
    (H : ∀ ⦃T : Scheme.{u}⦄ (x : uliftYoneda.{u + 1}.obj T ⟶ G.overTotal),
      LocallyOfFiniteType (uliftYonedaEquiv x).1 →
      ∃ (U : ι → T.Opens) (φ : ∀ i, (↑(U i) : Scheme.{u}) ⟶ X i),
        (⨆ i, U i) = ⊤ ∧
        ∀ i, uliftYoneda.{u + 1}.map (φ i) ≫ f i = uliftYoneda.{u + 1}.map (U i).ι ≫ x ∧
          ∀ ⦃T' : Scheme.{u}⦄ (ψ : T' ⟶ T) (φ' : T' ⟶ X i),
            LocallyOfFiniteType (ψ ≫ (uliftYonedaEquiv x).1) →
            uliftYoneda.{u + 1}.map φ' ≫ f i = uliftYoneda.{u + 1}.map ψ ≫ x →
            ∃ χ : T' ⟶ ↑(U i), χ ≫ (U i).ι = ψ ∧ χ ≫ φ i = φ') :
    (∀ i, MorphismProperty.presheafULift.{u + 1} @IsOpenImmersion (f i)) ∧
      Presheaf.IsLocallySurjective Scheme.zariskiTopology (Limits.Sigma.desc f) := by
  have charts : FiniteAtlas f := by
    intro D _ _ _ s hs
    let g : uliftYoneda.{u + 1}.obj (specOver R D).left ⟶ G.overTotal := uliftYonedaEquiv.symm s
    have point : uliftYonedaEquiv g = s := uliftYonedaEquiv.apply_symm_apply _
    have finite : LocallyOfFiniteType (uliftYonedaEquiv g).1 := by
      rw [point, hs]
      change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R D)))
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom]
      exact RingHom.finiteType_algebraMap.mpr ‹_›
    obtain ⟨W, m, jointly, test⟩ := H g finite
    refine ⟨W, m, jointly, fun i => ⟨?_, ?_⟩⟩
    · rw [← point, uliftYonedaEquiv_naturality, uliftYonedaEquiv_naturality]
      exact congrArg uliftYonedaEquiv (test i).1
    · intro Y u v hv eq
      refine (test i).2 v u (by rw [point]; exact hv) ?_
      apply uliftYonedaEquiv.injective
      rw [← point, uliftYonedaEquiv_naturality, uliftYonedaEquiv_naturality] at eq
      exact eq
  have affine := probe f hsurj hinj hX charts
  have test (i : ι) (Y : Scheme.{u}) (s : G.OverTotal Y) :
      OnAffines ((Subfunctor.range (f i)).sieveOfSection s) := by
    intro A _ a
    obtain ⟨W, _, lift⟩ := affine A (G.overTotal.map a.op s)
    refine ⟨W i, fun B _ b => ?_⟩
    change G.overTotal.map (b ≫ a).op s ∈ Set.range ((f i).app _) ↔ _
    erw [op_comp, G.overTotal.map_comp_apply]
    exact (lift i B b).1
  have inj (i : ι) (A : Type u) [CommRing A] :
      Function.Injective ((f i).app (op (Spec (.of A)))) := by
    intro a b eq
    obtain ⟨_, _, lift⟩ := affine A ((f i).app _ b)
    refine (lift i A (𝟙 _)).2 a b ?_ ?_
    · rw [op_id, CategoryTheory.Functor.map_id]
      exact eq
    · rw [op_id, CategoryTheory.Functor.map_id]
      rfl
  constructor
  · intro i
    have mono : Mono (f i) := by
      apply (NatTrans.mono_iff_mono_app _).mpr
      rintro ⟨Y⟩
      apply (CategoryTheory.mono_iff_injective _).mpr
      intro a b eq
      apply ULift.ext
      refine Y.affineOpenCover.openCover.hom_ext _ _ fun j => ?_
      let k := (Y.affineOpenCover.f j).op
      have same := (ConcreteCategory.congr_hom ((f i).naturality k) a).trans
        ((congrArg (G.overTotal.map k) eq).trans
          (ConcreteCategory.congr_hom ((f i).naturality k) b).symm)
      exact congrArg ULift.down (inj i _ same)
    exact open_of_test f hG i (test i)
  · apply Scheme.Atlas.cover.{u, u + 1} (X := fun i => uliftYoneda.{u + 1}.obj (X i)) f test
    intro K _ s
    obtain ⟨W, jointly, lift⟩ := affine K s
    have pt : IsLocalRing.closedPoint K ∈ ⨆ i, W i := by rw [jointly]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp pt
    have hit := (lift i K (𝟙 _)).1.mpr (fun z _ =>
      (Subsingleton.elim (IsLocalRing.closedPoint K) z) ▸ hi)
    rw [op_id, CategoryTheory.Functor.map_id] at hit
    exact ⟨i, hit⟩

end AlgebraicGeometry.AffineLimit
