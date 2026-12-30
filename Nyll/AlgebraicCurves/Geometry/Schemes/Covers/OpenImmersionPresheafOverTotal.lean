/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Tactic.Choose
public import Nyll.SchemeTheory.CategoryTheory.OverTotalPresheaf
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.CategoryTheory.Subfunctor.Image
public import StacksFrontier.AlgebraicGeometry.Sites.OverLocalRepresentability

/-! # Affine criteria for a representable open atlas

The largest open carried by a sieve contains every field-valued point in
that sieve if its inverse images on affine probes are open. For a sheaf
subfunctor, membership descends from that open cover. This reduces the
atlas construction to algebra maps on individual spectra.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry.Scheme

namespace Atlas

variable {T : Scheme.{u}} (D : Sieve T)

/-- The union of all open immersions belonging to the sieve. -/
def interior : T.Opens :=
  ⟨{x | ∃ U : T.Opens, x ∈ U ∧ D U.ι}, isOpen_iff_forall_mem_open.mpr fun _ h => by
    obtain ⟨U, hx, member⟩ := h
    exact ⟨U, fun _ hy => ⟨U, hy, member⟩, U.isOpen, hx⟩⟩

/-- Affine probes suffice to detect openness of the sieve. -/
def OnAffines : Prop :=
  ∀ (A : Type u) [CommRing A] (a : Spec (.of A) ⟶ T),
    ∃ W : (Spec (.of A)).Opens,
      ∀ (B : Type u) [CommRing B] (b : Spec (.of B) ⟶ Spec (.of A)),
        D (b ≫ a) ↔ Set.range b ⊆ W

theorem field_mem (h : OnAffines D) {K : Type u} [Field K] (k : Spec (.of K) ⟶ T)
    (hk : D k) (z : Spec (.of K)) : k z ∈ interior D := by
  obtain ⟨U, aff, mem, _⟩ := exists_isAffineOpen_mem_and_subset (x := k z) (U := ⊤) trivial
  have range : Set.range k ⊆ Set.range aff.fromSpec := by
    rw [aff.range_fromSpec]
    rintro _ ⟨w, rfl⟩
    rwa [Subsingleton.elim w z]
  let l := IsOpenImmersion.lift aff.fromSpec k range
  have eq : l ≫ aff.fromSpec = k := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨W, test⟩ := h Γ(T, U) aff.fromSpec
  have inside : l z ∈ W := (test K l).mp (eq.symm ▸ hk) ⟨z, rfl⟩
  obtain ⟨V, av, hv, le⟩ := exists_isAffineOpen_mem_and_subset inside
  let j := av.fromSpec ≫ aff.fromSpec
  have hj : D j := (test Γ(Spec Γ(T, U), V) av.fromSpec).mpr (by
    exact av.range_fromSpec.le.trans le)
  have member := D.downward_closed hj j.isoOpensRange.inv
  rw [Hom.isoOpensRange_inv_comp] at member
  refine ⟨j.opensRange, Hom.mem_opensRange.mpr ?_, member⟩
  obtain ⟨x, hx⟩ : l z ∈ Set.range av.fromSpec := by
    rw [av.range_fromSpec]
    exact hv
  refine ⟨x, ?_⟩
  change aff.fromSpec (av.fromSpec x) = k z
  rw [hx, ← Hom.comp_apply, eq]

theorem covering (localOpen : ∀ x : T, x ∈ interior D) :
    D ∈ zariskiTopology T := by
  change ∀ x : T, ∃ U : T.Opens, x ∈ U ∧ D U.ι at localOpen
  choose U mem good using localOpen
  let C : T.OpenCover := Cover.mkOfCovers (↥T) (fun x => (U x).toScheme)
    (fun x => (U x).ι) (fun x => ⟨x, ⟨x, mem x⟩, rfl⟩)
  refine GrothendieckTopology.superset_covering _ ?_ C.mem_grothendieckTopology
  intro Y f hf
  obtain ⟨x, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ f).mp hf
  exact D.downward_closed (good x) a

theorem contains_iff (h : OnAffines D)
    (closed : ∀ {Y : Scheme.{u}} (e : Y ⟶ T), D.pullback e ∈ zariskiTopology Y → D e)
    {Y : Scheme.{u}} (e : Y ⟶ T) :
    D e ↔ ∃ l : Y ⟶ (interior D).toScheme, l ≫ (interior D).ι = e := by
  constructor
  · intro he
    have range : Set.range e ⊆ Set.range (interior D).ι := by
      rw [Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      have mem := field_mem D h (Y.fromSpecResidueField y ≫ e)
        (D.downward_closed he (Y.fromSpecResidueField y))
        (IsLocalRing.closedPoint (Y.residueField y))
      exact (congrArg e (Y.fromSpecResidueField_apply y _)) ▸
        (show e (Y.fromSpecResidueField y (IsLocalRing.closedPoint (Y.residueField y))) ∈
          interior D from mem)
    exact ⟨IsOpenImmersion.lift _ e range, IsOpenImmersion.lift_fac _ _ _⟩
  · rintro ⟨l, rfl⟩
    apply closed
    apply covering
    intro y
    obtain ⟨U, mem, good⟩ := (l y).property
    let f := l ≫ (interior D).ι
    refine ⟨f ⁻¹ᵁ U, mem, ?_⟩
    change D ((f ⁻¹ᵁ U).ι ≫ f)
    rw [← morphismRestrict_ι]
    exact D.downward_closed good _

/-- The lift sieve of a monomorphism between sheaves is closed under descent. -/
theorem factor_image {F E : Scheme.{u}ᵒᵖ ⥤ Type v}
    (sh : Presieve.IsSheaf zariskiTopology F) (source : Presieve.IsSheaf zariskiTopology E)
    (a : E ⟶ F) [Mono a] {Y : Scheme.{u}} (s : F.obj (op Y))
    (test : OnAffines ((Subfunctor.range a).sieveOfSection s))
    {Z : Scheme.{u}} (e : Z ⟶ Y) :
    F.map e.op s ∈ Set.range (a.app (op Z)) ↔
      ∃ l : Z ⟶ (interior ((Subfunctor.range a).sieveOfSection s)).toScheme,
        l ≫ (interior ((Subfunctor.range a).sieveOfSection s)).ι = e := by
  let G := Subfunctor.range a
  have sub : Presieve.IsSheaf zariskiTopology G.toFunctor :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((Presheaf.isSheaf_of_iso_iff (asIso (Subfunctor.toRange a))).mp
        ((isSheaf_iff_isSheaf_of_type _ _).mpr source))
  have descend := (Subfunctor.isSheaf_iff G sh).mp sub
  let D := G.sieveOfSection s
  refine contains_iff D test ?_ e
  intro Z' l h
  apply descend (op Z') (F.map l.op s)
  refine GrothendieckTopology.superset_covering _ ?_ h
  intro P m hm
  change F.map m.op (F.map l.op s) ∈ G.obj (op P)
  rw [← Functor.map_comp_apply]
  exact hm

variable {F : Scheme.{u}ᵒᵖ ⥤ Type u} {X : Scheme.{u}}

theorem open_chart (sh : Presheaf.IsSheaf zariskiTopology F)
    (a : yoneda.obj X ⟶ F)
    (inj : ∀ (A : Type u) [CommRing A], Function.Injective (a.app (op (Spec (.of A)))))
    (test : ∀ (T : Scheme.{u}) (s : F.obj (op T)),
      OnAffines ((Subfunctor.range a).sieveOfSection s)) :
    IsOpenImmersion.presheaf a := by
  have mono : Mono a := by
    apply (NatTrans.mono_iff_mono_app _).mpr
    rintro ⟨Y⟩
    apply (CategoryTheory.mono_iff_injective _).mpr
    intro b c eq
    refine Y.affineOpenCover.openCover.hom_ext _ _ fun i => ?_
    change Y.affineOpenCover.f i ≫ b = Y.affineOpenCover.f i ≫ c
    apply inj _
    exact (ConcreteCategory.congr_hom (a.naturality (Y.affineOpenCover.f i).op) b).trans
      ((congrArg (F.map (Y.affineOpenCover.f i).op) eq).trans
        (ConcreteCategory.congr_hom (a.naturality (Y.affineOpenCover.f i).op) c).symm)
  let G := Subfunctor.range a
  have repr : Presieve.IsSheaf zariskiTopology (yoneda.obj X) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  rw [← Subfunctor.toRange_ι a]
  apply MorphismProperty.RespectsIso.precomp IsOpenImmersion.presheaf (Subfunctor.toRange a) G.ι
  apply Stacks.Sites.presheaf_subfunctor_ι_of_factor
  intro Y s
  let D := G.sieveOfSection s
  refine ⟨(interior D).toScheme, (interior D).ι, inferInstance, inferInstance, fun Z e => ?_⟩
  exact factor_image ((isSheaf_iff_isSheaf_of_type _ _).mp sh) repr a s (test Y s) e

theorem cover {ι : Type u} {F : Scheme.{u}ᵒᵖ ⥤ Type (max u v)}
    {X : ι → Scheme.{u}ᵒᵖ ⥤ Type (max u v)} (a : ∀ i, X i ⟶ F)
    (test : ∀ i (T : Scheme.{u}) (s : F.obj (op T)),
      OnAffines ((Subfunctor.range (a i)).sieveOfSection s))
    (fields : ∀ (K : Type u) [Field K] (s : F.obj (op (Spec (.of K)))),
      ∃ i, s ∈ Set.range ((a i).app (op (Spec (.of K))))) :
    Presheaf.IsLocallySurjective zariskiTopology (Sigma.desc a) := by
  constructor
  intro Y s
  apply covering
  intro y
  obtain ⟨i, hi⟩ := fields (Y.residueField y) (F.map (Y.fromSpecResidueField y).op s)
  have mem := field_mem _ (test i Y s) (Y.fromSpecResidueField y) hi
    (IsLocalRing.closedPoint (Y.residueField y))
  erw [Y.fromSpecResidueField_apply y] at mem
  obtain ⟨U, hy, b, hb⟩ := mem
  refine ⟨U, hy, (Sigma.ι X i).app (op U.toScheme) b, ?_⟩
  exact (ConcreteCategory.congr_hom
    (NatTrans.congr_app (Sigma.ι_comp_desc a i) (op U.toScheme)) b).trans hb

end Atlas

theorem exists_isOpenImmersion_presheaf_overTotal_of_isOpen_of_chart
    (R : Type u) [CommRing R]
    (F : ∀ (A : Type u) [CommRing A] [Algebra R A], Type u)
    (Fmap : ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B],
      (A →ₐ[R] B) → F A → F B)
    (Fmap_id : ∀ (A : Type u) [CommRing A] [Algebra R A] (s : F A), Fmap A A (AlgHom.id R A) s = s)
    (_Fmap_comp : ∀ (A B C : Type u) [CommRing A] [CommRing B] [CommRing C] [Algebra R A]
        [Algebra R B]
      [Algebra R C] (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C) (s : F A),
      Fmap A C (ψ.comp φ) s = Fmap B C ψ (Fmap A B φ s))
    (G : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type u)
    (ev : ∀ (A : Type u) [CommRing A] [Algebra R A],
      F A ≃ G.obj (op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))))))
    (hG : Presheaf.IsSheaf Scheme.zariskiTopology G.overTotal)
    (hev : ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (s
      : F A)
      (h : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))
        =
        Spec.map (CommRingCat.ofHom (algebraMap R B))),
      ev B (Fmap A B φ s) =
        G.map (Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) h :
          Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))) ⟶
            Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))).op (ev A s))
    (ι : Type u) (P : ι → ∀ (A : Type u) [CommRing A] [Algebra R A], F A → Prop)
    (isOpen : ∀ (i : ι) (A : Type u) [CommRing A] [Algebra R A] (s : F A),
      ∃ U : Set (PrimeSpectrum A), IsOpen U ∧
        ∀ (B : Type u) [CommRing B] [Algebra R B] (φ : A →ₐ[R] B),
          P i B (Fmap A B φ s) ↔ Set.range (PrimeSpectrum.comap φ.toRingHom) ⊆ U)
    (S : ι → Type u) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    (chart : ∀ (i : ι) (A : Type u) [CommRing A] [Algebra R A], {s : F A // P i A s} ≃ (S i
        →ₐ[R] A))
    (chart_natural : ∀ (i : ι) (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
      (φ : A →ₐ[R] B) (s : {s : F A // P i A s}) (h : P i B (Fmap A B φ s.val)),
      chart i B ⟨Fmap A B φ s.val, h⟩ = φ.comp (chart i A s))
    (cover : ∀ (K : Type u) [Field K] [Algebra R K] (s : F K), ∃ i, P i K s) :
    ∃ f : ∀ i, yoneda.obj (Spec (CommRingCat.of (S i))) ⟶ G.overTotal,
      (∀ i, IsOpenImmersion.presheaf (f i)) ∧
      Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc f) ∧
      ∀ i, (f i).app (op (Spec (CommRingCat.of (S i)))) (𝟙 (Spec (CommRingCat.of (S i)))) =
        ⟨Spec.map (CommRingCat.ofHom (algebraMap R (S i))),
          ev (S i) ((chart i (S i)).symm (AlgHom.id R (S i))).val⟩ := by
  classical
  let base (A : Type u) [CommRing A] [Algebra R A] := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let sec (A : Type u) [CommRing A] [Algebra R A] (s : F A) :
      G.overTotal.obj (op (Spec (.of A))) :=
    Functor.OverTotal.ofFibre (Over.mk (base A)) (ev A s)
  have inject (A : Type u) [CommRing A] [Algebra R A] : Function.Injective (sec A) :=
    (Functor.OverTotal.ofFibre_injective (G := G) (Over.mk (base A))).comp (ev A).injective
  have read (A : Type u) [CommRing A] (b : G.overTotal.obj (op (Spec (.of A)))) :
      ∃ (α : Algebra R A) (s : @F A _ α), @sec A _ α s = b := by
    let α : Algebra R A := (Spec.preimage b.1).hom.toAlgebra
    have hb : b.1 = (Over.mk (base A)).hom := (Spec.map_preimage b.1).symm
    let y := Functor.OverTotal.toFibre (Over.mk (base A)) b hb
    refine ⟨α, (ev A).symm y, ?_⟩
    unfold sec
    rw [Equiv.apply_symm_apply]
    exact Functor.OverTotal.ofFibre_toFibre (Over.mk (base A)) b hb
  have natural (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
      (φ : A →ₐ[R] B) (s : F A) :
      G.overTotal.map (Spec.map (CommRingCat.ofHom φ.toRingHom)).op (sec A s) =
        sec B (Fmap A B φ s) := by
    have over : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ base A = base B := by
      unfold base
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun g => Spec.map (CommRingCat.ofHom g)) φ.comp_algebraMap
    unfold sec
    rw [hev A B φ s over]
    exact Functor.OverTotal.map_ofFibre
      (Over.homMk _ over : Over.mk (base B) ⟶ Over.mk (base A)) _
  let univ (i : ι) := (chart i (S i)).symm (AlgHom.id R (S i))
  let a (i : ι) : yoneda.obj (Spec (.of (S i))) ⟶ G.overTotal :=
    yonedaEquiv.symm (sec (S i) (univ i).val)
  have formula (i : ι) (A : Type u) [CommRing A] [Algebra R A] (φ : S i →ₐ[R] A) :
      (a i).app (op (Spec (.of A))) (Spec.map (CommRingCat.ofHom φ.toRingHom)) =
        sec A ((chart i A).symm φ).val := by
    obtain ⟨U, _, test⟩ := isOpen i (S i) (univ i).val
    have whole := (test (S i) (AlgHom.id R (S i))).mp
      (by rw [Fmap_id]; exact (univ i).property)
    have inside := (test A φ).mpr (fun x _ => whole ⟨x, rfl⟩)
    have eq : (⟨_, inside⟩ : {s : F A // P i A s}) = (chart i A).symm φ := by
      apply (chart i A).injective
      rw [chart_natural i (S i) A φ (univ i) inside, Equiv.apply_symm_apply]
      exact (chart i A).apply_symm_apply φ |>.symm
    exact (natural (S i) A φ (univ i).val).trans (congrArg (sec A) (congrArg Subtype.val eq))
  have recover (i : ι) (A : Type u) [CommRing A] [Algebra R A] (s : F A)
      (g : Spec (.of A) ⟶ Spec (.of (S i)))
      (eq : (a i).app (op (Spec (.of A))) g = sec A s) :
      ∃ h : P i A s, g = Spec.map (CommRingCat.ofHom (chart i A ⟨s, h⟩).toRingHom) := by
    obtain ⟨r, rfl⟩ := Spec.map_surjective g
    have over : Spec.map r ≫ base (S i) = base A := congrArg Sigma.fst eq
    have ring : CommRingCat.ofHom (algebraMap R (S i)) ≫ r =
        CommRingCat.ofHom (algebraMap R A) :=
      Spec.map_injective ((Spec.map_comp _ _).trans over)
    let φ : S i →ₐ[R] A := { r.hom with commutes' := ConcreteCategory.congr_hom ring }
    have hs := inject A ((formula i A φ).symm.trans eq)
    subst s
    refine ⟨((chart i A).symm φ).property, ?_⟩
    change Spec.map r = Spec.map (CommRingCat.ofHom
      (chart i A ((chart i A).symm φ)).toRingHom)
    rw [Equiv.apply_symm_apply]
    rfl
  have detect (i : ι) (A : Type u) [CommRing A] [Algebra R A] (s : F A) :
      sec A s ∈ Set.range ((a i).app (op (Spec (.of A)))) ↔ P i A s := by
    constructor
    · rintro ⟨g, hg⟩
      exact (recover i A s g hg).choose
    · intro h
      let t : {s : F A // P i A s} := ⟨s, h⟩
      refine ⟨_, (formula i A (chart i A t)).trans ?_⟩
      exact congrArg (fun z : {s : F A // P i A s} => sec A z.val) ((chart i A).symm_apply_apply t)
  have mono (i : ι) (A : Type u) [CommRing A] :
      Function.Injective ((a i).app (op (Spec (.of A)))) := by
    intro g g' eq
    obtain ⟨α, s, hs⟩ := read A ((a i).app (op (Spec (.of A))) g')
    obtain ⟨_, left⟩ := recover i A s g (eq.trans hs.symm)
    obtain ⟨_, right⟩ := recover i A s g' hs.symm
    exact left.trans right.symm
  have test (i : ι) (Y : Scheme.{u}) (y : G.overTotal.obj (op Y)) :
      Atlas.OnAffines ((Subfunctor.range (a i)).sieveOfSection y) := by
    intro A _ f
    obtain ⟨α, s, hs⟩ := read A (G.overTotal.map f.op y)
    obtain ⟨W, hW, criterion⟩ := isOpen i A s
    refine ⟨⟨W, hW⟩, ?_⟩
    intro B _ g
    obtain ⟨r, rfl⟩ := Spec.map_surjective g
    let β : Algebra R B := (r.hom.comp (algebraMap R A)).toAlgebra
    let φ : A →ₐ[R] B := { r.hom with commutes' := fun _ => rfl }
    change G.overTotal.map (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ f).op y ∈
      Set.range ((a i).app (op (Spec (.of B)))) ↔ _
    rw [op_comp, Functor.map_comp_apply, ← hs, natural, detect]
    exact criterion B φ
  refine ⟨a, fun i => Atlas.open_chart hG (a i) (mono i) (test i),
    Atlas.cover.{u, u} (X := fun i => yoneda.obj (Spec (.of (S i)))) a test ?_, ?_⟩
  · intro K _ b
    obtain ⟨α, s, hs⟩ := read K b
    obtain ⟨i, hi⟩ := cover K s
    exact ⟨i, hs ▸ (detect i K s).mpr hi⟩
  · intro i
    change G.overTotal.map (𝟙 (Spec (.of (S i)))).op (sec (S i) (univ i).val) = _
    rw [op_id, CategoryTheory.Functor.map_id]
    exact Functor.OverTotal.ofFibre_mk _ _

end AlgebraicGeometry.Scheme
