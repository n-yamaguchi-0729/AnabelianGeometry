/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import Nyll.SchemeTheory.FiniteEtale.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Choose
import StacksFrontier.AlgebraicGeometry.Limits.CoproductUniversal
import StacksFrontier.AlgebraicGeometry.Limits.SeparatedCoproduct

/-!
# Pullback squares for coproducts of schemes

For an arbitrary small family of morphisms, the square formed by a component and
the corresponding coproduct inclusions is cartesian. The proof uses the open
cover of a coproduct and the equality criterion for points in its components.

Consequently, any property Zariski local on the target holds for the coproduct
map exactly when it holds on every component. In particular, a coproduct of
finite étale morphisms is finite étale, with no finiteness assumption on the
index type.
-/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

/-- A pairwise disjoint open cover exhibits the scheme as the coproduct of its opens. -/
theorem Scheme.Opens.nonempty_isColimit_of_disjoint_iSup_eq_top
    {σ : Type v} [Small.{u} σ] {T : Scheme.{u}} (U : σ → T.Opens)
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (hcov : (⨆ i, U i) = ⊤) :
    Nonempty (IsColimit (Cofan.mk T (fun i => (U i).ι))) := by
  refine nonempty_isColimit_cofanMk_of (fun i => (U i).ι) ?_ ?_
  · simpa only [Scheme.Opens.opensRange_ι] using hcov
  · intro i j hij
    change Disjoint (U i).ι.opensRange (U j).ι.opensRange
    simpa only [Scheme.Opens.opensRange_ι] using hdisj i j hij

/-- Morphisms from the opens to corresponding summands give a unique map to the coproduct. -/
theorem Scheme.existsUnique_hom_sigma_of_disjoint_iSup_eq_top
    {σ : Type v} [Small.{u} σ] (H : σ → Scheme.{u}) {T : Scheme.{u}} (U : σ → T.Opens)
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (hcov : (⨆ i, U i) = ⊤)
    (v : ∀ i, ((U i : T.Opens) : Scheme.{u}) ⟶ H i) :
    ∃! u : T ⟶ ∐ H, ∀ i, (U i).ι ≫ u = v i ≫ Sigma.ι H i := by
  obtain ⟨hT⟩ := Scheme.Opens.nonempty_isColimit_of_disjoint_iSup_eq_top U hdisj hcov
  simpa only [Discrete.forall] using! hT.existsUnique (Cofan.mk (∐ H) fun i => v i ≫ Sigma.ι H i)

/-- A morphism to a coproduct determines a locally constant choice of summand.
The fibers of this choice give the clopen decomposition, and restriction
followed by the inverse of the open-range isomorphism gives each lift. -/
theorem Scheme.isClopen_preimage_sigmaInj_and_existsUnique_lift_of_hom_sigma
    {σ : Type v} [Small.{u} σ] (H : σ → Scheme.{u}) {T : Scheme.{u}} (u : T ⟶ ∐ H) :
    (∀ i, IsClosed ((u ⁻¹ᵁ (Sigma.ι H i).opensRange : T.Opens) : Set T)) ∧
    (∀ i j, i ≠ j → Disjoint (u ⁻¹ᵁ (Sigma.ι H i).opensRange) (u ⁻¹ᵁ (Sigma.ι H j).opensRange)) ∧
    (⨆ i, u ⁻¹ᵁ (Sigma.ι H i).opensRange) = ⊤ ∧
    (∀ i, ∃! v : ((u ⁻¹ᵁ (Sigma.ι H i).opensRange : T.Opens) : Scheme.{u}) ⟶ H i,
      v ≫ Sigma.ι H i = (u ⁻¹ᵁ (Sigma.ι H i).opensRange).ι ≫ u) ∧
    (CompactSpace T → {i : σ | ((u ⁻¹ᵁ (Sigma.ι H i).opensRange : T.Opens) : Set
      T).Nonempty}.Finite) := by
  let D := fun i => u ⁻¹ᵁ (Sigma.ι H i).opensRange
  have hit (x : T) : ∃ i, x ∈ D i := by
    obtain ⟨i, y, hy⟩ := (sigmaOpenCover H).exists_eq (u x)
    exact ⟨i, y, hy⟩
  choose label member using hit
  have unique {x : T} {i j : σ} (hi : x ∈ D i) (hj : x ∈ D j) : i = j := by
    obtain ⟨y, hy⟩ := hi
    obtain ⟨z, hz⟩ := hj
    exact congrArg Sigma.fst ((sigmaι_eq_iff H i j y z).mp (hy.trans hz.symm))
  have fiber (i : σ) : (D i : Set T) = {x | label x = i} :=
    Set.ext fun x => ⟨fun h => unique (member x) h, fun h => h ▸ member x⟩
  have lc : IsLocallyConstant label := by
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro i
    change IsOpen {x | label x = i}
    rw [← fiber]
    exact (D i).isOpen
  refine ⟨fun i => ?_, fun i j ne => ?_, ?_, fun i => ?_, fun hT => ?_⟩
  · change IsClosed (D i : Set T)
    rw [fiber]
    exact lc.isClosed_fiber i
  · exact TopologicalSpace.Opens.coe_disjoint.mp
      (Set.disjoint_left.mpr fun _ hi hj => ne (unique hi hj))
  · exact top_le_iff.mp fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨label x, member x⟩
  · let v := (u ∣_ (Sigma.ι H i).opensRange) ≫ (Sigma.ι H i).isoOpensRange.inv
    have eq : v ≫ Sigma.ι H i = (D i).ι ≫ u := by
      unfold v
      rw [Category.assoc, (Sigma.ι H i).isoOpensRange_inv_comp]
      exact morphismRestrict_ι u _
    exact ⟨v, eq, fun w hw => (cancel_mono (Sigma.ι H i)).mp (hw.trans eq.symm)⟩
  · refine lc.range_finite.subset ?_
    rintro i ⟨x, hx⟩
    exact ⟨x, unique (member x) hx⟩

section CoproductMaps

variable {ι : Type v} [Small.{u} ι] {X Y : ι → Scheme.{u}}
  (f : ∀ i, X i ⟶ Y i)

/-- A coproduct map restricts to the given morphism on each target component. -/
lemma Scheme.isPullback_sigmaι_sigmaMap (i : ι) :
    IsPullback (f i) (Sigma.ι X i) (Sigma.ι Y i) (Limits.Sigma.map f) := by
  refine IsOpenImmersion.isPullback _ _ _ _ (Sigma.ι_map f i) ?_
  ext x
  have hmap (j : ι) (z : X j) :
      Limits.Sigma.map f (Sigma.ι X j z) = Sigma.ι Y j (f j z) :=
    congrArg (fun (a : X j ⟶ ∐ Y) ↦ a z) (Sigma.ι_map f j)
  constructor
  · rintro ⟨y, hy⟩
    have hcover : ∃ (j : ι) (z : X j), Sigma.ι X j z = x :=
      (sigmaOpenCover X).exists_eq x
    obtain ⟨j, z, rfl⟩ := hcover
    have hij : i = j :=
      congrArg Sigma.fst ((sigmaι_eq_iff Y i j y (f j z)).mp (hy.trans (hmap j z)))
    subst j
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨f i z, (hmap i z).symm⟩

/-- Properties local on the target can be checked componentwise on a coproduct map. -/
lemma IsZariskiLocalAtTarget.sigmaMap_iff (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P] : P (Limits.Sigma.map f) ↔ ∀ i, P (f i) := by
  constructor
  · intro h i
    exact IsZariskiLocalAtTarget.of_isPullback (Scheme.isPullback_sigmaι_sigmaMap f i).flip h
  · intro h
    apply IsZariskiLocalAtTarget.of_openCover (sigmaOpenCover Y)
    intro i
    change P (pullback.snd (Limits.Sigma.map f) (Sigma.ι Y i))
    rw [← (Scheme.isPullback_sigmaι_sigmaMap f i).flip.isoPullback_inv_snd]
    exact (P.cancel_left_of_respectsIso _ _).mpr (h i)

/-- An arbitrary small coproduct of finite étale morphisms is finite étale. -/
lemma IsFiniteEtale.sigmaMap [∀ i, IsFiniteEtale (f i)] :
    IsFiniteEtale (Limits.Sigma.map f) :=
  (IsZariskiLocalAtTarget.sigmaMap_iff f
    (show MorphismProperty Scheme.{u} from @IsFiniteEtale)).mpr fun _ ↦ inferInstance

end CoproductMaps

/-- The coproduct of copies of a scheme maps separatedly to that scheme by the codiagonal. -/
private theorem isSeparated_sigmaDesc_id {σ : Type v} [Small.{u} σ] (T : Scheme.{u}) :
    IsSeparated (Sigma.desc (fun _ : σ => 𝟙 T)) := by
  let D : σ → Scheme.{u} := fun _ => ⊤_ Scheme.{u}
  let t := terminal.from T
  let s := terminal.from (∐ D)
  let P := pullback t s
  let u (i : σ) : T ⟶ P :=
    pullback.lift (𝟙 T) (t ≫ Sigma.ι D i) (terminal.hom_ext _ _)
  have hu (i : σ) : u i ≫ pullback.fst t s = 𝟙 T := pullback.lift_fst _ _ _
  have hp (i : σ) : IsPullback (u i) t (pullback.snd t s) (Sigma.ι D i) := by
    have hOuter : IsPullback t (u i ≫ pullback.fst t s) (Sigma.ι D i ≫ s) t := by
      rw [hu, terminal.hom_ext (Sigma.ι D i ≫ s) (𝟙 (D i))]
      exact IsPullback.of_id_snd
    exact (hOuter.of_bot (pullback.lift_snd _ _ _).symm
      (IsPullback.of_hasPullback t s).flip).flip
  have hc : Nonempty (IsColimit (Cofan.mk P u)) :=
    isUniversalColimit_sigmaCofan D (Cofan.mk P u) (Discrete.natTrans (fun _ => t))
      (pullback.snd t s) (by
        refine NatTrans.ext ?_
        funext j
        exact (hp j.as).w.symm) (.of_discrete _) fun j => hp j.as
  have he : IsIso (Sigma.desc u) :=
    (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc (Cofan.mk P u)).mp hc
  have hD : (∐ D).IsSeparated := Scheme.isSeparated_sigma D fun i => by
    constructor
    rw [terminal.hom_ext (terminal.from (D i)) (𝟙 (D i))]
    infer_instance
  have hs : IsSeparated s := hD.isSeparated_terminal_from
  have hdesc : Sigma.desc (fun _ : σ => 𝟙 T) = Sigma.desc u ≫ pullback.fst t s := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc, ← Category.assoc, Sigma.ι_comp_desc, hu]
  rw [hdesc]
  infer_instance

/-- A coproduct of separated morphisms with a common target is separated. -/
theorem isSeparated_sigmaDesc_of_forall_isSeparated
    {σ : Type v} [Small.{u} σ] (X : σ → Scheme.{u}) {Y : Scheme.{u}}
    (f : ∀ i, X i ⟶ Y) (hf : ∀ i, IsSeparated (f i)) : IsSeparated (Sigma.desc f) := by
  have hmap : IsSeparated (Limits.Sigma.map f) :=
    (IsZariskiLocalAtTarget.sigmaMap_iff f @IsSeparated).mpr hf
  have hfold := isSeparated_sigmaDesc_id (σ := σ) Y
  have hdesc : Sigma.desc f = Limits.Sigma.map f ≫ Sigma.desc (fun _ : σ => 𝟙 Y) := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc, ← Category.assoc, Sigma.ι_map,
      Category.assoc, Sigma.ι_comp_desc, Category.comp_id]
  rw [hdesc]
  infer_instance

end AlgebraicGeometry
