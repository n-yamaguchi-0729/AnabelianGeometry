/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Tactic.Choose
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackIsoUnit
public import Nyll.SchemeTheory.Modules.Frames.FrameLocality

public import Nyll.SchemeTheory.Modules.IsoAppEqISupEqTop
public import Nyll.SchemeTheory.Morphisms.ClosedImmersionLift

/-! # Triviality on a partition by rational points -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
  AlgebraicGeometry.RelPicard
namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_nonempty_iso_unit_of_forall_pullback_rigSection_iso_unit.S1C.NodeTriv

private theorem emptyOverlap {Y : Scheme.{u}} (L : Y.Modules) {U : Y.Opens}
    (e : U = ⊥) (a b : Γ(L, U)) : a = b := by
  let G : TopCat.Sheaf Ab Y.toPresheafedSpace := ⟨L.presheaf, L.isSheaf⟩
  apply G.eq_of_locally_eq' (fun i : PEmpty.{1} => i.elim) U (fun i => i.elim)
  · exact e.le.trans bot_le
  · intro i
    exact i.elim

theorem nonempty_iso_unit_of_iSup_eq_top_of_pairwise_disjoint
    {Y : Scheme.{u}} (N : Y.Modules) {ι' : Type u} (V : ι' → Y.Opens) (hV : ⨆ i, V i = ⊤)
    (hdisj : Pairwise fun i j => Disjoint (V i) (V j))
    (htriv : ∀ i, Nonempty ((Scheme.Modules.pullback (V i).ι).obj N ≅ SheafOfModules.unit (V
      i).toScheme.ringCatSheaf)) :
    Nonempty (N ≅ SheafOfModules.unit Y.ringCatSheaf) := by
  classical
  let L := SheafOfModules.unit Y.ringCatSheaf
  choose a ha using fun i => Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit
    (M := N) (V i) (htriv i).some
  choose b hb using fun i => Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit
    (M := L) (V i) (Scheme.Modules.pullbackUnitIso (V i).ι)
  obtain ⟨e, _⟩ := Scheme.Modules.exists_iso_of_cover_transitions (· ≠ ·)
    (fun i j => (ne_or_eq i j).imp_right Or.inl) V hV a b ha hb (by
      intro i j hij
      have bot := disjoint_iff.mp (hdisj hij)
      exact ⟨0, emptyOverlap N bot _ _, emptyOverlap L bot _ _⟩)
  exact ⟨e⟩

theorem
  _root_.AlgebraicGeometry.Scheme.Modules.nonempty_iso_unit_of_forall_pullback_rigSection_iso_unit
    {k : Type u} [Field k] {Z T : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of k)) [IsSeparated z]
      [IsReduced Z] [Finite Z]
    (t : T ⟶ Spec (CommRingCat.of k)) {ι : Type v} (ζ : ι → SchemeHomOver (𝟙 (Spec (CommRingCat.of
      k))) z)
    (hcov : ∀ w : Z, ∃ j, (ζ j).val.base (IsLocalRing.closedPoint k) = w)
    (F : (Limits.pullback z t).Modules)
    (htriv : ∀ j, Nonempty ((Scheme.Modules.pullback (rigSection z t (ζ j))).obj F ≅
      SheafOfModules.unit T.ringCatSheaf)) :
    Nonempty (F ≅ SheafOfModules.unit (Limits.pullback z t).ringCatSheaf) := by
  classical
  choose idx atPoint using hcov
  let s (w : Z) := ζ (idx w)
  have closed (w : Z) : IsClosedImmersion (s w).val := by
    have : IsClosedImmersion ((s w).val ≫ z) := by rw [(s w).property]; infer_instance
    exact IsClosedImmersion.of_comp _ z
  have image (w : Z) : Set.range (s w).val.base = {w} := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      rw [Subsingleton.elim q (IsLocalRing.closedPoint k)]
      exact atPoint w
    · intro hy
      exact ⟨_, (atPoint w).trans (show y = w from hy).symm⟩
  have : T1Space Z := ⟨fun w => (image w) ▸ (s w).val.isClosedEmbedding.isClosed_range⟩
  have : DiscreteTopology Z := inferInstance
  let U (w : Z) : Z.Opens := ⟨{w}, isOpen_discrete _⟩
  let p := pullback.fst z t
  let q := pullback.snd z t
  let V (w : Z) := p ⁻¹ᵁ U w
  refine nonempty_iso_unit_of_iSup_eq_top_of_pairwise_disjoint F V ?_ ?_ ?_
  · exact top_unique fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨p y, rfl⟩
  · intro i j hij
    exact disjoint_iff.mpr (eq_bot_iff.mpr fun y h =>
      hij ((show p y = i from h.1).symm.trans h.2))
  intro w
  obtain ⟨r, hr⟩ := IsClosedImmersion.exists_lift_of_isReduced_of_range_subset
    (s w).val (U w).ι (by
      rw [Scheme.Opens.range_ι, image]
      exact le_rfl)
  let j := (V w).ι
  let a := p ∣_ U w
  have lift : (a ≫ r) ≫ (s w).val = j ≫ p := by
    rw [Category.assoc, hr]
    exact morphismRestrict_ι _ _
  have base : a ≫ r = j ≫ q ≫ t := by
    change a ≫ r = j ≫ pullback.snd z t ≫ t
    rw [← pullback.condition, ← Category.assoc, ← lift, Category.assoc (a ≫ r), (s w).property,
      Category.comp_id]
  have factor : (j ≫ q) ≫ rigSection z t (s w) = j := by
    apply pullback.hom_ext
    · rw [Category.assoc, rigSection, pullback.lift_fst, ← Category.assoc,
        Category.assoc j q t, ← base, lift]
    · rw [Category.assoc, rigSection, pullback.lift_snd, Category.comp_id]
  obtain ⟨e⟩ := htriv (idx w)
  exact ⟨(Scheme.Modules.pullbackCongr factor.symm).app F ≪≫
    ((Scheme.Modules.pullbackComp (j ≫ q) (rigSection z t (s w))).app F).symm ≪≫
    (Scheme.Modules.pullback (j ≫ q)).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso _⟩

end Scheme_Modules_nonempty_iso_unit_of_forall_pullback_rigSection_iso_unit.S1C.NodeTriv
end AlgebraicCurves.Geometry.Sheaves.Proofs
