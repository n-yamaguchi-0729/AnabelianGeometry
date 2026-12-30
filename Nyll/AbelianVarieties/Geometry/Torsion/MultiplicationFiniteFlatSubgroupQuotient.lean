/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Geometry.Quotients.Descent
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcAffine
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.EndDegree
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.KernelPair
public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import Mathlib.RingTheory.Finiteness.Descent

/-! # Factoring multiplication by a finite flat subgroup of its kernel -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open SchemeTheory.Descent.InvariantAffineDescent.AlgebraicGeometry.Scheme
open SchemeTheory.Descent.QuotientGluing.AlgebraicGeometry.Scheme

universe u

namespace GoodReductionJacobian.RelativeGroupLaw

variable {R : Type u} [CommRing R] {J : Scheme.{u}}
  {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
  (hc : L.IsCommutative) (n : ℕ) {N : Scheme.{u}} (i : N ⟶ J)

include hc in
private theorem schemeNsmul_invariant_on_subgroup
    (hiN : i ≫ L.schemeNsmul n = (i ≫ f) ≫ (L.one (𝟙 _)).val) :
    pullback.snd (i ≫ f) f ≫ L.schemeNsmul n = L.action i ≫ L.schemeNsmul n := by
  let t := RelativeGroupLaw.actionSource f i
  let x := L.actionFstPoint i
  let y := L.actionSndPoint i
  let m := L.nsmul f n RelativeGroupLaw.idPoint
  have hx : NeronModelInfra.schemeHomOverComp x m = L.one t := by
    apply Subtype.ext
    change (pullback.fst (i ≫ f) f ≫ i) ≫ L.schemeNsmul n = (L.one t).val
    rw [Category.assoc, hiN, ← Category.assoc, pullback.condition, L.one_coe_eq t]
  have h := L.pointEval_nsmul_mul hc n t x y
  rw [hx, L.one_mul] at h
  exact (congrArg Subtype.val h).symm

include hc in
/-- The finite multiplication map supplies invariant affine neighborhoods for
the quotient by a finite locally free subgroup of its actual kernel. -/
theorem exists_groupQuotient_factor_schemeNsmul
    [IsFinite (L.schemeNsmul n)] [IsClosedImmersion i]
    [IsFinite (i ≫ f)] [Flat (i ≫ f)] [LocallyOfFinitePresentation (i ≫ f)]
    (LN : RelativeGroupLaw R (i ≫ f))
    (hi : LN.IsHom L (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
    (hiN : i ≫ L.schemeNsmul n = (i ≫ f) ≫ (L.one (𝟙 _)).val) :
    ∃ (Q : Scheme.{u}) (r : Q ⟶ J) (q : SchemeHomOver f (r ≫ f)),
      q.val ≫ r = L.schemeNsmul n ∧
      Flat q.val ∧ LocallyOfFinitePresentation q.val ∧ QuasiCompact q.val ∧ Surjective q.val ∧
      IsPullback (pullback.snd (i ≫ f) f) (L.action i) q.val q.val ∧
      ∃ LQ : RelativeGroupLaw R (r ≫ f), L.IsHom LQ q ∧ LQ.IsCommutative := by
  classical
  let m := L.schemeNsmul n
  let s := pullback.snd (i ≫ f) f
  let t := L.action i
  have hm : s ≫ m = t ≫ m := schemeNsmul_invariant_on_subgroup L hc n i hiN
  obtain ⟨_, ⟨a, ha, _⟩, hmono, hequiv⟩ :=
    L.action_shear_and_equivalence_of_isClosedImmersion i LN hi
  have : IsFinite s := inferInstance
  have : Flat s := inferInstance
  have : LocallyOfFinitePresentation s := inferInstance
  have hat : a.hom ≫ s = t := ha
  have : IsFinite t := by rw [← hat]; infer_instance
  have : Flat t := by rw [← hat]; infer_instance
  have : LocallyOfFinitePresentation t := by rw [← hat]; infer_instance
  have hCover (x : J) : ∃ U : J.Opens, IsAffineOpen U ∧ m x ∈ U := by
    obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
      (U := ⊤) (show m x ∈ (⊤ : J.Opens) from Set.mem_univ _)
    exact ⟨U, hU, hx⟩
  choose U hU hmem using hCover
  let W (x : J) := m ⁻¹ᵁ U x
  have hxW (x : J) : x ∈ W x := hmem x
  have hinv (x : J) : s ⁻¹ᵁ W x = t ⁻¹ᵁ W x := by
    change (s ≫ m) ⁻¹ᵁ U x = (t ≫ m) ⁻¹ᵁ U x
    rw [hm]
  obtain ⟨Q, q, w, hflat, hlfp, hqc, hsurj, hpair, ⟨hcoeq⟩⟩ :=
    Scheme.exists_fppf_quotient_of_forall_exists_quotient_restrict s t W hxW hinv (fun x => by
      have : IsAffine (W x).toScheme := (hU x).preimage m
      let sx := s ∣_ W x
      let tx := (((pullback (i ≫ f) f).isoOfEq (hinv x)).hom ≫ (t ∣_ W x))
      have : IsFinite sx := inferInstance
      have : Flat sx := inferInstance
      have : LocallyOfFinitePresentation sx := inferInstance
      have : IsFinite tx := inferInstance
      have : Flat tx := inferInstance
      have : LocallyOfFinitePresentation tx := inferInstance
      obtain ⟨hmonox, hequivx⟩ := equivalenceRelation_restrict s t (W x) (hinv x) hmono hequiv
      obtain ⟨Z, _, p, wp, hpfin, hpflat, hplfp, hpsurj, hpb, _⟩ :=
        Scheme.exists_affine_quotient_of_finiteLocallyFree_equivalenceRelation sx tx hmonox hequivx
      have : IsFinite p := hpfin
      exact ⟨Z, p, wp, hpflat, hplfp, inferInstance, hpsurj, hpb⟩)
  obtain ⟨r', hr'⟩ := Cofork.IsColimit.desc' hcoeq m hm
  let r : Q ⟶ J := r'
  have hr : q ≫ r = m := hr'
  let qOver : SchemeHomOver f (r ≫ f) := ⟨q, by
    rw [← Category.assoc, hr, L.schemeNsmul_over]⟩
  have hnormal : ∀ {T : Scheme.{u}} (g : T ⟶ Spec (CommRingCat.of R))
      (x : SchemeHomOver g f) (z : SchemeHomOver g (i ≫ f)),
      ∃ z' : SchemeHomOver g (i ≫ f),
        NeronModelInfra.schemeHomOverComp z' (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul g (L.mul g x (NeronModelInfra.schemeHomOverComp z
            (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) (L.inv g x) := by
    intro T g x z
    refine ⟨z, ?_⟩
    rw [hc.mul_comm g x, L.mul_assoc, L.mul_inv_cancel, L.mul_one]
  have : Flat q := hflat
  have : LocallyOfFinitePresentation q := hlfp
  have : QuasiCompact q := hqc
  have : Surjective q := hsurj
  obtain ⟨LQ, hLQ, hcomm, _⟩ :=
    L.exists_relativeGroupLaw_quotient_of_isPullback_action_of_surjective i LN hi hnormal
      qOver w hpair hcoeq
  exact ⟨Q, r, qOver, hr, hflat, hlfp, hqc, hsurj, hpair, LQ, hLQ, hcomm hc⟩

section FactorHom

open AbelianVarieties.NOSProofs.QuotientGroupLaw.Laws

private theorem quotientProduct_mul_of_isHom
    {A B : Scheme.{u}} {g : A ⟶ Spec (CommRingCat.of R)} {h : B ⟶ Spec (CommRingCat.of R)}
    (LA : RelativeGroupLaw R g) (LB : RelativeGroupLaw R h)
    (v : SchemeHomOver g h) (hv : LA.IsHom LB v) :
    pp h v.val v.property ≫ mJ LB = mJ LA ≫ v.val := by
  let u := pullback.fst g g ≫ g
  let x : SchemeHomOver u g := ⟨pullback.fst g g, rfl⟩
  let y : SchemeHomOver u g := ⟨pullback.snd g g, pullback.condition.symm⟩
  have hsrc : pp h v.val v.property ≫ pullback.fst h h ≫ h = u := by
    rw [← Category.assoc, pp_fst, Category.assoc, v.property]
  let a : SchemeHomOver u h := ⟨pp h v.val v.property ≫ pullback.fst h h, by
    rw [Category.assoc]; exact hsrc⟩
  let b : SchemeHomOver u h := ⟨pp h v.val v.property ≫ pullback.snd h h, by
    rw [Category.assoc, ← pullback.condition]; exact hsrc⟩
  have ha : a = NeronModelInfra.schemeHomOverComp x v := Subtype.ext (pp_fst h v.val v.property)
  have hb : b = NeronModelInfra.schemeHomOverComp y v := Subtype.ext (pp_snd h v.val v.property)
  calc
    _ = (LB.mul u a b).val := comp_mJ LB u _ hsrc
    _ = _ := by rw [ha, hb]; exact (congrArg Subtype.val (hv u x y)).symm

private theorem mulMap_lift
    {A T : Scheme.{u}} {g : A ⟶ Spec (CommRingCat.of R)} (LA : RelativeGroupLaw R g)
    (u : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver u g) :
    pullback.lift x.val y.val (x.property.trans y.property.symm) ≫ mJ LA = (LA.mul u x y).val := by
  let w := pullback.lift x.val y.val (x.property.trans y.property.symm)
  have hx : w ≫ pullback.fst g g = x.val := pullback.lift_fst _ _ _
  have hy : w ≫ pullback.snd g g = y.val := pullback.lift_snd _ _ _
  have hsrc : w ≫ pullback.fst g g ≫ g = u := by rw [← Category.assoc, hx, x.property]
  let x' : SchemeHomOver u g := ⟨w ≫ pullback.fst g g, hx.symm ▸ x.property⟩
  let y' : SchemeHomOver u g := ⟨w ≫ pullback.snd g g, hy.symm ▸ y.property⟩
  have hx' : x' = x := Subtype.ext hx
  have hy' : y' = y := Subtype.ext hy
  calc
    _ = (LA.mul u x' y').val := comp_mJ LA u w hsrc
    _ = _ := by rw [hx', hy']

include hc in
/-- Multiplication leaves the quotient as a group homomorphism. The
verification is made on the product of the two actual fppf quotient maps. -/
theorem factor_schemeNsmul_isHom {Q : Scheme.{u}} {r : Q ⟶ J}
    (q : SchemeHomOver f (r ≫ f)) [Flat q.val] [Surjective q.val]
    (hr : q.val ≫ r = L.schemeNsmul n)
    (LQ : RelativeGroupLaw R (r ≫ f)) (hq : L.IsHom LQ q) :
    LQ.IsHom L (⟨r, rfl⟩ : SchemeHomOver (r ≫ f) f) := by
  let g := r ≫ f
  let m := L.nsmul f n RelativeGroupLaw.idPoint
  let rOver : SchemeHomOver g f := ⟨r, rfl⟩
  let p := pp g q.val q.property
  let d := pp f r rOver.property
  let b := pp f m.val m.property
  have : Epi p := epi_pp g q.val q.property
  have hpd : p ≫ d = b := by
    apply pullback.hom_ext
    · change p ≫ d ≫ pullback.fst f f = b ≫ pullback.fst f f
      rw [pp_fst, ← Category.assoc, pp_fst, Category.assoc, hr, pp_fst]
      rfl
    · change p ≫ d ≫ pullback.snd f f = b ≫ pullback.snd f f
      rw [pp_snd, ← Category.assoc, pp_snd, Category.assoc, hr, pp_snd]
      rfl
  have hqMul : p ≫ mJ LQ = mJ L ≫ q.val := quotientProduct_mul_of_isHom L LQ q hq
  have hbMul : b ≫ mJ L = mJ L ≫ m.val :=
    quotientProduct_mul_of_isHom L L m (L.pointEval_nsmul_mul hc n)
  have hdMul : mJ LQ ≫ r = d ≫ mJ L := by
    apply (cancel_epi p).mp
    rw [← Category.assoc, hqMul, Category.assoc, hr, ← Category.assoc, hpd, hbMul]
    rfl
  intro T t x y
  apply Subtype.ext
  let w := pullback.lift x.val y.val (x.property.trans y.property.symm)
  let x' := NeronModelInfra.schemeHomOverComp x rOver
  let y' := NeronModelInfra.schemeHomOverComp y rOver
  have hwd : w ≫ d = pullback.lift x'.val y'.val (x'.property.trans y'.property.symm) :=
    lift_pp f r rOver.property x.val y.val (x.property.trans y.property.symm)
  change (LQ.mul t x y).val ≫ r =
    (L.mul t (NeronModelInfra.schemeHomOverComp x rOver)
      (NeronModelInfra.schemeHomOverComp y rOver)).val
  calc
    (LQ.mul t x y).val ≫ r = (w ≫ mJ LQ) ≫ r :=
      congrArg (· ≫ r) (mulMap_lift LQ t x y).symm
    _ = (w ≫ d) ≫ mJ L := by rw [Category.assoc, hdMul, ← Category.assoc]
    _ = _ := by rw [hwd]; exact mulMap_lift L t x' y'

end FactorHom

section KernelComparison

open AbelianVarieties.NOSProofs.QuotientGroupLaw.Laws

/-- The action relation restricts to a relative subgroup via the actual
pullback, retaining both projection and multiplication maps. -/
theorem exists_subgroupAction_restriction
    {K₀ : Scheme.{u}} {g : K₀ ⟶ Spec (CommRingCat.of R)} (LK : RelativeGroupLaw R g)
    (j₀ : SchemeHomOver g f) (hj₀ : LK.IsHom L j₀) (jN : N ⟶ K₀) :
    let i₀ := jN ≫ j₀.val
    ∃ γ : pullback (jN ≫ g) g ⟶ pullback (i₀ ≫ f) f,
      IsPullback γ (pullback.snd (jN ≫ g) g) (pullback.snd (i₀ ≫ f) f) j₀.val ∧
      γ ≫ L.action i₀ = LK.action jN ≫ j₀.val := by
  intro i₀
  let hS := IsPullback.of_hasPullback (i₀ ≫ f) f
  have hD : IsPullback (pullback.fst (jN ≫ g) g) (pullback.snd (jN ≫ g) g)
      (i₀ ≫ f) (j₀.val ≫ f) := by
    have hi₀ : i₀ ≫ f = jN ≫ g := by change (jN ≫ j₀.val) ≫ f = _; rw [Category.assoc, j₀.property]
    rw [hi₀, j₀.property]
    exact IsPullback.of_hasPullback (jN ≫ g) g
  let γ := hS.lift (pullback.fst (jN ≫ g) g) (pullback.snd (jN ≫ g) g ≫ j₀.val)
    (by rw [hD.w, Category.assoc])
  have hγ : IsPullback γ (pullback.snd (jN ≫ g) g) (pullback.snd (i₀ ≫ f) f) j₀.val :=
    IsPullback.of_right' hD hS
  refine ⟨γ, hγ, ?_⟩
  let u := RelativeGroupLaw.actionSource g jN
  have hu : γ ≫ RelativeGroupLaw.actionSource f i₀ = u := by
    change γ ≫ pullback.snd (i₀ ≫ f) f ≫ f = _
    rw [← Category.assoc, hγ.w, Category.assoc, j₀.property]
  have hγfst : γ ≫ pullback.fst (i₀ ≫ f) f = pullback.fst (jN ≫ g) g := hS.lift_fst _ _ _
  let x := LK.actionFstPoint jN
  let y := LK.actionSndPoint jN
  let a : SchemeHomOver u f := ⟨γ ≫ pullback.fst (i₀ ≫ f) f ≫ i₀, by
    simp only [Category.assoc, pullback.condition]; exact hu⟩
  let b : SchemeHomOver u f := ⟨γ ≫ pullback.snd (i₀ ≫ f) f, by rw [Category.assoc]; exact hu⟩
  have ha : a = NeronModelInfra.schemeHomOverComp x j₀ := by
    apply Subtype.ext
    change γ ≫ pullback.fst (i₀ ≫ f) f ≫ i₀ = (pullback.fst (jN ≫ g) g ≫ jN) ≫ j₀.val
    exact ((reassoc_of% hγfst) i₀).trans (Category.assoc _ _ _).symm
  have hb : b = NeronModelInfra.schemeHomOverComp y j₀ := Subtype.ext hγ.w
  calc
    _ = (L.mul u a b).val := L.action_eval i₀ γ u hu
    _ = _ := by rw [ha, hb]; exact (congrArg Subtype.val (hj₀ u x y)).symm

local notation "m" => L.schemeNsmul n
local notation "e" => Subtype.val (L.one (𝟙 (Spec (CommRingCat.of R))))
local notation "K" => L.schemeKer n
local notation "j" => pullback.fst m e
local notation "s" => pullback.snd (i ≫ f) f
local notation "t" => L.action i

/-- The kernel of the factored multiplication is the quotient of the original
multiplication kernel by the same subgroup relation. -/
theorem kernel_of_factored_schemeNsmul_iso
    {Q T D : Scheme.{u}} (q : J ⟶ Q) (r : Q ⟶ J) (hr : q ≫ r = m)
    [Flat q] [LocallyOfFinitePresentation q] [QuasiCompact q] [Surjective q]
    (hpair : IsPullback s t q q)
    {sK tK : D ⟶ K} (γ : D ⟶ pullback (i ≫ f) f)
    (hrel : IsPullback γ sK s j) (htrel : γ ≫ t = tK ≫ j)
    (a : K ⟶ T) [Flat a] [Surjective a] [QuasiCompact a]
    (ha : IsPullback sK tK a a) :
    ∃ (u : K ⟶ pullback r e) (E : pullback r e ≅ T),
      IsPullback j u q (pullback.fst r e) ∧
      u ≫ pullback.snd r e = L.schemeKerStr n ∧ u ≫ E.hom = a := by
  let b := pullback.fst r e
  let hg := (IsPullback.of_hasPullback r e).flip
  have hK : IsPullback (L.schemeKerStr n) j e (q ≫ r) := by
    rw [hr]
    exact (IsPullback.of_hasPullback m e).flip
  let u := hg.lift (L.schemeKerStr n) (j ≫ q) (hK.w.trans (Category.assoc j q r).symm)
  have hu : IsPullback u j b q := IsPullback.of_right' hK hg
  have : Mono (e ≫ f) := by rw [(L.one (𝟙 _)).property]; infer_instance
  have : Mono e := mono_of_mono e f
  have : Mono b := inferInstance
  have huc : sK ≫ u = tK ≫ u := by
    apply (cancel_mono b).mp
    calc
      (sK ≫ u) ≫ b = (sK ≫ j) ≫ q :=
        ((Category.assoc sK u b).trans (congrArg (sK ≫ ·) hu.w)).trans
          (Category.assoc sK j q).symm
      _ = (γ ≫ s) ≫ q := congrArg (· ≫ q) hrel.w.symm
      _ = (γ ≫ t) ≫ q := by simp only [Category.assoc, hpair.w]
      _ = (tK ≫ j) ≫ q := congrArg (· ≫ q) htrel
      _ = (tK ≫ u) ≫ b :=
        ((Category.assoc tK j q).trans (congrArg (tK ≫ ·) hu.w.symm)).trans
          (Category.assoc tK u b).symm
  obtain ⟨hFlatQc, hFlat, _, hSurj, _, ⟨hcoeq⟩⟩ :=
    quotient_baseChange_of_fppf_of_isPullback
      hpair hu.flip hrel htrel huc
  have : QuasiCompact u := hFlatQc
  have : Flat u := hFlat
  have : Surjective u := hSurj
  let hKPair : IsKernelPair a sK tK := ha
  let hAcoeq := hKPair.toCoequalizer (regularEpiOfEffectiveEpi a)
  obtain ⟨α', hα'⟩ := Cofork.IsColimit.desc' hcoeq a ha.w
  obtain ⟨β', hβ'⟩ := Cofork.IsColimit.desc' hAcoeq u huc
  let α : pullback r e ⟶ T := α'
  let β : T ⟶ pullback r e := β'
  have hα : u ≫ α = a := hα'
  have hβ : a ≫ β = u := hβ'
  have : Epi u := Flat.epi_of_flat_of_surjective u
  have : Epi a := Flat.epi_of_flat_of_surjective a
  refine ⟨u, ⟨α, β, ?_, ?_⟩, hu.flip, hg.lift_fst _ _ _, hα⟩
  · apply (cancel_epi u).mp
    rw [← Category.assoc, hα, hβ, Category.comp_id]
  · apply (cancel_epi a).mp
    rw [← Category.assoc, hβ, hα, Category.comp_id]

end KernelComparison

section EtaleFactor

open CategoryTheory.MorphismProperty

private theorem isFiniteEtale_of_fppf_pullback
    {Z X Y U : Scheme.{u}} {m : X ⟶ Y} {r : Z ⟶ Y} {a : U ⟶ X} {b : U ⟶ Z}
    [Surjective m] [Flat m] [QuasiCompact m] [LocallyOfFinitePresentation m]
    (h : IsPullback a b m r) (ha : IsFiniteEtale a) : IsFiniteEtale r := by
  let Fppf : MorphismProperty Scheme.{u} := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation
  have : IsStableUnderBaseChange (@Flat : MorphismProperty Scheme.{u}) :=
    Flat.isStableUnderBaseChange
  have : IsStableUnderBaseChange (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    AlgebraicGeometry.locallyOfFinitePresentation_isStableUnderBaseChange
  have : IsStableUnderBaseChange Fppf := by
    change IsStableUnderBaseChange
      ((@Surjective : MorphismProperty Scheme.{u}) ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    have : IsStableUnderBaseChange ((@Surjective : MorphismProperty Scheme.{u}) ⊓ @Flat) :=
      IsStableUnderBaseChange.inf (P := @Surjective) (Q := @Flat)
    exact IsStableUnderBaseChange.inf (P := @Surjective ⊓ @Flat) (Q := @LocallyOfFinitePresentation)
  have : DescendsAlong (@IsAffineHom : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
    Stacks.Descent.isAffineHom_descendsAlong_surjective_inf_flat_inf_quasiCompact
  have : IsZariskiLocalAtTarget (@IsAffineHom : MorphismProperty Scheme.{u}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ instHasAffinePropertyIsAffineHomIsAffine
  have : DescendsAlong (@IsAffineHom : MorphismProperty Scheme.{u}) Fppf := by
    apply IsZariskiLocalAtTarget.descendsAlong
    rintro A X Y v g ⟨⟨hv, hvflat⟩, hvfp⟩ H
    have : Surjective v := hv
    have : Flat v := hvflat
    have : LocallyOfFinitePresentation v := hvfp
    obtain ⟨V : X.Opens, hV, himage⟩ := v.isOpenMap.exists_opens_image_eq_of_prespectralSpace
      v.continuous (fun y _ => v.surjective y) isOpen_univ isCompact_univ
    refine MorphismProperty.of_isPullback_of_descendsAlong
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (.paste_vert (.of_hasPullback V.ι _) (.of_hasPullback v g))
      ⟨⟨?_, inferInstance⟩, (quasiCompact_iff_compactSpace _).mpr
        (isCompact_iff_compactSpace.mp hV)⟩ ?_
    · exact ⟨fun y =>
        have ⟨x, hxV, hxy⟩ := himage.ge (Set.mem_univ y)
        ⟨⟨x, hxV⟩, hxy⟩⟩
    · exact IsZariskiLocalAtTarget.of_isPullback (.flip <| .of_hasPullback _ _) H
  have : IsStableUnderComposition Fppf := by
    change IsStableUnderComposition
      ((@Surjective : MorphismProperty Scheme.{u}) ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    have hSurj : IsMultiplicative (@Surjective : MorphismProperty Scheme.{u}) := inferInstance
    have : IsStableUnderComposition (@Surjective : MorphismProperty Scheme.{u}) :=
      hSurj.toIsStableUnderComposition
    have : IsStableUnderComposition ((@Surjective : MorphismProperty Scheme.{u}) ⊓ @Flat) :=
      IsStableUnderComposition.inf (P := @Surjective) (Q := @Flat)
    exact IsStableUnderComposition.inf
      (P := @Surjective ⊓ @Flat) (Q := @LocallyOfFinitePresentation)
  have : ContainsIdentities (@Flat : MorphismProperty Scheme.{u}) :=
    ⟨fun _ => by infer_instance⟩
  have : ContainsIdentities (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    ⟨fun _ => by infer_instance⟩
  have : IsZariskiLocalAtSource (@Flat : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Flat)
  have : IsZariskiLocalAtSource (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FinitePresentation)
  have hlocalFlat : (@IsLocalIso : MorphismProperty Scheme.{u}) ≤ @Flat :=
    IsLocalIso.le_of_isZariskiLocalAtSource @Flat
  have hlocalLfp : (@IsLocalIso : MorphismProperty Scheme.{u}) ≤ @LocallyOfFinitePresentation :=
    IsLocalIso.le_of_isZariskiLocalAtSource @LocallyOfFinitePresentation
  have hlocal : (@IsLocalIso ⊓ @Surjective : MorphismProperty Scheme.{u}) ≤ Fppf := by
    intro X Y v hv
    exact ⟨⟨hv.2, (MorphismProperty.le_def (P := @IsLocalIso) (Q := @Flat)).mp
      hlocalFlat v hv.1⟩,
      (MorphismProperty.le_def (P := @IsLocalIso) (Q := @LocallyOfFinitePresentation)).mp
        hlocalLfp v hv.1⟩
  have hring {A B : CommRingCat.{u}} {v : A ⟶ B} (hv : Fppf (Spec.map v)) :
      v.hom.FaithfullyFlat :=
    (flat_and_surjective_SpecMap_iff v).mp ⟨hv.1.2, hv.1.1⟩
  have hfiniteEtale : RingHom.CodescendsAlong RingHom.FiniteEtale RingHom.FaithfullyFlat := by
    exact RingHom.CodescendsAlong.and RingHom.Finite.codescendsAlong_faithfullyFlat
      RingHom.Etale.codescendsAlong_faithfullyFlat
  have : DescendsAlong (@IsFiniteEtale : MorphismProperty Scheme.{u})
      (Fppf ⊓ @QuasiCompact) :=
    HasAffineProperty.descendsAlong_of_affineAnd @IsFiniteEtale Fppf @RingHom.FiniteEtale
      @RingHom.FaithfullyFlat hlocal hring IsFiniteEtale.instHasAffinePropertyAffineAndFiniteEtale
      RingHom.FiniteEtale.respectsIso hfiniteEtale
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @IsFiniteEtale)
    (Q := Fppf ⊓ @QuasiCompact) h
    ⟨⟨⟨inferInstance, inferInstance⟩, inferInstance⟩, inferInstance⟩ ha

/-- If the kernel left after factoring the actual `[n]` is finite étale, its
translations make the second factor finite étale after pullback by `[n]`. -/
theorem isFiniteEtale_factor_schemeNsmul_of_kernel
    [IsSeparated f] [Surjective (L.schemeNsmul n)] [Flat (L.schemeNsmul n)]
    [QuasiCompact (L.schemeNsmul n)] [LocallyOfFinitePresentation (L.schemeNsmul n)]
    {Q : Scheme.{u}} (q : J ⟶ Q) (r : Q ⟶ J) (hr : q ≫ r = L.schemeNsmul n)
    (LQ : RelativeGroupLaw R (r ≫ f))
    (hrHom : LQ.IsHom L (⟨r, rfl⟩ : SchemeHomOver (r ≫ f) f))
    [IsFiniteEtale (pullback.snd r (L.one (𝟙 _)).val)] : IsFiniteEtale r := by
  let e := (L.one (𝟙 (Spec (CommRingCat.of R)))).val
  let k := pullback.fst r e
  let fQ := r ≫ f
  let rOver : SchemeHomOver fQ f := ⟨r, rfl⟩
  have hk : k ≫ fQ = pullback.snd r e := by
    change pullback.fst r e ≫ r ≫ f = pullback.snd r e
    rw [← Category.assoc, pullback.condition, Category.assoc, (L.one (𝟙 _)).property,
      Category.comp_id]
  have hpair := LQ.isPullback_action_pullback_unit L rOver hrHom
  let S := hpair.isoPullback.symm
  have hS : S.hom ≫ pullback.snd (k ≫ fQ) fQ = pullback.snd r r :=
    hpair.isoPullback_inv_snd
  have : IsFiniteEtale (k ≫ fQ) := by rw [hk]; infer_instance
  have hproj : IsFiniteEtale (pullback.snd (k ≫ fQ) fQ) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := (@IsFiniteEtale : MorphismProperty Scheme.{u}))
      (IsPullback.of_hasPullback (k ≫ fQ) fQ) inferInstance
  have hd : IsFiniteEtale (pullback.snd r r) := by
    rw [← hS]
    exact MorphismProperty.comp_mem (@IsFiniteEtale : MorphismProperty Scheme.{u}) S.hom _
      (IsFiniteEtale.of_stacks (MorphismProperty.of_isIso finiteEtale S.hom)) hproj
  have houter : IsPullback (pullback.fst r (L.schemeNsmul n))
      (pullback.snd r (L.schemeNsmul n)) r (q ≫ r) := by
    rw [hr]
    exact IsPullback.of_hasPullback r (L.schemeNsmul n)
  have hbase : IsFiniteEtale (pullback.snd r (L.schemeNsmul n)) :=
    MorphismProperty.of_isPullback (P := @IsFiniteEtale)
      (IsPullback.of_right' houter (IsPullback.of_hasPullback r r)) hd
  exact isFiniteEtale_of_fppf_pullback (IsPullback.of_hasPullback r (L.schemeNsmul n)).flip hbase

end EtaleFactor

end GoodReductionJacobian.RelativeGroupLaw
