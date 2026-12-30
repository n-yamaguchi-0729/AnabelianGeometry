/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Lean.Elab.Tactic.Omega
public import Nyll.AbelianVarieties.Geometry.AffineHopfAlgebra
public import Nyll.AbelianVarieties.Geometry.ProperSubgroups
public import Nyll.AbelianVarieties.Geometry.Torsion.Degree
public import Nyll.AbelianVarieties.Reduction.TorsionSpecialization
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.Etale.Neighborhoods
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.GroupLike
public import Nyll.AbelianVarieties.Basic
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.EndDegree
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.GeometricallyConnectedIdentityComponent
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.IrreducibleIdentityComponentIndex

/-! # Counting torsion through characters and fibres -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace AbelianVarieties.NOSProofs.ConnectedTorsionBounds.TorsionProperReduction

/-- The points whose order divides the specified exponent. -/
abbrev Tors (P : Type*) [Group P] (m : ℕ) := {x : P // x ^ m = 1}

theorem isTorsionPoint_iff_pow_eq_one {k : Type u} [CommRing k] {X T : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} (L : RelativeGroupLaw k f) (t : T ⟶ Spec (.of k))
    (n : ℕ) (x : SchemeHomOver t f) :
    L.IsTorsionPoint t n x ↔ (let _ := L.pointGroup t; x ^ n = 1) := Iff.rfl

/-- Record the label and the difference from a chosen point of the same fibre.
No surjectivity or group structure on the labels is required. -/
theorem countFibres {P S I : Type*} [CommGroup P] [Group S] [Finite I]
    (ι : S →* P) (inj : Function.Injective ι) (m : ℕ) [Finite (Tors S m)]
    (label : Tors P m → I)
    (same : ∀ x y, label x = label y → ∃ a, ι a = x.val / y.val) :
    Finite (Tors P m) ∧ Nat.card (Tors P m) ≤ Nat.card I * Nat.card (Tors S m) := by
  have repr (i : Set.range label) : ∃ x, label x = i.val := i.property
  choose base hbase using repr
  let ref (x : Tors P m) := base ⟨label x, x, rfl⟩
  have diff (x : Tors P m) : ∃ z : Tors S m, ι z.val = x.val / (ref x).val := by
    obtain ⟨a, eq⟩ := same x (ref x) (hbase ⟨label x, x, rfl⟩).symm
    refine ⟨⟨a, inj ?_⟩, eq⟩
    rw [map_pow, eq, div_pow, x.property, (ref x).property, div_one, map_one]
  choose delta hdelta using diff
  let code (x : Tors P m) := (label x, delta x)
  have faithful : Function.Injective code := by
    intro x y eq
    have common : ref x = ref y := congrArg base (Subtype.ext (congrArg Prod.fst eq))
    have h := congrArg (fun z : Tors S m => ι z.val)
      (show delta x = delta y from congrArg Prod.snd eq)
    rw [hdelta, hdelta, common] at h
    have eq := congrArg (· * (ref y).val) h
    rw [div_mul_cancel, div_mul_cancel] at eq
    exact Subtype.ext eq
  refine ⟨Finite.of_injective code faithful, ?_⟩
  simpa only [Nat.card_prod] using Nat.card_le_card_of_injective code faithful

end AbelianVarieties.NOSProofs.ConnectedTorsionBounds.TorsionProperReduction

open AbelianVarieties.NOSProofs.ConnectedTorsionBounds.TorsionProperReduction

namespace AbelianVarieties.NOSProofs.TorsionBounds.ComponentCount

theorem finite_tors_and_natCard_tors_le_mul {P S : Type*} [CommGroup P] [Group S]
    (ι : S →* P) (hι : Function.Injective ι)
    (C : Set P) (hC : C.Finite) (hcov : ∀ x : P, ∃ c ∈ C, ∃ a : S, x = c * ι a) (m : ℕ)
    [Finite (Tors S m)] :
    Finite (Tors P m) ∧ Nat.card (Tors P m) ≤ Nat.card C * Nat.card (Tors S m) := by
  have : Finite C := hC.to_subtype
  have decompose (x : Tors P m) : ∃ c : C, ∃ a, x.val = c.val * ι a := by
    obtain ⟨c, mem, rem⟩ := hcov x.val
    exact ⟨⟨c, mem⟩, rem⟩
  choose label a eq using decompose
  refine countFibres ι hι m label ?_
  intro x y same
  refine ⟨a x / a y, ?_⟩
  rw [map_div, eq x, eq y, same, mul_div_mul_left_eq_div]

end AbelianVarieties.NOSProofs.TorsionBounds.ComponentCount

namespace GoodReductionJacobian.RelativeGroupLaw

open AbelianVarieties.NOSProofs.TorsionBounds.ComponentCount

section Characters

open SchemeTheory.HopfGroupLike.CharacterLattice WithConv

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Evaluate a point on the subalgebra generated by group-like elements. -/
private noncomputable def onCharacters :
    WithConv (H →ₐ[k] k) →* WithConv (AddMonoidAlgebra k (CharLat k H) →ₐ[k] k) :=
  MonoidHom.mk' (fun x : WithConv (H →ₐ[k] k) => toConv (x.ofConv.comp (φ k H))) fun x y =>
    WithConv.ofConv_injective (AlgHom.convMul_comp_bialgHom_distrib x y (φBialg k H))

private theorem detect [IsAlgClosed k] [Coalgebra.IsCocomm k H] (m : ℕ) (hm : (m : k) ≠ 0)
    (x : WithConv (H →ₐ[k] k)) (power : x ^ m = 1) (trivial : onCharacters x = 1) :
    x = 1 := by
  apply HopfAlgebra.withConv_algHom_eq_one_of_pow_eq_one_of_forall_isGroupLikeElem k H x m hm power
  intro g hg
  let a := Additive.ofMul (⟨g, hg⟩ : GroupLike k H)
  have evaluate (z : WithConv (H →ₐ[k] k)) :
      onCharacters z (AddMonoidAlgebra.single a 1) = z g := by
    change z.ofConv (φ k H (AddMonoidAlgebra.single a 1)) = _
    rw [φ_single, one_smul]
    rfl
  rw [← evaluate, trivial, ← map_one (onCharacters (k := k) (H := H)), evaluate,
    AlgHom.convOne_apply, hg.counit_eq_one, map_one]

open HopfAlgebra in
private theorem characterBound [IsAlgClosed k] [Coalgebra.IsCocomm k H]
    [ConnectedSpace (PrimeSpectrum H)] (h : ℕ)
    (smooth : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension h) (algebraMap k H))
    (m : ℕ) (hm : (m : k) ≠ 0) :
    Finite (Tors (WithConv (H →ₐ[k] k)) m) ∧
    Nat.card (Tors (WithConv (H →ₐ[k] k)) m) ≤ m ^ h := by
  obtain ⟨free, fg, rank⟩ :=
    free_and_finite_and_finrank_groupLike_le_of_locally_isStandardSmoothOfRelativeDimension
      k H h smooth
  have : NeZero (m : k) := ⟨hm⟩
  have : NeZero m := NeZero.of_neZero_natCast k
  let D := WithConv (AddMonoidAlgebra k (CharLat k H) →ₐ[k] k)
  have size : Nat.card (Tors D m) = m ^ Module.finrank ℤ (CharLat k H) :=
    AddMonoidAlgebra.natCard_withConv_algHom_pow_eq_one k (CharLat k H) k m
  have : Finite (Tors D m) :=
    Nat.finite_of_card_ne_zero (by rw [size]; exact pow_ne_zero _ (NeZero.ne m))
  let restrict (x : Tors (WithConv (H →ₐ[k] k)) m) : Tors D m :=
    ⟨onCharacters x.val, by rw [← map_pow, x.property, map_one]⟩
  have inj : Function.Injective restrict := by
    intro x y eq
    apply Subtype.ext
    apply div_eq_one.mp
    apply detect m hm
    · rw [div_pow, x.property, y.property, div_one]
    · rw [map_div]
      exact div_eq_one.mpr (congrArg Subtype.val eq)
  refine ⟨Finite.of_injective restrict inj, (Nat.card_le_card_of_injective restrict inj).trans ?_⟩
  rw [size]
  exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne m)) rank

end Characters

theorem
    finite_and_natCard_isTorsionPoint_le_pow_of_isAffine
    (k : Type u) [Field k] [IsAlgClosed k] {N : Scheme.{u}} [IsAffine N] [ConnectedSpace N]
    (f : N ⟶ Spec (CommRingCat.of k)) (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    (h : ℕ) [SmoothOfRelativeDimension h f] (m : ℕ) (hm : (m : k) ≠ 0) :
    Finite {x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f //
        L.IsTorsionPoint (𝟙 (Spec (CommRingCat.of k))) m x} ∧
      Nat.card {x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f //
        L.IsTorsionPoint (𝟙 (Spec (CommRingCat.of k))) m x} ≤ m ^ h := by
  have : Smooth f := SmoothOfRelativeDimension.smooth h f
  let _ := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
  obtain ⟨H, ringH, hopf, _, _, comm, iso, points, _, mul, _⟩ :=
    exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom L hc
  let chart := N.isoSpec ≪≫ Scheme.Spec.mapIso iso.toRingEquiv.toCommRingCatIso.op
  have : ConnectedSpace (PrimeSpectrum H) :=
    chart.schemeIsoToHomeo.surjective.connectedSpace chart.schemeIsoToHomeo.continuous
  let p := Spec.map (CommRingCat.ofHom (algebraMap k H))
  have hov : chart.hom ≫ p = f := by
    change (N.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom iso.toRingEquiv.toRingHom)) ≫ p = f
    unfold p
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have eq : iso.toRingEquiv.toRingHom.comp (algebraMap k H) = algebraMap k Γ(N, ⊤) :=
      RingHom.ext (fun x => iso.commutes x)
    rw [eq]
    have : IsAffine (Over.mk f).left := inferInstanceAs (IsAffine N)
    exact AbelianVarieties.NOSProofs.AffineHopf.Coordinates.isoSpec_hom_comp_specMap_algebraMap
      (Over.mk f)
  have smooth : SmoothOfRelativeDimension h p := by
    rw [chart.eq_inv_comp.mpr hov]
    have dim : SmoothOfRelativeDimension (0 + h) (chart.inv ≫ f) := inferInstance
    rwa [Nat.zero_add] at dim
  obtain ⟨finite, bound⟩ := characterBound (k := k) (H := H) h
    ((HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension h)).mp smooth) m hm
  let t := Spec.map (CommRingCat.ofHom (algebraMap k k))
  let _ := L.pointGroup t
  let e : WithConv (H →ₐ[k] k) ≃* SchemeHomOver t f :=
    { toEquiv := points k, map_mul' := mul k }
  have self : t = 𝟙 _ := by
    unfold t
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  let E := (e.toEquiv.subtypeEquiv (p := fun x => x ^ m = 1)
    (q := L.IsTorsionPoint t m) (fun x => by
      change x ^ m = 1 ↔ e x ^ m = 1
      rw [← map_pow, ← map_one e, e.injective.eq_iff])).trans (torsionEquivOfEq L self m)
  exact ⟨Finite.of_equiv _ E, (Nat.card_congr E).symm.le.trans bound⟩

theorem
    isProper_or_natCard_isTorsionPoint_le_pow_sub_one
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    (g : ℕ) [SmoothOfRelativeDimension g f] :
    IsProper f ∨ ∀ m : ℕ, (m : k) ≠ 0 →
      Finite {x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f //
          L.IsTorsionPoint (𝟙 (Spec (CommRingCat.of k))) m x} ∧
        Nat.card {x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f //
          L.IsTorsionPoint (𝟙 (Spec (CommRingCat.of k))) m x} ≤ m ^ (2 * g - 1) := by
  by_cases proper : IsProper f
  · exact Or.inl proper
  obtain ⟨N, i, M, h, A, p, B, a, q, closed, affine, connected, smooth, cm, im,
      bundle, dim, cb, qm, _, kernel, sum, positive⟩ :=
    exists_isAffine_isClosedImmersion_abelianSchemePropertyBundle_of_not_isProper k f L hc g proper
  let t := 𝟙 (Spec (.of k))
  let _ := L.pointCommGroup hc t
  let _ := M.pointGroup t
  let _ := B.pointGroup t
  have incl : M.IsHom L ⟨i, rfl⟩ := im
  have proj : L.IsHom B q := qm
  let j := incl.pointMap t
  let π := proj.pointMap t
  have inj : Function.Injective j := fun x y eq =>
    Subtype.ext ((cancel_mono i).mp (congrArg Subtype.val eq))
  refine Or.inr fun m hm => ?_
  have pos : 0 < m := Nat.pos_of_ne_zero fun e => hm (by rw [e, Nat.cast_zero])
  obtain ⟨finite, bound⟩ :=
    finite_and_natCard_isTorsionPoint_le_pow_of_isAffine k (i ≫ f) M cm h m hm
  have : Finite (Tors (SchemeHomOver t (i ≫ f)) m) := finite
  have size : Nat.card (Tors (SchemeHomOver t p) m) = m ^ (2 * a) :=
    natCard_isTorsionPoint_eq_pow_of_natCast_ne_zero k p B cb bundle a m hm
  have : Finite (Tors (SchemeHomOver t p) m) :=
    Nat.finite_of_card_ne_zero (by rw [size]; exact pow_ne_zero _ pos.ne')
  let label (x : Tors (SchemeHomOver t f) m) : Tors (SchemeHomOver t p) m :=
    ⟨π x.val, by rw [← map_pow, x.property, map_one]⟩
  have same (x y) (eq : label x = label y) : ∃ z, j z = x.val / y.val := by
    apply (kernel t _).mp
    change π (x.val / y.val) = 1
    rw [map_div]
    exact div_eq_one.mpr (congrArg Subtype.val eq)
  obtain ⟨fin, estimate⟩ := countFibres j inj m label same
  refine ⟨fin, estimate.trans ?_⟩
  rw [size]
  refine (Nat.mul_le_mul_left _ bound).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right pos (by omega)

theorem
    forall_isProper_or_exists_natCard_isTorsionPoint_le_mul_pow
    (k : Type u) [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    (d : ℕ) [SmoothOfRelativeDimension d f]
    (k' : Type u) [Field k'] [IsAlgClosed k'] [Algebra k k'] :
    (∀ (G₀ : Scheme.{u}) (i : G₀ ⟶ G) [IsOpenImmersion i],
        Set.range i =
          connectedComponent
            ((L.one (𝟙 (Spec (CommRingCat.of k)))).val (IsLocalRing.closedPoint k)) →
        IsProper (i ≫ f)) ∨
    (0 < d ∧ ∃ c : ℕ, ∀ m : ℕ, (m : k) ≠ 0 →
        Finite {x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap k k'))) f //
            L.IsTorsionPoint (Spec.map (CommRingCat.ofHom (algebraMap k k'))) m x} ∧
        Nat.card {x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap k k'))) f //
            L.IsTorsionPoint (Spec.map (CommRingCat.ofHom (algebraMap k k'))) m x} ≤
          c * m ^ (2 * d - 1)) := by
  let u := Spec.map (CommRingCat.ofHom (algebraMap k k'))
  let p := pullback.snd f u
  let G' := L.baseChange u
  have comm : G'.IsCommutative := IsCommutative.baseChange u hc
  have : SmoothOfRelativeDimension d p :=
    (smoothOfRelativeDimension_isStableUnderBaseChange d).of_isPullback
      (IsPullback.of_hasPullback f u) (inferInstanceAs (SmoothOfRelativeDimension d f))
  have : LocallyOfFiniteType (baseChangeStr u f) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd f u))
  have : QuasiCompact (baseChangeStr u f) :=
    inferInstanceAs (QuasiCompact (pullback.snd f u))
  obtain ⟨H, j, M, opn, cl, irr, _, _, image, _, hom, symm, C, finite, cover⟩ :=
    exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent k' G'
  have : SmoothOfRelativeDimension d (j ≫ p) := by
    have h : SmoothOfRelativeDimension (0 + d) (j ≫ p) := inferInstance
    rwa [Nat.zero_add] at h
  have descend (proper : IsProper (j ≫ p)) (X : Scheme.{u}) (i : X ⟶ G)
      [IsOpenImmersion i] (range : Set.range i =
        connectedComponent ((L.one (𝟙 _)).val (IsLocalRing.closedPoint k))) :
      IsProper (i ≫ f) := by
    obtain ⟨_, _, _, _, _, _, _, _, component, fibres, _⟩ :=
      exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent k L
    let r := pullback.map (i ≫ f) u f u i (𝟙 _) (𝟙 _) (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    have maps : Set.range r = Set.range j := by
      have full : Set.range (𝟙 (Spec (.of k'))) = Set.univ :=
        Set.range_eq_univ.mpr fun x => ⟨x, rfl⟩
      unfold r
      rw [Scheme.Pullback.range_map, full, Set.preimage_univ, Set.inter_univ,
        range, ← component, fibres k' u, image]
    let e := IsOpenImmersion.isoOfRangeEq r j maps
    have triangle : e.hom ≫ (j ≫ p) = pullback.snd (i ≫ f) u := by
      rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac]
      simp only [r, p, pullback.map, pullback.lift_snd, Category.comp_id]
    have : IsProper (pullback.snd (i ≫ f) u) := by rw [← triangle]; infer_instance
    have fpqc : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) u :=
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
    have : UniversallyClosed (i ≫ f) :=
      MorphismProperty.of_isPullback_of_descendsAlong (P := @UniversallyClosed)
        (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
        (IsPullback.of_hasPullback (i ≫ f) u).flip fpqc inferInstance
    exact IsProper.mk
  by_cases proper : IsProper (j ≫ p)
  · exact Or.inl (descend proper)
  have positive : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro zero
    have : SmoothOfRelativeDimension 0 (j ≫ p) := zero ▸
      (inferInstance : SmoothOfRelativeDimension d (j ≫ p))
    have : IsFinite (j ≫ p) := IsFinite.of_smoothOfRelativeDimension_zero_of_field _
    exact proper inferInstance
  have connectedBound :=
    (isProper_or_natCard_isTorsionPoint_le_pow_sub_one k' (j ≫ p) M (symm comm) d).resolve_left
      proper
  let t := 𝟙 (Spec (.of k'))
  let _ := G'.pointCommGroup comm t
  let _ := M.pointGroup t
  have incl : M.IsHom G' ⟨j, rfl⟩ := hom
  have inj : Function.Injective (incl.pointMap t) := fun x y eq =>
    Subtype.ext ((cancel_mono j).mp (congrArg Subtype.val eq))
  refine Or.inr ⟨positive, Nat.card C, fun m hm => ?_⟩
  have survives : (m : k') ≠ 0 := by
    intro zero
    exact hm ((map_eq_zero (algebraMap k k')).mp (by rw [map_natCast, zero]))
  obtain ⟨fin, bound⟩ := connectedBound m survives
  have : Finite (Tors (SchemeHomOver t (j ≫ baseChangeStr u f)) m) := fin
  obtain ⟨all, estimate⟩ :=
    finite_tors_and_natCard_tors_le_mul (incl.pointMap t) inj C finite cover m
  have : Finite {x : SchemeHomOver t (baseChangeStr u f) //
      (L.baseChange u).IsTorsionPoint t m x} := all
  let e := (torsionEquivBaseChange u L t m).trans (torsionEquivOfEq L (Category.id_comp u) m)
  exact ⟨Finite.of_equiv _ e, (Nat.card_congr e).symm.le.trans
    (estimate.trans (Nat.mul_le_mul_left _ bound))⟩

end GoodReductionJacobian.RelativeGroupLaw
