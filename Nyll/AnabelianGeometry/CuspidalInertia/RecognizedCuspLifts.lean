/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.CuspRecognitionTransport
public import Nyll.AnabelianGeometry.CuspidalInertia.CyclotomicArithmeticConjugation
public import Nyll.AnabelianGeometry.CuspidalInertia.CuspOrbitNaturality

/-! # Intrinsic arithmetic action on metabelian cusp lifts -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC

namespace AnabelianGeometry.CuspidalInertia

universe u

variable {k κ : Type*} [Field k] [Field κ] [Algebra k κ]
  [TopologicalSpace Gal(κ/k)] [IsTopologicalGroup Gal(κ/k)]
  {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  (p : ℕ) [Fact p.Prime] (q : E →ₜ* Gal(κ/k))
  [CompactSpace q.toMonoidHom.ker] [TotallyDisconnectedSpace q.toMonoidHom.ker]
  (hP : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) q.toMonoidHom.ker)

/-- The intrinsic condition on a subgroup of the arithmetic group.
Its closed subgroup in the geometric kernel has a nontrivial topological
generator and satisfies Definition 5.3 and normal terminality. -/
def IsRecognizedCuspLift (L : Subgroup E) : Prop :=
  ∃ I : ClosedSubgroup q.toMonoidHom.ker,
    L = I.toSubgroup.map q.toMonoidHom.ker.subtype ∧
      (∃ z : q.toMonoidHom.ker, z ≠ 1 ∧
        (Subgroup.zpowers z).topologicalClosure = I.toSubgroup) ∧
      IsCyclotomicType p q hP I ∧ IsNormallyTerminal I.toSubgroup

/-- Conjugating in the arithmetic group preserves the intrinsic condition
on the subgroup of a geometric cusp lift. -/
theorem isRecognizedCuspLift_conj {L : Subgroup E}
    (hL : IsRecognizedCuspLift p q hP L) (a : E) :
    IsRecognizedCuspLift p q hP (L.map (MulAut.conj a).toMonoidHom) := by
  obtain ⟨I, rfl, ⟨z, hz, hgen⟩, hcyc, hterm⟩ := hL
  let d := ProCGroups.Subgroup.conjNormalContinuousMulEquiv q.toMonoidHom.ker a
  let J : ClosedSubgroup q.toMonoidHom.ker :=
    ⟨I.toSubgroup.map d.toMonoidHom, (I.isClosed'.isCompact.image d.continuous).isClosed⟩
  have hJ : (I.toSubgroup.map q.toMonoidHom.ker.subtype).map (MulAut.conj a).toMonoidHom =
      J.toSubgroup.map q.toMonoidHom.ker.subtype := by
    change (I.toSubgroup.map q.toMonoidHom.ker.subtype).map (MulAut.conj a).toMonoidHom =
      (I.toSubgroup.map d.toMonoidHom).map q.toMonoidHom.ker.subtype
    rw [Subgroup.map_map, Subgroup.map_map]
    rfl
  have hgen' : (Subgroup.zpowers (d z)).topologicalClosure = J.toSubgroup :=
    (ContinuousMonoidHom.map_closure_zpowers
      (ContinuousMonoidHom.toContinuousMonoidHom d) z).symm.trans
      (congrArg (fun V => V.map d.toMonoidHom) hgen)
  exact ⟨J, hJ, ⟨d z, fun h => hz (d.injective (h.trans d.map_one.symm)), hgen'⟩,
    isCyclotomicType_arithmetic_conj p q hP I hcyc a,
    (isNormallyTerminal_map_iff d.toMulEquiv I.toSubgroup).mpr hterm⟩

/-- With Proposition 5.4 and the actual cusp generators, the geometric
conjugacy orbits of the marked family are exactly the intrinsically
recognized inertia subgroups in the arithmetic group. -/
theorem mem_arithmeticCuspLifts_iff_isRecognized
    {S : Type*} (C : S → ClosedSubgroup q.toMonoidHom.ker)
    (hC : ∀ s, (∃ z : q.toMonoidHom.ker, z ≠ 1 ∧
        (Subgroup.zpowers z).topologicalClosure = (C s).toSubgroup) ∧
      IsCyclotomicType p q hP (C s) ∧ IsNormallyTerminal (C s).toSubgroup)
    (hrec : ∀ I : ClosedSubgroup q.toMonoidHom.ker,
      (∃ z : q.toMonoidHom.ker, z ≠ 1 ∧
        (Subgroup.zpowers z).topologicalClosure = I.toSubgroup) →
      IsCyclotomicType p q hP I → IsNormallyTerminal I.toSubgroup →
      ∃ (s : S) (g : q.toMonoidHom.ker),
        I.toSubgroup = (C s).toSubgroup.map (MulAut.conj g).toMonoidHom)
    (L : Subgroup E) :
    L ∈ arithmeticCuspLifts q.toMonoidHom.ker
      (fun s => (C s).toSubgroup.map q.toMonoidHom.ker.subtype) ↔
      IsRecognizedCuspLift p q hP L := by
  constructor
  · rintro ⟨s, g, rfl⟩
    exact isRecognizedCuspLift_conj p q hP ⟨C s, rfl, hC s⟩ (g : E)
  · rintro ⟨I, rfl, hgen, hcyc, hterm⟩
    obtain ⟨s, g, hg⟩ := hrec I hgen hcyc hterm
    refine ⟨s, g, ?_⟩
    rw [hg, Subgroup.map_map, Subgroup.map_map]
    rfl

variable {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]
  (r : F →ₜ* Gal(κ/k))
  [CompactSpace r.toMonoidHom.ker] [TotallyDisconnectedSpace r.toMonoidHom.ker]
  (hR : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) r.toMonoidHom.ker)

omit [IsTopologicalGroup Gal(κ/k)] in
/-- An arithmetic isomorphism over the original Galois group preserves
the inertia condition on the subgroup in the arithmetic group itself. -/
theorem IsRecognizedCuspLift.map
    (φ : E ≃ₜ* F) (hφ : ∀ a, r (φ a) = q a) (L : Subgroup E)
    (hL : IsRecognizedCuspLift p q hP L) :
    IsRecognizedCuspLift p r hR (L.map φ.toMonoidHom) := by
  obtain ⟨I, rfl, hgen, hcyc, hterm⟩ := hL
  let ψ := kernelContinuousMulEquiv φ q.toMonoidHom r.toMonoidHom hφ
  let J : ClosedSubgroup r.toMonoidHom.ker :=
    ⟨I.toSubgroup.map ψ.toMonoidHom, (I.isClosed'.isCompact.image ψ.continuous).isClosed⟩
  refine ⟨J, ?_, map_recognizedCusp p q r hP hR φ hφ I hgen hcyc hterm⟩
  change (I.toSubgroup.map q.toMonoidHom.ker.subtype).map φ.toMonoidHom =
    (I.toSubgroup.map ψ.toMonoidHom).map r.toMonoidHom.ker.subtype
  rw [Subgroup.map_map, Subgroup.map_map]
  rfl

omit [IsTopologicalGroup Gal(κ/k)] in
/-- Taking the image of inertia under the arithmetic isomorphism has the
expected inverse and preserves the original cusp lifts in both directions. -/
theorem isRecognizedCuspLift_map_iff
    (φ : E ≃ₜ* F) (hφ : ∀ a, r (φ a) = q a) (L : Subgroup E) :
    IsRecognizedCuspLift p r hR (L.map φ.toMonoidHom) ↔
      IsRecognizedCuspLift p q hP L := by
  constructor
  · intro h
    have hi (a : F) : q (φ.symm a) = r a :=
      (hφ (φ.symm a)).symm.trans (congrArg r (φ.apply_symm_apply a))
    have he : φ.symm.toMonoidHom.comp φ.toMonoidHom = MonoidHom.id E :=
      MonoidHom.ext φ.symm_apply_apply
    have hh := IsRecognizedCuspLift.map p r hR q hP φ.symm hi (L.map φ.toMonoidHom) h
    rw [Subgroup.map_map, he, Subgroup.map_id] at hh
    exact hh
  · exact IsRecognizedCuspLift.map p q hP r hR φ hφ L

omit [IsTopologicalGroup Gal(κ/k)] in
/-- Recognition in both kernels makes the geometric inertia
correspondence of an arithmetic isomorphism a unique bijection. -/
theorem existsUnique_recognized_cuspLabelEquiv
    {S T : Type*}
    (C : S → ClosedSubgroup q.toMonoidHom.ker) (D : T → ClosedSubgroup r.toMonoidHom.ker)
    (hC : ∀ s, (∃ z : q.toMonoidHom.ker, z ≠ 1 ∧
        (Subgroup.zpowers z).topologicalClosure = (C s).toSubgroup) ∧
      IsCyclotomicType p q hP (C s) ∧ IsNormallyTerminal (C s).toSubgroup)
    (hD : ∀ t, (∃ z : r.toMonoidHom.ker, z ≠ 1 ∧
        (Subgroup.zpowers z).topologicalClosure = (D t).toSubgroup) ∧
      IsCyclotomicType p r hR (D t) ∧ IsNormallyTerminal (D t).toSubgroup)
    (hq : ∀ J : ClosedSubgroup q.toMonoidHom.ker,
      (∃ z : q.toMonoidHom.ker, z ≠ 1 ∧
        (Subgroup.zpowers z).topologicalClosure = J.toSubgroup) →
      IsCyclotomicType p q hP J → IsNormallyTerminal J.toSubgroup →
      ∃ (s : S) (g : q.toMonoidHom.ker), J.toSubgroup = (C s).toSubgroup.map
        (MulAut.conj g).toMonoidHom)
    (hr : ∀ J : ClosedSubgroup r.toMonoidHom.ker,
      (∃ z : r.toMonoidHom.ker, z ≠ 1 ∧
        (Subgroup.zpowers z).topologicalClosure = J.toSubgroup) →
      IsCyclotomicType p r hR J → IsNormallyTerminal J.toSubgroup →
      ∃ (s : T) (g : r.toMonoidHom.ker), J.toSubgroup = (D s).toSubgroup.map
        (MulAut.conj g).toMonoidHom)
    (hsep : Function.Injective fun s =>
      (C s).toSubgroup.map (ProCGroups.Abelian.TopologicalAbelianization.mk q.toMonoidHom.ker))
    (hdist : Function.Injective fun t =>
      (D t).toSubgroup.map (ProCGroups.Abelian.TopologicalAbelianization.mk r.toMonoidHom.ker))
    (φ : E ≃ₜ* F) (hφ : ∀ a, r (φ a) = q a) :
    let ψ := kernelContinuousMulEquiv φ q.toMonoidHom r.toMonoidHom hφ
    ∃! τ : S ≃ T, ∀ s, ∃ a : r.toMonoidHom.ker,
      (C s).toSubgroup.map ψ.toMonoidHom =
        (D (τ s)).toSubgroup.map (MulAut.conj a).toMonoidHom := by
  intro ψ
  have hInv (a : F) : q (φ.symm a) = r a :=
    (hφ (φ.symm a)).symm.trans (congrArg r (φ.apply_symm_apply a))
  let ψ' := kernelContinuousMulEquiv φ.symm r.toMonoidHom q.toMonoidHom hInv
  have hψ : ψ'.toMonoidHom = ψ.symm.toMonoidHom := by
    apply MonoidHom.ext
    intro x
    apply ψ.injective
    apply Subtype.ext
    change φ (φ.symm (x : F)) = _
    exact (φ.apply_symm_apply (x : F)).trans (congrArg Subtype.val (ψ.apply_symm_apply x)).symm
  apply existsUnique_cuspLabelEquiv_of_inertia ψ
    (fun s => (C s).toSubgroup) (fun s => (D s).toSubgroup) hsep hdist
  · intro s
    obtain ⟨hg, hc, hn⟩ := hC s
    exact map_recognizedCusp_to_conjugate p q r hP hR φ hφ
      (fun t => (D t).toSubgroup) hr (C s) hg hc hn
  · intro t
    obtain ⟨hg, hc, hn⟩ := hD t
    obtain ⟨s, a, ha⟩ := map_recognizedCusp_to_conjugate p r q hR hP φ.symm hInv
      (fun s => (C s).toSubgroup) hq (D t) hg hc hn
    change (D t).toSubgroup.map ψ'.toMonoidHom =
      (C s).toSubgroup.map (MulAut.conj a).toMonoidHom at ha
    rw [hψ] at ha
    exact ⟨s, (ψ a)⁻¹,
      subgroup_map_eq_conj_of_symm ψ.toMulEquiv (C s).toSubgroup (D t).toSubgroup a ha⟩

end AnabelianGeometry.CuspidalInertia

namespace AnabelianGeometry.CuspidalInertia

open ProCGroups.Abelian

variable {E S : Type*} [Group E] (G : Subgroup E) (I : S → Subgroup G)

local notation "C" => (fun s : S => Subgroup.map (Subgroup.subtype G) (I s))
local notation "T" => arithmeticCuspLifts G C

/-- The chosen lift at one geometric cusp, regarded as an arithmetic
subgroup. -/
def arithmeticCuspMark (s : S) : T := by
  refine ⟨C s, s, 1, ?_⟩
  have h : (MulAut.conj (1 : E)).toMonoidHom = MonoidHom.id E := by
    ext x
    change (1 : E) * x * 1⁻¹ = x
    rw [one_mul, inv_one, mul_one]
  change C s = (C s).map (MulAut.conj (1 : E)).toMonoidHom
  rw [h, Subgroup.map_id]

private theorem arithmeticCuspMark_geo_smul_val
    (hC : ∀ (a : E) (J : Subgroup E), J ∈ T → J.map (MulAut.conj a).toMonoidHom ∈ T)
    (s : S) (g : G) :
    let : MulAction E T := arithmeticCuspLiftAction G C hC
    ((g • arithmeticCuspMark G I s : T)).val =
      ((I s).map (MulAut.conj g).toMonoidHom).map G.subtype := by
  intro action
  change ((I s).map G.subtype).map (MulAut.conj (g : E)).toMonoidHom =
    ((I s).map (MulAut.conj g).toMonoidHom).map G.subtype
  rw [Subgroup.map_map, Subgroup.map_map]
  rfl

variable [TopologicalSpace E] [IsTopologicalGroup E]

private theorem arithmeticCuspMark_geo_smul_eq_iff
    (hC : ∀ (a : E) (J : Subgroup E), J ∈ T → J.map (MulAut.conj a).toMonoidHom ∈ T)
    (hI : Function.Injective fun s => (I s).map (TopologicalAbelianization.mk G))
    (hN : ∀ s, Subgroup.normalizer (I s : Set G) = I s)
    (s t : S) (g h : G) :
    let : MulAction E T := arithmeticCuspLiftAction G C hC
    g • arithmeticCuspMark G I s = h • arithmeticCuspMark G I t ↔
      s = t ∧ h⁻¹ * g ∈ I s := by
  intro action
  rw [Subtype.ext_iff, arithmeticCuspMark_geo_smul_val G I hC,
    arithmeticCuspMark_geo_smul_val G I hC]
  exact (Subgroup.map_injective (f := G.subtype) Subtype.val_injective).eq_iff.trans
    (cuspInertia_conj_eq_iff I hI hN s t g h)

/-- The geometric orbit of a marked lift determines precisely its original
geometric cusp label. -/
theorem arithmeticCuspMark_geometricOrbits_bijective
    (hC : ∀ (a : E) (J : Subgroup E), J ∈ T → J.map (MulAut.conj a).toMonoidHom ∈ T)
    (hI : Function.Injective fun s => (I s).map (TopologicalAbelianization.mk G))
    (hN : ∀ s, Subgroup.normalizer (I s : Set G) = I s) :
    let : MulAction E T := arithmeticCuspLiftAction G C hC
    Function.Bijective fun s =>
      Quotient.mk (MulAction.orbitRel G T) (arithmeticCuspMark G I s) := by
  intro action
  constructor
  · intro s t h
    have he : MulAction.orbitRel G T (arithmeticCuspMark G I s) (arithmeticCuspMark G I t) :=
      Quotient.exact h
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp he
    have hg' : g • arithmeticCuspMark G I t = (1 : G) • arithmeticCuspMark G I s :=
      hg.trans (one_smul G _).symm
    exact ((arithmeticCuspMark_geo_smul_eq_iff G I hC hI hN t s g 1).mp hg').1.symm
  · intro u
    refine Quotient.inductionOn u ?_
    intro x
    obtain ⟨s, g, hg⟩ := x.property
    have hx : g • arithmeticCuspMark G I s = x := Subtype.ext hg.symm
    exact ⟨s, (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, hx⟩)).symm⟩

/-- Inside the geometric group the stabilizer of a lift is the full
original geometric cusp inertia. -/
theorem arithmeticCuspMark_geometric_stabilizer
    (hC : ∀ (a : E) (J : Subgroup E), J ∈ T → J.map (MulAut.conj a).toMonoidHom ∈ T)
    (hI : Function.Injective fun s => (I s).map (TopologicalAbelianization.mk G))
    (hN : ∀ s, Subgroup.normalizer (I s : Set G) = I s) (s : S) :
    let : MulAction E T := arithmeticCuspLiftAction G C hC
    MulAction.stabilizer G (arithmeticCuspMark G I s) = I s := by
  intro action
  ext g
  rw [MulAction.mem_stabilizer_iff]
  have h : g • arithmeticCuspMark G I s = (1 : G) • arithmeticCuspMark G I s ↔
      s = s ∧ (1 : G)⁻¹ * g ∈ I s :=
    arithmeticCuspMark_geo_smul_eq_iff G I hC hI hN s s g 1
  rw [one_smul, inv_one, one_mul] at h
  exact ⟨fun he => (h.mp he).2, fun hg => h.mpr ⟨rfl, hg⟩⟩

end AnabelianGeometry.CuspidalInertia
