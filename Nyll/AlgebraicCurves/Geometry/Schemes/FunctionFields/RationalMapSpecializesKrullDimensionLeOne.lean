/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Nyll.AlgebraicCurves.Geometry.Schemes.Affine.UniqueExtensionToAffine

/-! # The codimension-one boundary of an affine-valued rational map

On a Noetherian open there are only finitely many generic points of the
complement. Discard the closures of those of codimension at most one.
The remaining boundary is removable by Hartogs extension.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Topology

universe u

namespace AlgebraicGeometry.Scheme.RationalMap

variable {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsAffine Y]

private theorem remove_boundary
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (u : X ⤏ Y) (N : X.Opens) (hne : (N : Set X).Nonempty)
    (small : ∀ y ∈ N, ringKrullDim (X.presheaf.stalk y) ≤ 1 → y ∈ u.domain) :
    N ≤ u.domain := by
  let V := N.ι ⁻¹ᵁ u.domain
  let j := N.ι ∣_ u.domain
  have normal (y : N.toScheme) : IsDomain (N.toScheme.presheaf.stalk y) ∧
      IsIntegrallyClosed (N.toScheme.presheaf.stalk y) := by
    have := hX y.val
    let e := (N.stalkIso y).commRingCatIsoToRingEquiv
    exact ⟨e.toMulEquiv.isDomain, IsIntegrallyClosed.of_equiv e.symm⟩
  have covers (y : N.toScheme) (hy : ringKrullDim (N.toScheme.presheaf.stalk y) ≤ 1) : y ∈ V := by
    rw [ringKrullDim_eq_of_ringEquiv (N.stalkIso y).commRingCatIsoToRingEquiv] at hy
    exact small y.val y.property hy
  obtain ⟨g, hg, _⟩ := existsUnique_extension_to_affine_of_isIntegrallyClosed_stalk
    normal V covers (j ≫ u.toPartialMap.hom)
  have dense := N.isOpen.dense hne
  let a : X.PartialMap Y := ⟨N, dense, g⟩
  have agreement : a.equiv u.toPartialMap := by
    refine ⟨N ⊓ u.domain, dense.inter_of_isOpen_left u.dense_domain N.isOpen,
      inf_le_left, inf_le_right, ?_⟩
    let l := X.homOfLE (inf_le_left : N ⊓ u.domain ≤ N)
    let r := X.homOfLE (inf_le_right : N ⊓ u.domain ≤ u.domain)
    have sq := isPullback_morphismRestrict N.ι u.domain
    have comm : r ≫ u.domain.ι = l ≫ N.ι :=
      (X.homOfLE_ι _).trans (X.homOfLE_ι _).symm
    let i := sq.lift r l comm
    have left : i ≫ V.ι = l := sq.lift_snd _ _ _
    have right : i ≫ j = r := sq.lift_fst _ _ _
    change l ≫ g = r ≫ u.toPartialMap.hom
    erw [← left, Category.assoc, hg, ← Category.assoc, right]
  have eq := (PartialMap.toRationalMap_eq_iff.mpr agreement).trans u.toRationalMap_toPartialMap
  rw [← eq]
  exact a.le_domain_toRationalMap

theorem exists_specializes_ringKrullDim_le_one_of_not_mem_domain
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (u : X ⤏ Y) (x : X) (hx : x ∉ u.domain) :
    ∃ z : X, z ∉ u.domain ∧ z ⤳ x ∧ ringKrullDim (X.presheaf.stalk z) ≤ 1 := by
  obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := ⊤) trivial
  have : IsAffine U := hU
  have : IsNoetherian U.toScheme := {}
  let F : Set U.toScheme := (U.ι ⁻¹' (u.domain : Set X))ᶜ
  have closed : IsClosed F := (u.domain.isOpen.preimage U.ι.continuous).isClosed_compl
  have : QuasiSober F := closed.isClosedEmbedding_subtypeVal.quasiSober
  let p : F → X := fun y => U.ι y.val
  have cont : Continuous p := U.ι.continuous.comp continuous_subtypeVal
  let G := {z ∈ genericPoints F | ringKrullDim (X.presheaf.stalk (p z)) ≤ 1}
  have gen : (genericPoints F).Finite :=
    genericPoints.finite NoetherianSpace.finite_irreducibleComponents
  have finite : G.Finite := gen.subset (fun _ h => h.1)
  let B := ⋃ z ∈ G, closure ({p z} : Set X)
  have hc : IsClosed B := finite.isClosed_biUnion (fun _ _ => isClosed_closure)
  let N : X.Opens := U ⊓ ⟨Bᶜ, hc.isOpen_compl⟩
  suffices x ∈ B by
    obtain ⟨z, hz, hzx⟩ := Set.mem_iUnion₂.mp this
    exact ⟨p z, z.property, specializes_iff_mem_closure.mpr hzx, hz.2⟩
  by_contra missed
  have mem : x ∈ N := ⟨hxU, missed⟩
  refine hx (remove_boundary hX u N ⟨x, mem⟩ ?_ mem)
  intro y hy dim
  by_contra outside
  let v : F := ⟨⟨y, hy.1⟩, outside⟩
  let C : irreducibleComponents F :=
    ⟨irreducibleComponent v, irreducibleComponent_mem_irreducibleComponents v⟩
  let η := genericPoints.ofComponent C
  have specF : η.val ⤳ v :=
    (genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent
  have spec : p η.val ⤳ y := specF.map cont
  have low : ringKrullDim (X.presheaf.stalk (p η.val)) ≤ ringKrullDim (X.presheaf.stalk y) := by
    rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight]
    exact WithBot.coe_le_coe.mpr (Order.coheight_anti (show y ≤ p η.val from spec))
  exact hy.2 (Set.mem_iUnion₂.mpr ⟨η.val, ⟨η.property, low.trans dim⟩,
    specializes_iff_mem_closure.mp spec⟩)

end AlgebraicGeometry.Scheme.RationalMap
