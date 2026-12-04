/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Abelian.ArithmeticFirstAbelianization
public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr
public import Nyll.ProCGroups.Abelian.ArithmeticRestrictionQuotients
public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionRestrictionTransport
public import Nyll.ProCGroups.Abelian.OpenSubgroupTransfer
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Nyll.ProCGroups.Topologies.Conjugation

/-!
# The original full arithmetic abelianization under the marked mixed map

The completed intrinsic-first-quotient construction supplies the first map
from the actual marked mixed isomorphism. Abelianizing this same map and
using the existing first-quotient projection gives a continuous equivalence
of the original full arithmetic abelianizations. Both its representative
formula and its original arithmetic marking are retained.

No point correspondence, H¹ comparison, or separately supplied first map is
an input. The native ray-class comparison can use this map without assuming
an additional arithmetic-abelian equivalence.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u v

variable {P P' : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [T2Space P] [CompactSpace P]
  [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P']
  [T2Space P'] [CompactSpace P']
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (sigma : Set ℕ) (π : P →ₜ* Γ) (π' : P' →ₜ* Γ)
  [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]
  (Φ : ArithmeticQuotient sigma π.toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma π'.toMonoidHom.ker)
  (hΦ : ∀ g, arithmeticProjection sigma π' (Φ g) = arithmeticProjection sigma π g)

/-- The original full arithmetic abelian map is obtained from the SAME
canonical first map induced by the original marked mixed isomorphism. -/
noncomputable def originalAbelianEquivOfMarked :
    TopologicalAbelianization P ≃ₜ* TopologicalAbelianization P' :=
  (arithmeticFirstAbelianizationEquiv π.toMonoidHom.ker).symm.trans
    ((TopologicalAbelianization.congr (firstEquivOfMarked sigma π π' Φ hΦ)).trans
      (arithmeticFirstAbelianizationEquiv π'.toMonoidHom.ker))

/-- The constructed map commutes with the already owned full-abelian
projection of every original first-quotient element. -/
theorem originalAbelianEquivOfMarked_toAbelianization
    (q : ArithmeticFirstQuotient π.toMonoidHom.ker) :
    originalAbelianEquivOfMarked sigma π π' Φ hΦ
        (arithmeticFirstToAbelianization π.toMonoidHom.ker q) =
      arithmeticFirstToAbelianization π'.toMonoidHom.ker
        (firstEquivOfMarked sigma π π' Φ hΦ q) := by
  change arithmeticFirstAbelianizationEquiv π'.toMonoidHom.ker
    (TopologicalAbelianization.congr (firstEquivOfMarked sigma π π' Φ hΦ)
      ((arithmeticFirstAbelianizationEquiv π.toMonoidHom.ker).symm
        (arithmeticFirstToAbelianization π.toMonoidHom.ker q))) = _
  rw [arithmeticFirstAbelianizationEquiv_symm_toAbelianization,
    TopologicalAbelianization.congr_apply_mk,
    arithmeticFirstAbelianizationEquiv_apply_mk]

/-- Original arithmetic representatives are compared using the SAME
canonical first map, without a chosen lift of that map to the original groups. -/
theorem originalAbelianEquivOfMarked_apply_mk (p : P) :
    originalAbelianEquivOfMarked sigma π π' Φ hΦ (TopologicalAbelianization.mk P p) =
      arithmeticFirstToAbelianization π'.toMonoidHom.ker
        (firstEquivOfMarked sigma π π' Φ hΦ (arithmeticFirstMk π.toMonoidHom.ker p)) := by
  exact originalAbelianEquivOfMarked_toAbelianization sigma π π' Φ hΦ
    (arithmeticFirstMk π.toMonoidHom.ker p)

/-- The same original arithmetic marking is retained after full
abelianization. The equality is proved on original arithmetic representatives. -/
theorem originalAbelianEquivOfMarked_over_base [IsTopologicalGroup Γ]
    (a : TopologicalAbelianization P) :
    TopologicalAbelianization.map π' (originalAbelianEquivOfMarked sigma π π' Φ hΦ a) =
      TopologicalAbelianization.map π a := by
  have hprojection (q : ArithmeticFirstQuotient π'.toMonoidHom.ker) :
      TopologicalAbelianization.map π'
          (arithmeticFirstToAbelianization π'.toMonoidHom.ker q) =
        TopologicalAbelianization.mk Γ (arithmeticFirstProjection π' q) := by
    obtain ⟨p, rfl⟩ :=
      QuotientGroup.mk'_surjective (arithmeticFirstKernel π'.toMonoidHom.ker) q
    rfl
  obtain ⟨p, rfl⟩ := TopologicalAbelianization.surjective_mk P a
  rw [originalAbelianEquivOfMarked_apply_mk, hprojection,
    firstEquivOfMarked_over_base, arithmeticFirstProjection_apply_mk,
    TopologicalAbelianization.map_apply_mk]

section OriginalGroupNaturality

variable {Q Q' : Type u}
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] [CompactSpace Q]
  [Group Q'] [TopologicalSpace Q'] [IsTopologicalGroup Q'] [T2Space Q'] [CompactSpace Q']
  (ρ : Q →ₜ* Γ) (ρ' : Q' →ₜ* Γ)
  [CompactSpace ρ.toMonoidHom.ker] [CompactSpace ρ'.toMonoidHom.ker]
  (Ψ : ArithmeticQuotient sigma ρ.toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma ρ'.toMonoidHom.ker)
  (hΨ : ∀ g, arithmeticProjection sigma ρ' (Ψ g) = arithmeticProjection sigma ρ g)
  (T : P ≃ₜ* Q) (T' : P' ≃ₜ* Q')
  (hT : π.toMonoidHom.ker.map T.toMulEquiv.toMonoidHom = ρ.toMonoidHom.ker)
  (hT' : π'.toMonoidHom.ker.map T'.toMulEquiv.toMonoidHom = ρ'.toMonoidHom.ker)

local notation "M" => arithmeticCongr sigma π.toMonoidHom.ker ρ.toMonoidHom.ker T hT
local notation "M'" => arithmeticCongr sigma π'.toMonoidHom.ker ρ'.toMonoidHom.ker T' hT'
local notation "A" => arithmeticFirstCongr π.toMonoidHom.ker ρ.toMonoidHom.ker T hT
local notation "A'" => arithmeticFirstCongr π'.toMonoidHom.ker ρ'.toMonoidHom.ker T' hT'

/-- A commuting square of the actual mixed maps gives the same square on
the original full arithmetic abelianizations. This applies to the actual
closure-fiber comparisons used to repoint native constant covers. -/
theorem originalAbelianEquivOfMarked_naturality
    (h : ∀ g, M' (Φ g) = Ψ (M g)) (z : TopologicalAbelianization P) :
    TopologicalAbelianization.congr T'
        (originalAbelianEquivOfMarked sigma π π' Φ hΦ z) =
      originalAbelianEquivOfMarked sigma ρ ρ' Ψ hΨ
        (TopologicalAbelianization.congr T z) := by
  have hfirst (q : ArithmeticFirstQuotient π.toMonoidHom.ker) :
      A' (firstEquivOfMarked sigma π π' Φ hΦ q) =
        firstEquivOfMarked sigma ρ ρ' Ψ hΨ (A q) := by
    obtain ⟨g, rfl⟩ := firstProjection_surjective π.toMonoidHom.ker sigma q
    rw [firstEquivOfMarked_firstProjection,
      ← arithmeticCongr_firstProjection, h,
      ← firstEquivOfMarked_firstProjection, arithmeticCongr_firstProjection]
  have hab (q : ArithmeticFirstQuotient π'.toMonoidHom.ker) :
      TopologicalAbelianization.congr T'
          (arithmeticFirstToAbelianization π'.toMonoidHom.ker q) =
        arithmeticFirstToAbelianization ρ'.toMonoidHom.ker (A' q) := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective
      (arithmeticFirstKernel π'.toMonoidHom.ker) q
    rfl
  obtain ⟨g, rfl⟩ := TopologicalAbelianization.surjective_mk P z
  rw [originalAbelianEquivOfMarked_apply_mk, hab, hfirst,
    arithmeticFirstCongr_apply_mk, TopologicalAbelianization.congr_apply_mk,
    originalAbelianEquivOfMarked_apply_mk]

end OriginalGroupNaturality

end ProCGroups.Abelian.MixedAbelianProSigma

namespace ProCGroups.Abelian

universe u v

open AnabelianGeometry.FiniteField.ArithmeticSection

attribute [local instance] arithmeticPreimage_compactSpace restrictedGeometric_compactSpace

section ConstantPreimages

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [T2Space P] [CompactSpace P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker] (G : OpenSubgroup Γ)

local notation "H" => arithmeticPreimage π G
local notation "Hq" => arithmeticPreimage (arithmeticFirstProjection π) G
local notation "D" => Subgroup.subgroupOf
  (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π))
  (OpenSubgroup.toSubgroup (arithmeticPreimage π G))

/-- The original first projection restricted to the actual arithmetic preimage. -/
def arithmeticPreimageFirstMap : H →ₜ* Hq :=
  { toFun := fun x => ⟨arithmeticFirstMk π.toMonoidHom.ker x.val, x.property⟩
    map_one' := Subtype.ext (arithmeticFirstMk π.toMonoidHom.ker).map_one
    map_mul' := fun x y => Subtype.ext
      ((arithmeticFirstMk π.toMonoidHom.ker).map_mul x.val y.val)
    continuous_toFun := ((arithmeticFirstMk π.toMonoidHom.ker).continuous.comp
      continuous_subtype_val).subtype_mk _ }

omit [T2Space P] [CompactSpace P] [CompactSpace π.toMonoidHom.ker] in
/-- Every original first-preimage element has an original arithmetic representative. -/
theorem arithmeticPreimageFirstMap_surjective :
    Function.Surjective (arithmeticPreimageFirstMap π G) := by
  rintro ⟨a, ha⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel π.toMonoidHom.ker) a
  exact ⟨⟨x, ha⟩, rfl⟩

/-- Abelianizing the actual constant preimage before or after the original
first quotient gives the same group. No comparison of covers is assumed. -/
noncomputable def arithmeticPreimageFirstAbelianizationEquiv :
    TopologicalAbelianization H ≃ₜ* TopologicalAbelianization Hq :=
  (arithmeticFirstAbelianizationEquiv D).symm.trans
    (TopologicalAbelianization.congr (arithmeticFirstRestrictionEquiv π G))

/-- The comparison retains the actual original arithmetic representative. -/
theorem arithmeticPreimageFirstAbelianizationEquiv_apply_mk (x : H) :
    arithmeticPreimageFirstAbelianizationEquiv π G (TopologicalAbelianization.mk H x) =
      TopologicalAbelianization.mk Hq (arithmeticPreimageFirstMap π G x) := by
  rfl

/-- The isomorphism is the map induced by the original restricted projection. -/
theorem arithmeticPreimageFirstAbelianizationEquiv_eq_map
    (a : TopologicalAbelianization H) :
    arithmeticPreimageFirstAbelianizationEquiv π G a =
      TopologicalAbelianization.map (arithmeticPreimageFirstMap π G) a := by
  obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk H a
  exact arithmeticPreimageFirstAbelianizationEquiv_apply_mk π G x

/-- Native transfer to a constant preimage commutes with its original
first-quotient comparison, using the actual quotient on the original groups. -/
theorem arithmeticPreimageFirstAbelianizationEquiv_transfer
    (z : TopologicalAbelianization P) :
    arithmeticPreimageFirstAbelianizationEquiv π G (openSubgroupTransfer H z) =
      openSubgroupTransfer Hq
        (TopologicalAbelianization.map (arithmeticFirstMk π.toMonoidHom.ker) z) := by
  let q := arithmeticFirstMk π.toMonoidHom.ker
  have hcomap : (Hq).toSubgroup.comap q.toMonoidHom = (H).toSubgroup := by
    apply Subgroup.ext
    intro x
    rfl
  have hquot (a : ArithmeticFirstQuotient π.toMonoidHom.ker) :
      ∃ x : P, (QuotientGroup.mk (q x) :
        ArithmeticFirstQuotient π.toMonoidHom.ker ⧸ (Hq).toSubgroup) = QuotientGroup.mk a := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel π.toMonoidHom.ker) a
    exact ⟨x, rfl⟩
  exact (arithmeticPreimageFirstAbelianizationEquiv_eq_map π G _).trans
    (openSubgroupTransfer_natural_of_coset_surjective H Hq q hcomap hquot
      (arithmeticPreimageFirstMap π G) (fun _ => rfl) z)


/-- The full-abelian first comparison commutes with the actual inclusion
of the original arithmetic preimage into the original ambient group. -/
theorem arithmeticPreimageFirstAbelianizationEquiv_subtype
    (z : TopologicalAbelianization H) :
    (arithmeticFirstAbelianizationEquiv π.toMonoidHom.ker).symm
        (TopologicalAbelianization.map (ContinuousMonoidHom.subtype (H).toSubgroup) z) =
      TopologicalAbelianization.map (ContinuousMonoidHom.subtype (Hq).toSubgroup)
        (arithmeticPreimageFirstAbelianizationEquiv π G z) := by
  obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk H z
  rw [arithmeticPreimageFirstAbelianizationEquiv_apply_mk]
  rfl

variable (J : OpenSubgroup Γ) (hGJ : G ≤ J)

/-- The literal inclusion of nested original arithmetic preimages. -/
def arithmeticPreimageInclusion : H →ₜ* arithmeticPreimage π J :=
  { toFun := fun x => ⟨x.val, hGJ x.property⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    continuous_toFun := continuous_subtype_val.subtype_mk _ }

/-- The original group transfer between two nested arithmetic preimages. -/
noncomputable def arithmeticPreimageTransfer :
    TopologicalAbelianization (arithmeticPreimage π J) →ₜ* TopologicalAbelianization H :=
  let B := (H).comap (arithmeticPreimage π J).toSubgroup.subtype continuous_subtype_val
  let : IsTopologicalGroup B := inferInstanceAs (IsTopologicalGroup B.toSubgroup)
  let : Finite ((arithmeticPreimage π J).toSubgroup ⧸ B.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen' (arithmeticPreimage π J).toSubgroup
      B.toSubgroup (arithmeticPreimage π J).isOpen B.isOpen
  let e : B ≃ₜ* H := Subgroup.subgroupOfContinuousMulEquivOfLe
    (show (H).toSubgroup ≤ (arithmeticPreimage π J).toSubgroup from fun _ hx => hGJ hx)
  (ContinuousMonoidHom.toContinuousMonoidHom (TopologicalAbelianization.congr e)).comp
    (openSubgroupTransfer B)

/-- First quotient comparison commutes with the literal inclusion in a
nested constant tower, on every original abelian class. -/
theorem arithmeticPreimageFirstAbelianizationEquiv_inclusion
    (z : TopologicalAbelianization H) :
    arithmeticPreimageFirstAbelianizationEquiv π J
        (TopologicalAbelianization.map (arithmeticPreimageInclusion π G J hGJ) z) =
      TopologicalAbelianization.map
        (arithmeticPreimageInclusion (arithmeticFirstProjection π) G J hGJ)
        (arithmeticPreimageFirstAbelianizationEquiv π G z) := by
  obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk H z
  rw [TopologicalAbelianization.map_apply_mk,
    arithmeticPreimageFirstAbelianizationEquiv_apply_mk,
    arithmeticPreimageFirstAbelianizationEquiv_apply_mk,
    TopologicalAbelianization.map_apply_mk]
  rfl

/-- The same first quotient comparison commutes with native transfer
between arbitrary nested original constant preimages. -/
theorem arithmeticPreimageFirstAbelianizationEquiv_nestedTransfer
    (z : TopologicalAbelianization (arithmeticPreimage π J)) :
    arithmeticPreimageFirstAbelianizationEquiv π G
        (arithmeticPreimageTransfer π G J hGJ z) =
      arithmeticPreimageTransfer (arithmeticFirstProjection π) G J hGJ
        (arithmeticPreimageFirstAbelianizationEquiv π J z) := by
  let B := (H).comap (arithmeticPreimage π J).toSubgroup.subtype continuous_subtype_val
  let Bq := (Hq).comap (arithmeticPreimage (arithmeticFirstProjection π) J).toSubgroup.subtype
    continuous_subtype_val
  have : IsTopologicalGroup B := inferInstanceAs (IsTopologicalGroup B.toSubgroup)
  have : IsTopologicalGroup Bq := inferInstanceAs (IsTopologicalGroup Bq.toSubgroup)
  have : Finite ((arithmeticPreimage π J).toSubgroup ⧸ B.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen' (arithmeticPreimage π J).toSubgroup
      B.toSubgroup (arithmeticPreimage π J).isOpen B.isOpen
  have : Finite ((arithmeticPreimage (arithmeticFirstProjection π) J).toSubgroup ⧸ Bq.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen'
      (arithmeticPreimage (arithmeticFirstProjection π) J).toSubgroup Bq.toSubgroup
        (arithmeticPreimage (arithmeticFirstProjection π) J).isOpen Bq.isOpen
  let e : B ≃ₜ* H := Subgroup.subgroupOfContinuousMulEquivOfLe
    (show (H).toSubgroup ≤ (arithmeticPreimage π J).toSubgroup from fun _ hx => hGJ hx)
  let eq : Bq ≃ₜ* Hq := Subgroup.subgroupOfContinuousMulEquivOfLe
    (show (Hq).toSubgroup ≤ (arithmeticPreimage (arithmeticFirstProjection π) J).toSubgroup
      from fun _ hx => hGJ hx)
  let qJ := arithmeticPreimageFirstMap π J
  let qB : B →ₜ* Bq :=
    { toFun := fun x => ⟨qJ x.val, x.property⟩
      map_one' := Subtype.ext qJ.map_one
      map_mul' := fun x y => Subtype.ext (qJ.map_mul x.val y.val)
      continuous_toFun := (qJ.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hcomap : Bq.toSubgroup.comap qJ.toMonoidHom = B.toSubgroup := by
    apply Subgroup.ext
    intro x
    rfl
  have hquot (a : arithmeticPreimage (arithmeticFirstProjection π) J) :
      ∃ x : arithmeticPreimage π J,
        (QuotientGroup.mk (qJ x) :
          arithmeticPreimage (arithmeticFirstProjection π) J ⧸ Bq.toSubgroup) =
          QuotientGroup.mk a := by
    obtain ⟨x, rfl⟩ := arithmeticPreimageFirstMap_surjective π J a
    exact ⟨x, rfl⟩
  have hmap (a : TopologicalAbelianization B) :
      arithmeticPreimageFirstAbelianizationEquiv π G (TopologicalAbelianization.congr e a) =
        TopologicalAbelianization.congr eq (TopologicalAbelianization.map qB a) := by
    obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk B a
    rw [TopologicalAbelianization.congr_apply_mk,
      arithmeticPreimageFirstAbelianizationEquiv_apply_mk,
      TopologicalAbelianization.map_apply_mk, TopologicalAbelianization.congr_apply_mk]
    rfl
  change arithmeticPreimageFirstAbelianizationEquiv π G
    (TopologicalAbelianization.congr e (openSubgroupTransfer B z)) =
      TopologicalAbelianization.congr eq
        (openSubgroupTransfer Bq (arithmeticPreimageFirstAbelianizationEquiv π J z))
  rw [hmap, arithmeticPreimageFirstAbelianizationEquiv_eq_map]
  exact congrArg (TopologicalAbelianization.congr eq)
    (openSubgroupTransfer_natural_of_coset_surjective B Bq qJ hcomap hquot qB
      (fun _ => rfl) z)

end ConstantPreimages

namespace MixedAbelianProSigma

open AnabelianGeometry.FiniteField.ArithmeticSection

section MarkedConstantPreimages

variable {P P' : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [T2Space P] [CompactSpace P]
  [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P']
  [T2Space P'] [CompactSpace P']
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (sigma : Set ℕ) (π : P →ₜ* Γ) (π' : P' →ₜ* Γ)
  [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]
  (Φ : ArithmeticQuotient sigma π.toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma π'.toMonoidHom.ker)
  (hΦ : ∀ g, arithmeticProjection sigma π' (Φ g) = arithmeticProjection sigma π g)
  (G : OpenSubgroup Γ)

local notation "H" => arithmeticPreimage π G
local notation "H'" => arithmeticPreimage π' G
local notation "F" => firstEquivOfMarked sigma π π' Φ hΦ
local notation "hF" => firstEquivOfMarked_over_base sigma π π' Φ hΦ
local notation "R" => arithmeticPreimageEquiv F hF G

/-- The same marked mixed map supplies the full abelian map on each actual
constant preimage. Both maps come from its single canonical first map. -/
noncomputable def arithmeticPreimageAbelianEquivOfMarked :
    TopologicalAbelianization H ≃ₜ* TopologicalAbelianization H' :=
  (arithmeticPreimageFirstAbelianizationEquiv π G).trans
    ((TopologicalAbelianization.congr R).trans
      (arithmeticPreimageFirstAbelianizationEquiv π' G).symm)

/-- On the original first preimages, the constructed map is exactly the
restriction of the same canonical first equivalence. -/
theorem arithmeticPreimageAbelianEquivOfMarked_first
    (a : TopologicalAbelianization H) :
    arithmeticPreimageFirstAbelianizationEquiv π' G
        (arithmeticPreimageAbelianEquivOfMarked sigma π π' Φ hΦ G a) =
      TopologicalAbelianization.congr R (arithmeticPreimageFirstAbelianizationEquiv π G a) :=
  (arithmeticPreimageFirstAbelianizationEquiv π' G).apply_symm_apply _

/-- The same marked mixed map commutes with actual transfer to every
constant preimage. No independently supplied transfer square is needed. -/
theorem arithmeticPreimageAbelianEquivOfMarked_transfer
    (z : TopologicalAbelianization P) :
    arithmeticPreimageAbelianEquivOfMarked sigma π π' Φ hΦ G
        (openSubgroupTransfer H z) =
      openSubgroupTransfer H' (originalAbelianEquivOfMarked sigma π π' Φ hΦ z) := by
  let Hq := arithmeticPreimage (arithmeticFirstProjection π) G
  let Hq' := arithmeticPreimage (arithmeticFirstProjection π') G
  let f := ContinuousMonoidHom.toContinuousMonoidHom F
  let r := ContinuousMonoidHom.toContinuousMonoidHom R
  have hcomap : (Hq').toSubgroup.comap f.toMonoidHom = (Hq).toSubgroup := by
    apply Subgroup.ext
    intro x
    change arithmeticFirstProjection π' (F x) ∈ G ↔ arithmeticFirstProjection π x ∈ G
    rw [hF]
  have hquot (a : ArithmeticFirstQuotient π'.toMonoidHom.ker) :
      ∃ x : ArithmeticFirstQuotient π.toMonoidHom.ker,
        (QuotientGroup.mk (f x) : ArithmeticFirstQuotient π'.toMonoidHom.ker ⧸
          (Hq').toSubgroup) = QuotientGroup.mk a := by
    obtain ⟨x, rfl⟩ := (F).surjective a
    exact ⟨x, rfl⟩
  have hbase : TopologicalAbelianization.map (arithmeticFirstMk π'.toMonoidHom.ker)
      (originalAbelianEquivOfMarked sigma π π' Φ hΦ z) =
        TopologicalAbelianization.congr F
          (TopologicalAbelianization.map (arithmeticFirstMk π.toMonoidHom.ker) z) :=
    (arithmeticFirstAbelianizationEquiv π'.toMonoidHom.ker).symm_apply_apply _
  apply (arithmeticPreimageFirstAbelianizationEquiv π' G).injective
  rw [arithmeticPreimageAbelianEquivOfMarked_first,
    arithmeticPreimageFirstAbelianizationEquiv_transfer,
    arithmeticPreimageFirstAbelianizationEquiv_transfer, hbase]
  exact openSubgroupTransfer_natural_of_coset_surjective Hq Hq' f hcomap hquot r
    (fun _ => rfl) (TopologicalAbelianization.map (arithmeticFirstMk π.toMonoidHom.ker) z)


/-- The same original marked mixed map commutes with inclusion of every
constant preimage into the full original arithmetic abelianization. -/
theorem arithmeticPreimageAbelianEquivOfMarked_subtype
    (z : TopologicalAbelianization H) :
    originalAbelianEquivOfMarked sigma π π' Φ hΦ
        (TopologicalAbelianization.map (ContinuousMonoidHom.subtype (H).toSubgroup) z) =
      TopologicalAbelianization.map (ContinuousMonoidHom.subtype (H').toSubgroup)
        (arithmeticPreimageAbelianEquivOfMarked sigma π π' Φ hΦ G z) := by
  have hbase (a : TopologicalAbelianization P) :
      (arithmeticFirstAbelianizationEquiv π'.toMonoidHom.ker).symm
          (originalAbelianEquivOfMarked sigma π π' Φ hΦ a) =
        TopologicalAbelianization.congr F
          ((arithmeticFirstAbelianizationEquiv π.toMonoidHom.ker).symm a) :=
    (arithmeticFirstAbelianizationEquiv π'.toMonoidHom.ker).symm_apply_apply _
  apply (arithmeticFirstAbelianizationEquiv π'.toMonoidHom.ker).symm.injective
  rw [hbase, arithmeticPreimageFirstAbelianizationEquiv_subtype,
    arithmeticPreimageFirstAbelianizationEquiv_subtype,
    arithmeticPreimageAbelianEquivOfMarked_first]
  obtain ⟨x, hx⟩ := TopologicalAbelianization.surjective_mk
    (arithmeticPreimage (arithmeticFirstProjection π) G)
    (arithmeticPreimageFirstAbelianizationEquiv π G z)
  rw [← hx]
  rfl

variable (J : OpenSubgroup Γ) (hGJ : G ≤ J)

/-- Every constant stage is the restriction of the same marked map, so the
original abelian inclusions commute without a separate coherence assumption. -/
theorem arithmeticPreimageAbelianEquivOfMarked_inclusion
    (z : TopologicalAbelianization H) :
    arithmeticPreimageAbelianEquivOfMarked sigma π π' Φ hΦ J
        (TopologicalAbelianization.map (arithmeticPreimageInclusion π G J hGJ) z) =
      TopologicalAbelianization.map (arithmeticPreimageInclusion π' G J hGJ)
        (arithmeticPreimageAbelianEquivOfMarked sigma π π' Φ hΦ G z) := by
  apply (arithmeticPreimageFirstAbelianizationEquiv π' J).injective
  rw [arithmeticPreimageAbelianEquivOfMarked_first,
    arithmeticPreimageFirstAbelianizationEquiv_inclusion,
    arithmeticPreimageFirstAbelianizationEquiv_inclusion,
    arithmeticPreimageAbelianEquivOfMarked_first]
  obtain ⟨x, hx⟩ := TopologicalAbelianization.surjective_mk
    (arithmeticPreimage (arithmeticFirstProjection π) G)
    (arithmeticPreimageFirstAbelianizationEquiv π G z)
  rw [← hx, TopologicalAbelianization.map_apply_mk, TopologicalAbelianization.congr_apply_mk,
    TopologicalAbelianization.congr_apply_mk, TopologicalAbelianization.map_apply_mk]
  rfl

/-- The actual transfer between any two original constant preimages commutes
with the same marked mixed map, on every original abelian class. -/
theorem arithmeticPreimageAbelianEquivOfMarked_nestedTransfer
    (z : TopologicalAbelianization (arithmeticPreimage π J)) :
    arithmeticPreimageAbelianEquivOfMarked sigma π π' Φ hΦ G
        (arithmeticPreimageTransfer π G J hGJ z) =
      arithmeticPreimageTransfer π' G J hGJ
        (arithmeticPreimageAbelianEquivOfMarked sigma π π' Φ hΦ J z) := by
  apply (arithmeticPreimageFirstAbelianizationEquiv π' G).injective
  rw [arithmeticPreimageAbelianEquivOfMarked_first,
    arithmeticPreimageFirstAbelianizationEquiv_nestedTransfer,
    arithmeticPreimageFirstAbelianizationEquiv_nestedTransfer,
    arithmeticPreimageAbelianEquivOfMarked_first]
  let Hq := arithmeticPreimage (arithmeticFirstProjection π) G
  let Hq' := arithmeticPreimage (arithmeticFirstProjection π') G
  let Jq := arithmeticPreimage (arithmeticFirstProjection π) J
  let Jq' := arithmeticPreimage (arithmeticFirstProjection π') J
  let B := (Hq).comap Jq.toSubgroup.subtype continuous_subtype_val
  let B' := (Hq').comap Jq'.toSubgroup.subtype continuous_subtype_val
  have : Finite (Jq.toSubgroup ⧸ B.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen' Jq.toSubgroup B.toSubgroup Jq.isOpen B.isOpen
  have : Finite (Jq'.toSubgroup ⧸ B'.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen' Jq'.toSubgroup B'.toSubgroup Jq'.isOpen B'.isOpen
  let e : B ≃ₜ* Hq := Subgroup.subgroupOfContinuousMulEquivOfLe
    (show (Hq).toSubgroup ≤ Jq.toSubgroup from fun _ hx => hGJ hx)
  let e' : B' ≃ₜ* Hq' := Subgroup.subgroupOfContinuousMulEquivOfLe
    (show (Hq').toSubgroup ≤ Jq'.toSubgroup from fun _ hx => hGJ hx)
  exact openSubgroupTransfer_congr_of_inclusion B B' e e'
    (arithmeticPreimageEquiv F hF J) R (fun _ => Subtype.ext rfl)
    (arithmeticPreimageFirstAbelianizationEquiv π J z)

end MarkedConstantPreimages

end MixedAbelianProSigma

end ProCGroups.Abelian

namespace ProCGroups.Abelian

open AnabelianGeometry.FiniteField.ArithmeticSection

universe uDeck vDeck

attribute [local instance] arithmeticPreimage_compactSpace restrictedGeometric_compactSpace

/-- The arithmetic inverse image of a normal open constant subgroup is normal,
using the normality of that same subgroup under the original projection. -/
local instance arithmeticPreimage_normal
    {P : Type uDeck} {Γ : Type vDeck}
    [Group P] [Group Γ] [TopologicalSpace P] [TopologicalSpace Γ]
    (π : P →ₜ* Γ) (G : OpenSubgroup Γ) [G.toSubgroup.Normal] :
    (arithmeticPreimage π G).toSubgroup.Normal :=
  (inferInstance : G.toSubgroup.Normal).comap π.toMonoidHom

/-- The first-quotient comparison carries actual ambient conjugation to
conjugation by that same ambient element's first-quotient image. -/
theorem arithmeticPreimageFirstAbelianizationEquiv_conjugation
    {P : Type uDeck} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [T2Space P] [CompactSpace P]
    {Γ : Type vDeck} [Group Γ] [TopologicalSpace Γ]
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
    (G : OpenSubgroup Γ) [G.toSubgroup.Normal] (g : P)
    (a : TopologicalAbelianization (arithmeticPreimage π G)) :
    arithmeticPreimageFirstAbelianizationEquiv π G
        (TopologicalAbelianization.congr
          (Subgroup.conjNormalContinuousMulEquiv (arithmeticPreimage π G).toSubgroup g) a) =
      TopologicalAbelianization.congr
        (Subgroup.conjNormalContinuousMulEquiv
          (arithmeticPreimage (arithmeticFirstProjection π) G).toSubgroup
          (arithmeticFirstMk π.toMonoidHom.ker g))
        (arithmeticPreimageFirstAbelianizationEquiv π G a) := by
  obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk (arithmeticPreimage π G) a
  rw [TopologicalAbelianization.congr_apply_mk
      (G := arithmeticPreimage π G) (H := arithmeticPreimage π G)
      (Subgroup.conjNormalContinuousMulEquiv (arithmeticPreimage π G).toSubgroup g),
    arithmeticPreimageFirstAbelianizationEquiv_apply_mk,
    arithmeticPreimageFirstAbelianizationEquiv_apply_mk,
    TopologicalAbelianization.congr_apply_mk
      (G := arithmeticPreimage (arithmeticFirstProjection π) G)
      (H := arithmeticPreimage (arithmeticFirstProjection π) G)
      (Subgroup.conjNormalContinuousMulEquiv
        (arithmeticPreimage (arithmeticFirstProjection π) G).toSubgroup
        (arithmeticFirstMk π.toMonoidHom.ker g))]
  apply congrArg (TopologicalAbelianization.mk
    (arithmeticPreimage (arithmeticFirstProjection π) G))
  apply Subtype.ext
  change arithmeticFirstMk π.toMonoidHom.ker (g * x.val * g⁻¹) =
    arithmeticFirstMk π.toMonoidHom.ker g * arithmeticFirstMk π.toMonoidHom.ker x.val *
      (arithmeticFirstMk π.toMonoidHom.ker g)⁻¹
  rw [map_mul, map_mul, map_inv]

namespace MixedAbelianProSigma

/-- The same marked mixed isomorphism supplies a target lift with the same
original arithmetic label and intertwines actual conjugation on every
normal constant preimage. The lift is chosen from its actual first map. -/
theorem exists_arithmeticPreimageAbelianEquivOfMarked_conjugation
    {P P' : Type uDeck} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [T2Space P] [CompactSpace P]
    [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P']
    [T2Space P'] [CompactSpace P']
    {Γ : Type vDeck} [Group Γ] [TopologicalSpace Γ]
    (sigma : Set ℕ) (π : P →ₜ* Γ) (π' : P' →ₜ* Γ)
    [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]
    (Φ : ArithmeticQuotient sigma π.toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma π'.toMonoidHom.ker)
    (hΦ : ∀ x, arithmeticProjection sigma π' (Φ x) = arithmeticProjection sigma π x)
    (g : P) :
    ∃ g' : P', π' g' = π g ∧
      ∀ (G : OpenSubgroup Γ) [G.toSubgroup.Normal]
        (a : TopologicalAbelianization (arithmeticPreimage π G)),
        arithmeticPreimageAbelianEquivOfMarked sigma π π' Φ hΦ G
            (TopologicalAbelianization.congr
              (Subgroup.conjNormalContinuousMulEquiv (arithmeticPreimage π G).toSubgroup g)
              a) =
          TopologicalAbelianization.congr
            (Subgroup.conjNormalContinuousMulEquiv (arithmeticPreimage π' G).toSubgroup g')
            (arithmeticPreimageAbelianEquivOfMarked sigma π π' Φ hΦ G a) := by
  let F := firstEquivOfMarked sigma π π' Φ hΦ
  have hF := firstEquivOfMarked_over_base sigma π π' Φ hΦ
  let q := arithmeticFirstMk π.toMonoidHom.ker
  let q' := arithmeticFirstMk π'.toMonoidHom.ker
  obtain ⟨g', hg'⟩ := QuotientGroup.mk'_surjective
    (arithmeticFirstKernel π'.toMonoidHom.ker) (F (q g))
  have hq : q' g' = F (q g) := hg'
  have hlabel : π' g' = π g := by
    change arithmeticFirstProjection π' (q' g') = arithmeticFirstProjection π (q g)
    rw [hq]
    exact hF (q g)
  refine ⟨g', hlabel, ?_⟩
  intro G normalG a
  apply (arithmeticPreimageFirstAbelianizationEquiv π' G).injective
  rw [arithmeticPreimageAbelianEquivOfMarked_first,
    arithmeticPreimageFirstAbelianizationEquiv_conjugation,
    arithmeticPreimageFirstAbelianizationEquiv_conjugation,
    arithmeticPreimageAbelianEquivOfMarked_first]
  obtain ⟨x, hx⟩ := TopologicalAbelianization.surjective_mk
    (arithmeticPreimage (arithmeticFirstProjection π) G)
    (arithmeticPreimageFirstAbelianizationEquiv π G a)
  rw [← hx, TopologicalAbelianization.congr_apply_mk,
    TopologicalAbelianization.congr_apply_mk
      (G := arithmeticPreimage (arithmeticFirstProjection π) G)
      (H := arithmeticPreimage (arithmeticFirstProjection π) G)
      (Subgroup.conjNormalContinuousMulEquiv
        (arithmeticPreimage (arithmeticFirstProjection π) G).toSubgroup
        (arithmeticFirstMk π.toMonoidHom.ker g)),
    TopologicalAbelianization.congr_apply_mk,
    TopologicalAbelianization.congr_apply_mk
      (G := arithmeticPreimage (arithmeticFirstProjection π') G)
      (H := arithmeticPreimage (arithmeticFirstProjection π') G)
      (Subgroup.conjNormalContinuousMulEquiv
        (arithmeticPreimage (arithmeticFirstProjection π') G).toSubgroup
        (arithmeticFirstMk π'.toMonoidHom.ker g'))]
  apply congrArg (TopologicalAbelianization.mk
    (arithmeticPreimage (arithmeticFirstProjection π') G))
  apply Subtype.ext
  change F (q g * x.val * (q g)⁻¹) = q' g' * F x.val * (q' g')⁻¹
  rw [map_mul, map_mul, map_inv, hq]

end MixedAbelianProSigma

end ProCGroups.Abelian
