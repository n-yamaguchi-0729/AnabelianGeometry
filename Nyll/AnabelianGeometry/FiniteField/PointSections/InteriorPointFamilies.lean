/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.InteriorQuasiSectionFamilies
public import Nyll.EtaleFundamentalGroups.Inertia.InteriorFirstCoverDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPointArithmeticImage
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-!
# Singleton families of original interior points

The original interior decomposition group is compact, has open arithmetic
image, and has no geometric kernel. Its actual arithmetic projection is
therefore a topological isomorphism onto that open image. Its inverse gives
an original section whose range is the entire decomposition group.

Every section contained in this same decomposition group has the same raw
germ. Consequently the actual interior point families are precisely the
singletons in the interior raw-germ subset already identified through the
original open-cover point criterion. Neither a section-family classification
nor a decomposition comparison is supplied as a hypothesis.
-/

@[expose] public section

universe uGeom uField₁ uField₂

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe u v

section InjectiveSubgroup

variable {P : Type u} {Γ : Type v} [Group P] [Group Γ]
  [TopologicalSpace P] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) (D : Subgroup P)

private theorem injective_subgroup_projection_of_inf_ker_eq_bot
    (hcap : D ⊓ π.toMonoidHom.ker = ⊥) :
    Function.Injective (fun d : D => π d.val) := by
  intro d e he
  have hπ : π d.val = π e.val := he
  apply Subtype.ext
  apply mul_inv_eq_one.mp
  have hmem : d.val * e.val⁻¹ ∈ D ⊓ π.toMonoidHom.ker := by
    refine ⟨D.mul_mem d.property (D.inv_mem e.property), ?_⟩
    change π (d.val * e.val⁻¹) = 1
    rw [map_mul, map_inv, hπ, mul_inv_cancel]
  exact Subgroup.mem_bot.mp (hcap ▸ hmem)

private theorem exists_section_range_eq_of_compact_inf_ker_eq_bot
    [CompactSpace D] [T2Space Γ]
    (hcap : D ⊓ π.toMonoidHom.ker = ⊥)
    (hopen : IsOpen (D.map π.toMonoidHom : Set Γ)) :
    ∃ s : ArithmeticSection π (⟨D.map π.toMonoidHom, hopen⟩ : OpenSubgroup Γ),
      s.hom.toMonoidHom.range = D := by
  let G : OpenSubgroup Γ := ⟨D.map π.toMonoidHom, hopen⟩
  let f : D →ₜ* G :=
    { toFun := fun d => ⟨π d.val, ⟨d.val, d.property, rfl⟩⟩
      map_one' := Subtype.ext π.map_one
      map_mul' := fun d e => Subtype.ext (π.map_mul d.val e.val)
      continuous_toFun := (π.continuous_toFun.comp continuous_subtypeVal).subtype_mk
        (fun d => ⟨d.val, d.property, rfl⟩) }
  have hf : Function.Bijective f := by
    constructor
    · intro d e h
      exact injective_subgroup_projection_of_inf_ker_eq_bot π D hcap
        (congrArg Subtype.val h)
    · rintro ⟨γ, d, hd, hγ⟩
      exact ⟨⟨d, hd⟩, Subtype.ext hγ⟩
  let e := ContinuousMulEquiv.ofBijectiveCompactToT2 f.toMonoidHom f.continuous_toFun hf
  let s : ArithmeticSection π G :=
    { hom :=
        { toMonoidHom := D.subtype.comp e.symm.toMonoidHom
          continuous_toFun := continuous_subtypeVal.comp e.symm.continuous_toFun }
      «over» := fun g => congrArg Subtype.val (e.apply_symm_apply g) }
  refine ⟨s, ?_⟩
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    exact (e.symm g).property
  · intro hx
    exact ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩

private theorem sameGerm_of_ranges_le_of_inf_ker_eq_bot
    (hcap : D ⊓ π.toMonoidHom.ker = ⊥)
    {G H : OpenSubgroup Γ} (s : ArithmeticSection π G) (t : ArithmeticSection π H)
    (hs : s.hom.toMonoidHom.range ≤ D) (ht : t.hom.toMonoidHom.range ≤ D) :
    SameGerm s t := by
  refine ⟨G ⊓ H, inf_le_left, inf_le_right, ?_⟩
  intro g
  let x : D := ⟨s.hom ⟨g.val, g.property.1⟩, hs ⟨⟨g.val, g.property.1⟩, rfl⟩⟩
  let y : D := ⟨t.hom ⟨g.val, g.property.2⟩, ht ⟨⟨g.val, g.property.2⟩, rfl⟩⟩
  have hxy : π x.val = π y.val :=
    (s.over ⟨g.val, g.property.1⟩).trans (t.over ⟨g.val, g.property.2⟩).symm
  exact congrArg Subtype.val
    (injective_subgroup_projection_of_inf_ker_eq_bot π D hcap hxy)

end InjectiveSubgroup

variable (k κ Ω : Type uGeom) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsAlgClosed κ] [IsSepClosure k κ]
  {X U : Scheme.{uGeom}} [IsIntegral X] [IsNormalIntegral X]
  [IsIntegral U] [IsNormalIntegral U]
  (c : X ⟶ Spec (.of k)) [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)

/-- At every original closed interior point, an actual section over its
actual open arithmetic image has range equal to the full decomposition
group, and its raw germ is the entire point family. -/
theorem exists_firstCoverInteriorPoint_section_and_singleton_family
    (x : FirstCoverNormalizationPoint j Ω π)
    (hclosed : IsClosed ({firstCoverNormalizationBase j Ω π x} : Set X))
    (hopen : firstCoverNormalizationBase j Ω π x ∈ Set.range j) :
    ∃ (G : OpenSubgroup Gal(κ/k)) (s : ArithmeticSection (arithmeticFirstProjection π) G),
      G.toSubgroup = (MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker) x).map
          (arithmeticFirstProjection π).toMonoidHom ∧
      s.hom.toMonoidHom.range =
        MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker) x ∧
      firstCoverPointQuasiSections j Ω π x = {s.quasiSection} := by
  let D := MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker) x
  have : CompactSpace D := isCompact_iff_compactSpace.mp
    (firstCoverNormalizationPoint_decomposition_isCompact j Ω π x)
  have hcap : D ⊓ (arithmeticFirstProjection π).toMonoidHom.ker = ⊥ :=
    firstCoverInteriorPoint_decomposition_inf_ker_eq_bot k κ Ω c j x hclosed hopen
  have harith : IsOpen (D.map (arithmeticFirstProjection π).toMonoidHom : Set Gal(κ/k)) := by
    obtain ⟨z, rfl⟩ := Quotient.exists_rep x
    exact firstCoverNormalizationPoint_arithmeticImage_isOpen k κ Ω c j z hclosed
  let G : OpenSubgroup Gal(κ/k) := ⟨D.map (arithmeticFirstProjection π).toMonoidHom, harith⟩
  obtain ⟨s, hs⟩ := exists_section_range_eq_of_compact_inf_ker_eq_bot
    (arithmeticFirstProjection π) D hcap harith
  refine ⟨G, s, rfl, hs, ?_⟩
  ext r
  constructor
  · rintro ⟨H, t, ht, hD⟩
    change r = s.quasiSection
    exact ht.symm.trans ((quasiSection_eq_iff t s).mpr
      (sameGerm_of_ranges_le_of_inf_ker_eq_bot
        (arithmeticFirstProjection π) D hcap t s hD hs.le))
  · intro hr
    change r = s.quasiSection at hr
    exact ⟨G, s, hr.symm, hs.le⟩

/-- Intrinsic R2 classification: the original closed interior point
families are exactly the singleton subsets belonging to the interior
raw-germ subset supplied by the proved open-neighborhood criterion. -/
theorem exists_interiorPointFamily_iff_singleton
    (S : Set (QuasiSection (arithmeticFirstProjection π))) :
    (∃ x : FirstCoverNormalizationPoint j Ω π,
      IsClosed ({firstCoverNormalizationBase j Ω π x} : Set X) ∧
        firstCoverNormalizationBase j Ω π x ∈ Set.range j ∧
          firstCoverPointQuasiSections j Ω π x = S) ↔
    ∃ r : QuasiSection (arithmeticFirstProjection π),
      r ∈ interiorQuasiSections j Ω π ∧ S = {r} := by
  constructor
  · rintro ⟨x, hclosed, hopen, rfl⟩
    obtain ⟨G, s, -, hs, hfamily⟩ :=
      exists_firstCoverInteriorPoint_section_and_singleton_family k κ Ω c j x hclosed hopen
    refine ⟨s.quasiSection, ?_, hfamily⟩
    exact (mem_interiorQuasiSections_iff_firstCoverPoint j Ω π s.quasiSection).mpr
      ⟨x, hclosed, hopen, G, s, rfl, hs.le⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨x, hclosed, hopen, hmem⟩ :=
      (mem_interiorQuasiSections_iff_firstCoverPoint j Ω π r).mp hr
    obtain ⟨G, s, -, -, hfamily⟩ :=
      exists_firstCoverInteriorPoint_section_and_singleton_family k κ Ω c j x hclosed hopen
    have hrq : r = s.quasiSection := by
      rw [hfamily] at hmem
      exact Set.mem_singleton_iff.mp hmem
    exact ⟨x, hclosed, hopen, hfamily.trans (congrArg (fun q => ({q} :
      Set (QuasiSection (arithmeticFirstProjection π)))) hrq.symm)⟩

end AnabelianGeometry.FiniteField.ArithmeticSection
