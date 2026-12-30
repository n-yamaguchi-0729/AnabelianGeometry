/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FirstAbelianCovers
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenSubgroupDiagram
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.ClosedAndCosets

/-!
# Arithmetic sections and their actual covering neighborhoods

A section is a continuous splitting over an open subgroup of the original
arithmetic group. Its neighborhoods are all open subgroups containing its
image, ordered by reverse inclusion for the inverse system. Their pullbacks
to the original fundamental group give actual pointed connected covers.

The final stabilizer lemma records the last step of the geometric-section
criterion: surjectivity of a decomposition subgroup intersected with the
section image forces the entire section image into that decomposition group.
It does not replace the geometric lifting argument which supplies surjectivity.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace AnabelianGeometry.FiniteField

universe u v a b c

variable {P : Type u} {Γ : Type v} [Group P] [Group Γ]
  [TopologicalSpace P] [TopologicalSpace Γ]

/-- A continuous section over an open subgroup of the marked arithmetic group. -/
structure ArithmeticSection (π : P →ₜ* Γ) (G : OpenSubgroup Γ) where
  /-- The actual homomorphism into the arithmetic fundamental group. -/
  hom : G →ₜ* P
  /-- The homomorphism splits the original arithmetic projection over `G`. -/
  over : ∀ g : G, π (hom g) = (g : Γ)

namespace ArithmeticSection

variable {π : P →ₜ* Γ} {G : OpenSubgroup Γ} (s : ArithmeticSection π G)

/-- An arithmetic section is injective because its arithmetic projection is inclusion. -/
theorem injective : Function.Injective s.hom := by
  intro g h heq
  apply Subtype.ext
  exact (s.over g).symm.trans ((congrArg π heq).trans (s.over h))

/-- All covering neighborhoods of the section, with inclusion as order. -/
abbrev Neighborhood := {H : OpenSubgroup P // s.hom.toMonoidHom.range ≤ H.toSubgroup}

/-- Intersections of covering neighborhoods remain covering neighborhoods. -/
def intersection (H K : s.Neighborhood) : s.Neighborhood :=
  ⟨H.val ⊓ K.val, fun _ hx => ⟨H.property hx, K.property hx⟩⟩

/-- The reverse-inclusion index is directed, using actual subgroup intersections. -/
theorem neighborhoods_directed : Directed (· ≤ ·) (id : s.Neighborhoodᵒᵈ → s.Neighborhoodᵒᵈ) := by
  intro H K
  refine ⟨s.intersection H K, ?_, ?_⟩
  · change H.val ⊓ K.val ≤ H.val
    exact inf_le_left
  · change H.val ⊓ K.val ≤ K.val
    exact inf_le_right

/-- There is always the trivial covering neighborhood consisting of the whole group. -/
instance neighborhood_nonempty : Nonempty s.Neighborhood := ⟨⟨⊤, le_top⟩⟩

/-- Pullback of the section neighborhoods to the original fundamental group. -/
def neighborhoodPreimage {Q : Type a} [Group Q] [TopologicalSpace Q]
    (ρ : Q →ₜ* P) : s.Neighborhood ⥤ OpenSubgroup Q where
  obj H := H.val.comap ρ.toMonoidHom ρ.continuous_toFun
  map h := homOfLE (Subgroup.comap_mono (leOfHom h))

/-- The actual connected pointed covering diagram associated to the section.
Here `ρ` is the original projection from the fiber-functor automorphism group
to the chosen arithmetic quotient, rather than a replacement group model. -/
def coverDiagram {C : Type a} [Category.{b} C] [GaloisCategory C]
    (F : C ⥤ FintypeCat.{c}) [FiberFunctor F]
    (ρ : Aut F →ₜ* P) : s.Neighborhood ⥤ C :=
  s.neighborhoodPreimage ρ ⋙ openSubgroupCoverDiagram F

instance coverDiagram_isConnected {C : Type a} [Category.{b} C] [GaloisCategory C]
    (F : C ⥤ FintypeCat.{c}) [FiberFunctor F]
    (ρ : Aut F →ₜ* P) (H : s.Neighborhood) :
    IsConnected ((s.coverDiagram F ρ).obj H) :=
  openSubgroupCover_isConnected F _

/-- The actual chosen fiber point of a section's covering neighborhood. -/
def coverPoint {C : Type a} [Category.{b} C] [GaloisCategory C]
    (F : C ⥤ FintypeCat.{c}) [FiberFunctor F]
    (ρ : Aut F →ₜ* P) (H : s.Neighborhood) : F.obj ((s.coverDiagram F ρ).obj H) :=
  openSubgroupCoverPoint F ((s.neighborhoodPreimage ρ).obj H)

/-- The chosen points are compatible with the original covering transitions. -/
theorem coverPoint_naturality {C : Type a} [Category.{b} C] [GaloisCategory C]
    (F : C ⥤ FintypeCat.{c}) [FiberFunctor F]
    (ρ : Aut F →ₜ* P) {H K : s.Neighborhood} (f : H ⟶ K) :
    F.map ((s.coverDiagram F ρ).map f) (s.coverPoint F ρ H) = s.coverPoint F ρ K :=
  openSubgroupCoverMap_point F (leOfHom ((s.neighborhoodPreimage ρ).map f))

/-- A decomposition subgroup contains the section precisely when its intersection
with the section image supplies every arithmetic element of the original domain. -/
theorem range_le_iff_intersection_projects (D : Subgroup P) :
    s.hom.toMonoidHom.range ≤ D ↔
      ∀ g : G, ∃ x : P, x ∈ D ⊓ s.hom.toMonoidHom.range ∧ π x = (g : Γ) := by
  constructor
  · intro h g
    exact ⟨s.hom g, ⟨h ⟨g, rfl⟩, ⟨g, rfl⟩⟩, s.over g⟩
  · intro h x hx
    obtain ⟨g, rfl⟩ := hx
    obtain ⟨y, hy, he⟩ := h g
    obtain ⟨g', rfl⟩ := hy.2
    have hg : g' = g := Subtype.ext ((s.over g').symm.trans he)
    exact hg ▸ hy.1

/-- If one closed decomposition subgroup supplies every arithmetic element
in every covering neighborhood, compactness supplies the same elements in
the section image itself. Thus the entire section lies in that subgroup.
This uses the original section and projection, without an assumed inverse-limit
surjectivity statement. -/
theorem range_le_of_neighborhoods_project
    [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    [T2Space Γ] [CompactSpace G]
    (D : ClosedSubgroup P)
    (h : ∀ H : s.Neighborhood, ∀ g : G,
      ∃ x : P, x ∈ (D : Subgroup P) ⊓ H.val.toSubgroup ∧ π x = (g : Γ)) :
    s.hom.toMonoidHom.range ≤ (D : Subgroup P) := by
  apply (s.range_le_iff_intersection_projects (D : Subgroup P)).mpr
  intro g
  let C : s.Neighborhood → Set P := fun H =>
    {x | x ∈ (D : Subgroup P) ⊓ H.val.toSubgroup ∧ π x = (g : Γ)}
  have hclosed (H : s.Neighborhood) : IsClosed (C H) :=
    (D.isClosed'.inter H.val.isClosed).inter
      (isClosed_eq π.continuous_toFun continuous_const)
  have hdir : Directed (· ⊇ ·) C := by
    intro H K
    refine ⟨s.intersection H K, ?_, ?_⟩
    · intro x hx
      exact ⟨⟨hx.1.1, hx.1.2.1⟩, hx.2⟩
    · intro x hx
      exact ⟨⟨hx.1.1, hx.1.2.2⟩, hx.2⟩
  obtain ⟨x, hx⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir
      (fun H => h H g) (fun H => (hclosed H).isCompact) hclosed
  have hxH (H : s.Neighborhood) : x ∈ (D : Subgroup P) ⊓ H.val.toSubgroup ∧
      π x = (g : Γ) := Set.mem_iInter.mp hx H
  have hsclosed : IsClosed (s.hom.toMonoidHom.range : Set P) :=
    (isCompact_range s.hom.continuous_toFun).isClosed
  have hxS : x ∈ s.hom.toMonoidHom.range := by
    change x ∈ (⟨s.hom.toMonoidHom.range, hsclosed⟩ : ClosedSubgroup P).toSubgroup
    rw [ProCGroups.ProC.closedSubgroup_eq_sInf_open]
    apply Subgroup.mem_sInf.mpr
    intro H hH
    exact (hxH ⟨⟨H, hH.1⟩, hH.2⟩).1.2
  have ht := hxH ⟨⊤, le_top⟩
  exact ⟨x, ⟨ht.1.1, hxS⟩, ht.2⟩

end ArithmeticSection

end AnabelianGeometry.FiniteField
