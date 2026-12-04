/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.CanonicalConstantCoverGeometricity
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.CanonicalConstantCoverQuotients
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverNormalizationPoints
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.MarkedConstantCover
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.QuasiSectionConstantExtension
public import Nyll.AnabelianGeometry.FiniteField.PointSections.QuasiSections
public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionDecompositionCriterion
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverNormalizationPoints
public import Nyll.SchemeTheory.Normalization.OpenGenericExtension

/-!
# Section families on the actual first arithmetic cover

Geometric sections are attached to points of the original first cover,
using the actual stabilizer and the original base-point map. Quasi-sections
belong to a point family when one of their actual representatives lies in
that stabilizer; distinct sections at a boundary point are not identified
as a single germ. The point-specific incidence relation is unchanged by
the actual finite constant-cover equivalence.
-/

@[expose] public section

universe uGeom uField₁ uField₂

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory SchemeTheory
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe v

section FirstCover

variable {X U : Scheme.{uGeom}} [IsIntegral X] [IsIntegral U] [IsNormalIntegral U]
  (j : U ⟶ X) [IsOpenImmersion j]
  (Ω : Type uGeom) [Field Ω] [Algebra U.functionField Ω]
  [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ* Γ)

/-- The geometric-section predicate uses exactly the stabilizers of closed
points on the original first cover. Both implications construct witnesses
from the same absolute normalization and its actual affine charts. -/
theorem isGeometric_iff_exists_firstCoverNormalizationPoint
    {G : OpenSubgroup Γ} (s : ArithmeticSection (arithmeticFirstProjection π) G) :
    s.IsGeometric j Ω (arithmeticFirstMk π.toMonoidHom.ker) ↔
      ∃ x : FirstCoverNormalizationPoint j Ω π,
        IsClosed ({firstCoverNormalizationBase j Ω π x} : Set X) ∧
        s.hom.toMonoidHom.range ≤
          MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker) x := by
  constructor
  · rintro ⟨z, hclosed, V, hV, hne, Q, -, hQ, hs⟩
    let : Nonempty V := hne
    let : Algebra Γ(X, V) U.functionField :=
      j.functionFieldAlgebraOfIsOpenImmersionAffine V
    have : IsFractionRing Γ(X, V) U.functionField :=
      j.functionField_isFractionRing_of_isOpenImmersionAffine V hV
    let : Algebra X.functionField Ω :=
      ((algebraMap U.functionField Ω).comp
        j.functionFieldRingEquivOfIsOpenImmersion.toRingHom).toAlgebra
    let := X.affineExtensionAlgebra V Ω
    have : IsScalarTower Γ(X, V) U.functionField Ω :=
      j.functionField_isScalarTower_of_isOpenImmersionAffine V Ω
    refine ⟨firstCoverNormalizationPointMk j Ω π z, hclosed, ?_⟩
    have hstab := firstCoverNormalizationPoint_stabilizer_chart j Ω π V hV Q
    rw [hQ] at hstab
    rw [hstab]
    exact hs
  · rintro ⟨x, hclosed, hs⟩
    obtain ⟨z, rfl⟩ := Quotient.exists_rep x
    change IsClosed ({(U.genericExtensionMorphism Ω ≫ j).fromNormalization z} : Set X)
      at hclosed
    obtain ⟨V, hV, hzV, -⟩ := exists_isAffineOpen_mem_and_subset
      (X := X) (U := ⊤)
      (x := (U.genericExtensionMorphism Ω ≫ j).fromNormalization z) (by trivial)
    let : Nonempty V := ⟨⟨(U.genericExtensionMorphism Ω ≫ j).fromNormalization z, hzV⟩⟩
    let : Algebra Γ(X, V) U.functionField :=
      j.functionFieldAlgebraOfIsOpenImmersionAffine V
    have : IsFractionRing Γ(X, V) U.functionField :=
      j.functionField_isFractionRing_of_isOpenImmersionAffine V hV
    let : Algebra X.functionField Ω :=
      ((algebraMap U.functionField Ω).comp
        j.functionFieldRingEquivOfIsOpenImmersion.toRingHom).toAlgebra
    let := X.affineExtensionAlgebra V Ω
    have : IsScalarTower Γ(X, V) U.functionField Ω :=
      j.functionField_isScalarTower_of_isOpenImmersionAffine V Ω
    obtain ⟨Q, hQ, -, hQmax⟩ :=
      exists_openGenericNormalizationChart_maximalPoint j Ω V hV z hzV hclosed
    refine ⟨z, hclosed, V, hV, inferInstance, Q, hQmax, hQ, ?_⟩
    have hstab := firstCoverNormalizationPoint_stabilizer_chart j Ω π V hV Q
    rw [hQ] at hstab
    exact (congrArg
      (fun H : Subgroup (ArithmeticFirstQuotient π.toMonoidHom.ker) =>
        s.hom.toMonoidHom.range ≤ H) hstab).mp hs

/-- All raw quasi-sections having an actual representative in the stabilizer
of this specified first-cover point. This is a family of germs, not one germ. -/
def firstCoverPointQuasiSections (x : FirstCoverNormalizationPoint j Ω π) :
    Set (QuasiSection (arithmeticFirstProjection π)) :=
  {q | ∃ (G : OpenSubgroup Γ) (s : ArithmeticSection (arithmeticFirstProjection π) G),
    s.quasiSection = q ∧ s.hom.toMonoidHom.range ≤
      MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker) x}

/-- The geometric germs are precisely the union of the actual point
families over closed base points. No uniqueness or disjointness of these
families is asserted. -/
theorem exists_geometric_representative_iff_firstCoverPoint
    (q : QuasiSection (arithmeticFirstProjection π)) :
    (∃ (G : OpenSubgroup Γ) (s : ArithmeticSection (arithmeticFirstProjection π) G),
      s.quasiSection = q ∧ s.IsGeometric j Ω (arithmeticFirstMk π.toMonoidHom.ker)) ↔
      ∃ x : FirstCoverNormalizationPoint j Ω π,
        IsClosed ({firstCoverNormalizationBase j Ω π x} : Set X) ∧
        q ∈ firstCoverPointQuasiSections j Ω π x := by
  constructor
  · rintro ⟨G, s, hsq, hs⟩
    obtain ⟨x, hx, hsx⟩ :=
      (isGeometric_iff_exists_firstCoverNormalizationPoint j Ω π s).mp hs
    exact ⟨x, hx, G, s, hsq, hsx⟩
  · rintro ⟨x, hx, G, s, hsq, hsx⟩
    exact ⟨G, s, hsq,
      (isGeometric_iff_exists_firstCoverNormalizationPoint j Ω π s).mpr ⟨x, hx, hsx⟩⟩

end FirstCover

private local instance connectedLeftIntegral
    {U : Scheme.{uGeom}} [IsIntegral U] [IsNormalIntegral U]
    (W : FiniteEtale U) [IsConnected W] : IsIntegral W.left :=
  isIntegral_left_of_isConnected_finiteEtale W

section ConstantCover

variable (k κ Ω : Type uGeom) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {X U : Scheme.{uGeom}} [IsIntegral X] [IsNormalIntegral X]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : X ⟶ Spec (.of k)) [GeometricallyConnected c]
  (j : U ⟶ X) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  (G : OpenSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (a : G ≃ₜ* Gal(κ/E))
  (ha : ∀ (σ : G) (x : κ), a σ x = (σ : Gal(κ/k)) x)

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
local notation "W" => CategoryTheory.Functor.obj (pullback (j ≫ c)) (originalConstantFieldCover k E)
local notation "fE" => Limits.pullback.fst
  (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j ≫ c)
local notation "jE" => constantBaseChangeOpen k E c j

omit [IsIntegral X] [IsNormalIntegral X] [GeometricallyConnected c]
  [IsOpenImmersion j] in
/-- The actual generic-point section becomes the original reparametrized
section under the actual generic first-quotient comparison. -/
theorem constantCoverGenericSection_transport
    (s : ArithmeticSection (arithmeticFirstProjection π) G) :
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    let φ := constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
    let hφ : ∀ y, reparametrizedArithmetic (arithmeticFirstProjection π) G a (φ y) =
        arithmeticFirstProjection πE y :=
      constantCoverGenericFirstQuotientEquiv_arithmetic k κ Ω (j ≫ c) E G hfix a ha
    (constantCoverGenericSection k κ Ω c j E G hfix a ha s).transport φ hφ =
      s.reparametrizedSection a := by
  intro instLΩ instSep πE φ hφ
  apply ArithmeticSection.ext
  apply ContinuousMonoidHom.ext
  intro g
  let FirstEquiv (p : Spec (.of Ω) ⟶ (W).left) :=
    ArithmeticFirstQuotient (arithmeticFundamentalGroupHom E κ fE p).toMonoidHom.ker ≃ₜ*
      arithmeticPreimage (arithmeticFirstProjection π) G
  have hp := constantCover_genericPoint k κ Ω (j ≫ c) E
  have ht := geometricPoint_transport_property₂
    (B := FirstEquiv)
    (C := fun p : Spec (.of Ω) ⟶ (W).left =>
      ArithmeticSection (arithmeticFirstProjection (arithmeticFundamentalGroupHom E κ fE p))
        (⊤ : OpenSubgroup Gal(κ/E)))
    (R := fun _ e t => ∀ g, e (t.hom g) = (s.reparametrizedSection a).hom g)
    hp.symm
    (constantCoverFirstQuotientEquiv k κ E (j ≫ c)
      (U.genericExtensionMorphism Ω) G hfix a ha)
    (constantCoverCanonicalSection k κ E (j ≫ c)
      (U.genericExtensionMorphism Ω) G hfix a ha s)
    (constantCoverCanonicalSection_image k κ E (j ≫ c)
      (U.genericExtensionMorphism Ω) G hfix a ha s)
  exact ht g

/-- Restriction and open-domain extension give an actual equivalence of
the quasi-sections of the two original first quotients. -/
def constantCoverQuasiSectionEquiv :
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    QuasiSection (arithmeticFirstProjection π) ≃
      QuasiSection (arithmeticFirstProjection (arithmeticFundamentalGroupHom E κ fE
        ((W).left.genericExtensionMorphism Ω))) := by
  intro instLΩ instSep
  let φ := constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
  let hφ := constantCoverGenericFirstQuotientEquiv_arithmetic
    k κ Ω (j ≫ c) E G hfix a ha
  exact (constantQuasiSectionEquiv (arithmeticFirstProjection π) G a).trans
    (transportQuasiSectionEquiv φ hφ).symm

omit [IsIntegral X] [IsNormalIntegral X] [GeometricallyConnected c]
  [IsOpenImmersion j] in
/-- A section already defined on the chosen constant subgroup is sent to
the germ of its original canonical section on the actual constant cover. -/
theorem constantCoverQuasiSectionEquiv_apply_quasiSection
    (s : ArithmeticSection (arithmeticFirstProjection π) G) :
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    constantCoverQuasiSectionEquiv k κ Ω c j E G hfix a ha s.quasiSection =
      (constantCoverGenericSection k κ Ω c j E G hfix a ha s).quasiSection := by
  intro instLΩ instSep
  let φ := constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
  let hφ := constantCoverGenericFirstQuotientEquiv_arithmetic
    k κ Ω (j ≫ c) E G hfix a ha
  let e := transportQuasiSectionEquiv φ hφ
  apply e.injective
  calc
    e (constantCoverQuasiSectionEquiv k κ Ω c j E G hfix a ha s.quasiSection) =
        constantQuasiSectionEquiv (arithmeticFirstProjection π) G a s.quasiSection := by
      change e (e.symm
        (constantQuasiSectionEquiv (arithmeticFirstProjection π) G a s.quasiSection)) = _
      exact e.apply_symm_apply _
    _ = (s.reparametrizedSection a).quasiSection :=
      constantQuasiSectionEquiv_reparametrizedSection (arithmeticFirstProjection π) G a s
    _ = e (constantCoverGenericSection k κ Ω c j E G hfix a ha s).quasiSection :=
      (congrArg quasiSection
        (constantCoverGenericSection_transport k κ Ω c j E G hfix a ha s)).symm

omit [IsIntegral X] [IsNormalIntegral X] [GeometricallyConnected c] in
/-- Restriction to the actual finite constant field preserves the incidence
of this section with this same first-cover point. The point map and section
map are the previously constructed original geometric maps. -/
theorem constantCoverGenericSection_range_le_stabilizer_iff
    (s : ArithmeticSection (arithmeticFirstProjection π) G)
    (x : FirstCoverNormalizationPoint j Ω π) :
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    let _ : MulAction (ArithmeticFirstQuotient πE.toMonoidHom.ker)
        (FirstCoverNormalizationPoint jE Ω πE) :=
      firstCoverNormalizationPointAction (U := (W).left) jE Ω πE
    (constantCoverGenericSection k κ Ω c j E G hfix a ha s).hom.toMonoidHom.range ≤
        MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker)
          (constantCoverFirstNormalizationPointEquiv k κ Ω c j E G hfix a ha x) ↔
      s.hom.toMonoidHom.range ≤
        MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker) x := by
  intro instFL instLΩ towerFLΩ instSep πE pointAction
  let sE := constantCoverGenericSection k κ Ω c j E G hfix a ha s
  let φ := constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
  let eX := constantCoverFirstNormalizationPointEquiv k κ Ω c j E G hfix a ha
  have hvalue (g : (⊤ : OpenSubgroup Gal(κ/E))) :
      (φ (sE.hom g) : ArithmeticFirstQuotient (π).toMonoidHom.ker) =
        s.hom (a.symm g.val) := by
    exact congrArg (fun t : ArithmeticSection
        (reparametrizedArithmetic (arithmeticFirstProjection π) G a)
        (⊤ : OpenSubgroup Gal(κ/E)) => (t.hom g).val)
      (constantCoverGenericSection_transport k κ Ω c j E G hfix a ha s)
  have haction (g : (⊤ : OpenSubgroup Gal(κ/E))) :
      eX (s.hom (a.symm g.val) • x) = pointAction.smul (sE.hom g) (eX x) := by
    rw [← hvalue g]
    exact constantCoverFirstNormalizationPointEquiv_smul
      k κ Ω c j E G hfix a ha (sE.hom g) x
  constructor
  · intro hs y hy
    obtain ⟨g, rfl⟩ := hy
    apply eX.injective
    have h := haction ⟨a g, by trivial⟩
    rw [a.symm_apply_apply] at h
    exact h.trans (hs ⟨⟨a g, by trivial⟩, rfl⟩)
  · intro hs y hy
    obtain ⟨g, rfl⟩ := hy
    exact (haction g).symm.trans (congrArg eX (hs ⟨a.symm g.val, rfl⟩))

omit [IsIntegral X] [IsNormalIntegral X] [GeometricallyConnected c] in
/-- The full raw-germ family of the specified original first-cover point
is preserved and reflected by the actual finite constant-cover germ map.
Representatives may have any open arithmetic domain on either side. -/
theorem constantCoverQuasiSectionEquiv_mem_firstCoverPointQuasiSections_iff
    (x : FirstCoverNormalizationPoint j Ω π)
    (q : QuasiSection (arithmeticFirstProjection π)) :
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    let _ : MulAction (ArithmeticFirstQuotient πE.toMonoidHom.ker)
        (FirstCoverNormalizationPoint jE Ω πE) :=
      firstCoverNormalizationPointAction (U := (W).left) jE Ω πE
    constantCoverQuasiSectionEquiv k κ Ω c j E G hfix a ha q ∈
        firstCoverPointQuasiSections (U := (W).left) jE Ω πE
          (constantCoverFirstNormalizationPointEquiv k κ Ω c j E G hfix a ha x) ↔
      q ∈ firstCoverPointQuasiSections j Ω π x := by
  intro instFL instLΩ towerFLΩ instSep πE pointAction
  let φ := constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
  let hφ := constantCoverGenericFirstQuotientEquiv_arithmetic
    k κ Ω (j ≫ c) E G hfix a ha
  let e := transportQuasiSectionEquiv φ hφ
  let eX := constantCoverFirstNormalizationPointEquiv k κ Ω c j E G hfix a ha
  let D := MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker) x
  let DG := D.comap (arithmeticPreimage (arithmeticFirstProjection π) G).toSubgroup.subtype
  have hstab : DG.comap φ.toMonoidHom =
      MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker) (eX x) := by
    ext g
    change (φ g : ArithmeticFirstQuotient (π).toMonoidHom.ker) • x = x ↔
      pointAction.smul g (eX x) = eX x
    have h := constantCoverFirstNormalizationPointEquiv_smul
      k κ Ω c j E G hfix a ha g x
    constructor
    · intro hfixed
      exact h.symm.trans (congrArg eX hfixed)
    · intro hfixed
      apply eX.injective
      exact h.trans hfixed
  have ht := transportQuasiSection_mem_subgroupFamily_iff
    (arithmeticFirstProjection πE) φ hφ DG
    (constantCoverQuasiSectionEquiv k κ Ω c j E G hfix a ha q)
  have hq : transportQuasiSection φ hφ
      (constantCoverQuasiSectionEquiv k κ Ω c j E G hfix a ha q) =
        constantQuasiSectionEquiv (arithmeticFirstProjection π) G a q := by
    change e (e.symm (constantQuasiSectionEquiv (arithmeticFirstProjection π) G a q)) = _
    exact e.apply_symm_apply _
  rw [hstab, hq] at ht
  exact ht.symm.trans
    (constantQuasiSectionEquiv_mem_subgroupFamily_iff (arithmeticFirstProjection π) G a D q)

omit [IsIntegral X] [IsNormalIntegral X] [GeometricallyConnected c] in
/-- Equality of the actual point-family sets, under the specified original
constant-cover maps on both points and quasi-sections. -/
theorem image_constantCoverQuasiSectionEquiv_firstCoverPointQuasiSections
    (x : FirstCoverNormalizationPoint j Ω π) :
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    constantCoverQuasiSectionEquiv k κ Ω c j E G hfix a ha ''
        firstCoverPointQuasiSections j Ω π x =
      firstCoverPointQuasiSections (U := (W).left) jE Ω πE
        (constantCoverFirstNormalizationPointEquiv k κ Ω c j E G hfix a ha x) := by
  intro instFL instLΩ towerFLΩ instSep πE
  let e := constantCoverQuasiSectionEquiv k κ Ω c j E G hfix a ha
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact (constantCoverQuasiSectionEquiv_mem_firstCoverPointQuasiSections_iff
      k κ Ω c j E G hfix a ha x r).mpr hr
  · intro hq
    refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
    apply (constantCoverQuasiSectionEquiv_mem_firstCoverPointQuasiSections_iff
      k κ Ω c j E G hfix a ha x (e.symm q)).mp
    change e (e.symm q) ∈ _
    rw [e.apply_symm_apply]
    exact hq

end ConstantCover

end AnabelianGeometry.FiniteField.ArithmeticSection
