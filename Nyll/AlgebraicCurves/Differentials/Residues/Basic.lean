/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Differentials.Local.Uniformizer
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical

/-! # Residues as linear functionals on adeles

The local rule specifies a linear extension from the simple poles.
It already forces integral elements into the kernel. A canonical
extension is normalized on the remaining inverse monomials.
For a fixed differential the resulting trace functionals have locally
finite sum on the adele space.
-/

@[expose] public section

noncomputable section

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace Place

/-- Local residue functional with its simple-pole normalization. -/
structure LocalResidueData (v : Place K F) where
  /-- Residue as a linear function of the coefficient. -/
  res : F →ₗ[K] v.ResidueField
  /-- An at most simple pole is evaluated after multiplication by a uniformizer. -/
  res_simplePole (f : F) (hf : v.uniformizer * f ∈ v.toValuationSubring) :
    res f = IsLocalRing.residue v.toValuationSubring ⟨_, hf⟩

/-- Local residue data normalized also on higher pole monomials. -/
structure CanonicalLocalResidueDataK (v : Place K F) extends LocalResidueData v where
  /-- Normalization on higher powers of the inverse parameter. -/
  res_higherPoleMonomial (n : ℕ) (hn : 1 ≤ n) : res (v.uniformizer ^ (n + 1))⁻¹ = 0

variable {v : Place K F}

/-- Multiplication by the parameter sends the valuation ring into its
maximal ideal, so integral vanishing needs no separate axiom. -/
theorem LocalResidueData.res_of_mem (R : v.LocalResidueData) (f : F)
    (hf : f ∈ v.toValuationSubring) : R.res f = 0 := by
  have ht := (v.integral_iff_order (f := v.uniformizer)).mpr
    (by rw [v.ord_uniformizer]; exact zero_le_one)
  have mem := (v.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos ht).mpr
    (.inr (by rw [v.ord_uniformizer]; exact zero_lt_one))
  rw [R.res_simplePole f (mul_mem ht hf), IsLocalRing.residue_eq_zero_iff]
  change (⟨_, ht⟩ : v.toValuationSubring) * ⟨f, hf⟩ ∈ IsLocalRing.maximalIdeal v.toValuationSubring
  exact Ideal.mul_mem_right _ _ mem

theorem CanonicalLocalResidueDataK.res_of_mem (R : v.CanonicalLocalResidueDataK) (f : F)
    (hf : f ∈ v.toValuationSubring) : R.res f = 0 :=
  R.toLocalResidueData.res_of_mem f hf

theorem LocalResidueData.res_uniformizer_inv (R : v.LocalResidueData) :
    R.res v.uniformizer⁻¹ = 1 := by
  have eq := mul_inv_cancel₀ v.uniformizer_ne_zero
  have ht : v.uniformizer * v.uniformizer⁻¹ ∈ v.toValuationSubring := eq.symm ▸ one_mem _
  exact (R.res_simplePole _ ht).trans ((congrArg (IsLocalRing.residue v.toValuationSubring)
    (show (⟨_, ht⟩ : v.toValuationSubring) = 1 from Subtype.ext eq)).trans (map_one _))

theorem LocalResidueData.res_eq_zero_of_ord_nonneg {v : Place K F} (R : v.LocalResidueData)
    {f : F} (hf : f = 0 ∨ 0 ≤ v.ord f) : R.res f = 0 :=
  hf.elim (fun h => (congrArg R.res h).trans (map_zero _)) (fun h => R.res_of_mem f
    (v.integral_iff_order.mpr h))

theorem CanonicalLocalResidueDataK.res_eq_zero_of_ord_nonneg {v : Place K F}
    (R : v.CanonicalLocalResidueDataK) {f : F} (hf : f = 0 ∨ 0 ≤ v.ord f) : R.res f = 0 :=
  R.toLocalResidueData.res_eq_zero_of_ord_nonneg hf

/-- Pair a local function with a differential, reducing and tracing the product. -/
def LocalResidueData.pairing (R : v.LocalResidueData) (ω : Ω[F⁄K]) : F →ₗ[K] K :=
  (Algebra.trace K v.ResidueField).comp (R.res.comp (LinearMap.mulRight K (v.differentialCoeff ω)))

end Place

/-- Existence of local residue functionals. -/
class HasLocalResidue (K F : Type*) [Field K] [Field F] [Algebra K F] : Prop where
  /-- Residue data at each place. -/
  exists_data (v : Place K F) : Nonempty v.LocalResidueData

/-- Existence of normalized local residues. -/
class HasCanonicalLocalResidueK (K F : Type*) [Field K] [Field F] [Algebra K F] : Prop where
  /-- Normalized data at each place. -/
  exists_data (v : Place K F) : Nonempty v.CanonicalLocalResidueDataK

/-- A chosen family of normalized residues. -/
class HasCanonicalLocalResidueKStar (K F : Type*) [Field K] [Field F] [Algebra K F] where
  /-- The chosen data for a place. -/
  dataKStar (v : Place K F) : v.CanonicalLocalResidueDataK

/-- Nonvanishing of the residue field trace. -/
class HasSeparableResidue (K F : Type*) [Field K] [Field F] [Algebra K F] : Prop where
  /-- The trace functional is nonzero at each place. -/
  trace_ne_zero (v : Place K F) : Algebra.trace K v.ResidueField ≠ 0

instance (priority := 100) instHasLocalResidue_of_hasCanonicalLocalResidueK
    [HasCanonicalLocalResidueK K F] : HasLocalResidue K F where
  exists_data v := Nonempty.map (fun R : v.CanonicalLocalResidueDataK => R.toLocalResidueData)
    (HasCanonicalLocalResidueK.exists_data v)

instance (priority := 100) instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar
    [HasCanonicalLocalResidueKStar K F] : HasCanonicalLocalResidueK K F where
  exists_data v := Nonempty.intro (HasCanonicalLocalResidueKStar.dataKStar v)

section Chosen

namespace Place

variable (v : Place K F)

/-- Local residue attached to the selected data. -/
def localResidue [HasCanonicalLocalResidueKStar K F] : F →ₗ[K] v.ResidueField :=
  (HasCanonicalLocalResidueKStar.dataKStar v).toLocalResidueData.res

theorem localResidue_of_mem [HasCanonicalLocalResidueKStar K F] {f : F}
    (hf : f ∈ v.toValuationSubring) :
    v.localResidue f = 0 :=
  (HasCanonicalLocalResidueKStar.dataKStar v).res_of_mem f hf

theorem localResidue_simplePole [HasCanonicalLocalResidueKStar K F] (f : F)
    (hf : v.uniformizer * f ∈ v.toValuationSubring) :
    v.localResidue f = IsLocalRing.residue _ ⟨v.uniformizer * f, hf⟩ :=
  (HasCanonicalLocalResidueKStar.dataKStar v).toLocalResidueData.res_simplePole f hf

theorem localResidue_higherPoleMonomial [HasCanonicalLocalResidueKStar K F]
    (n : ℕ) (hn : 1 ≤ n) :
    v.localResidue (v.uniformizer ^ (n + 1))⁻¹ = 0 :=
  (HasCanonicalLocalResidueKStar.dataKStar v).res_higherPoleMonomial n hn

theorem localResidue_eq_zero_of_ord_nonneg [HasCanonicalLocalResidueKStar K F] {f : F}
    (hf : f = 0 ∨ 0 ≤ v.ord f) : v.localResidue f = 0 :=
  (HasCanonicalLocalResidueKStar.dataKStar v).res_eq_zero_of_ord_nonneg hf

theorem gate_localResidue_uniformizer_inv [HasCanonicalLocalResidueKStar K F] :
    v.localResidue v.uniformizer⁻¹ = 1 :=
  (HasCanonicalLocalResidueKStar.dataKStar v).toLocalResidueData.res_uniformizer_inv

end Place

variable [HasCanonicalLocalResidueKStar K F]

/-- Local contribution to the residue pairing. -/
def kaehlerResidueTerm (ω : Ω[F⁄K]) (α : Place K F → F) (v : Place K F) : K :=
  Algebra.trace K v.ResidueField (v.localResidue (α v * v.differentialCoeff ω))

theorem kaehlerResidueTerm_eq_zero_of_ord_nonneg {ω : Ω[F⁄K]} {α : Place K F → F}
    {v : Place K F} (h : α v * v.differentialCoeff ω = 0 ∨
      0 ≤ v.ord (α v * v.differentialCoeff ω)) :
    kaehlerResidueTerm ω α v = 0 :=
  (congrArg (Algebra.trace K v.ResidueField)
    (v.localResidue_eq_zero_of_ord_nonneg h)).trans (map_zero _)

end Chosen

section Single

local instance : DecidableEq (Place K F) := Classical.typeDecidableEq _

theorem single_mem_adeleBdd (v : Place K F) (g : F) (D : Divisor K F)
    (hg : v.adicValuation g ≤ WithZero.exp (D v)) :
    Pi.single v g ∈ adeleBdd D := by
  apply mem_adeleBdd.mpr
  intro w
  by_cases hw : w = v
  · subst w
    rw [Pi.single_eq_same]
    exact hg
  · simp only [Pi.single_eq_of_ne hw, map_zero, zero_le]

theorem single_mem_adeleSpace (v : Place K F) (g : F) :
    Pi.single v g ∈ adeleSpace K F := by
  apply adeleBdd_le_adeleSpace (D := Finsupp.single v (-v.ord g))
  apply single_mem_adeleBdd
  rw [Finsupp.single_eq_same]
  exact (v.valuation_bound_iff g (v.ord g)).mpr (.inr le_rfl)

/-- Adele supported at a single place. -/
def adeleSingle (v : Place K F) (g : F) : adeleSpace K F :=
  Subtype.mk _ (single_mem_adeleSpace v g)

@[simp]
theorem adeleSingle_coe (v : Place K F) (g : F) :
    (adeleSingle v g : Place K F → F) = Pi.single v g := rfl

end Single

/-- Trace of the local residue pairing in the base field. -/
def Place.kaehlerResidueTermK (v : Place K F) (R : v.CanonicalLocalResidueDataK)
    (ω : Ω[F⁄K]) (f : F) : K :=
  R.toLocalResidueData.pairing ω f

/-- Family of local contributions to the pairing. -/
def kaehlerResidueTermKFam (Rfam : ∀ v : Place K F, v.CanonicalLocalResidueDataK)
    (ω : Ω[F⁄K]) (α : Place K F → F) (v : Place K F) : K :=
  (Rfam v).toLocalResidueData.pairing ω (α v)

@[simp]
theorem kaehlerResidueTermKFam_apply (Rfam : ∀ v : Place K F, v.CanonicalLocalResidueDataK)
    (ω : Ω[F⁄K]) (α : Place K F → F) (v : Place K F) :
    kaehlerResidueTermKFam Rfam ω α v
      = Algebra.trace K v.ResidueField ((Rfam v).res (α v * v.differentialCoeff ω)) := rfl

theorem kaehlerResidueTermKFam_eq_zero_of_ord_nonneg
    (Rfam : ∀ v : Place K F, v.CanonicalLocalResidueDataK) {ω : Ω[F⁄K]}
    {α : Place K F → F} {v : Place K F}
    (h : α v * v.differentialCoeff ω = 0 ∨ 0 ≤ v.ord (α v * v.differentialCoeff ω)) :
    kaehlerResidueTermKFam Rfam ω α v = 0 :=
  (congrArg (Algebra.trace K v.ResidueField)
    ((Rfam v).res_eq_zero_of_ord_nonneg h)).trans (map_zero _)

section Support

variable [HasCanonicalDivisor (K := K) (F := F)] [∀ v : Place K F, v.DCoordGenerates]

/-- A term vanishes wherever the allowed pole order lies below the local
order of the differential. -/
theorem residue_vanish_of_bound (R : ∀ v : Place K F, v.CanonicalLocalResidueDataK)
    {ω : Ω[F⁄K]} (hω : ω ≠ 0) {D : Divisor K F} {α : Place K F → F}
    (hα : α ∈ adeleBdd D) (v : Place K F) (bound : D v ≤ canonicalDivisorOf hω v) :
    kaehlerResidueTermKFam R ω α v = 0 := by
  apply kaehlerResidueTermKFam_eq_zero_of_ord_nonneg
  have lower := (v.valuation_bound_iff (α v) (-(D v))).mp (by rw [neg_neg]; exact hα v)
  rcases eq_or_ne (α v) 0 with z | nz
  · exact .inl (by rw [z, zero_mul])
  have order : -(v.ord (v.differentialCoeff ω)) ≤ v.ord (α v) :=
    (neg_le_neg bound).trans (lower.resolve_left nz)
  exact .inr (by rw [v.ord_mul nz (v.differentialCoeff_ne_zero hω)]; omega)

theorem kaehlerResidueTermKFam_eq_zero_of_adeleBdd_canonical
    (Rfam : ∀ v : Place K F, v.CanonicalLocalResidueDataK) {ω : Ω[F⁄K]} (hω : ω ≠ 0)
    {α : Place K F → F} (hα : α ∈ adeleBdd (canonicalDivisorOf hω)) (v : Place K F) :
    kaehlerResidueTermKFam Rfam ω α v = 0 :=
  residue_vanish_of_bound Rfam hω hα v le_rfl

theorem kaehlerResidueTermKFam_support_subset
    (Rfam : ∀ v : Place K F, v.CanonicalLocalResidueDataK) {ω : Ω[F⁄K]} (hω : ω ≠ 0)
    {D : Divisor K F} {α : Place K F → F} (hα : α ∈ adeleBdd D) :
    Function.support (kaehlerResidueTermKFam Rfam ω α)
      ⊆ ↑(D - canonicalDivisorOf hω).support := by
  intro v nz
  exact Finsupp.mem_support_iff.mpr (fun eq => nz (residue_vanish_of_bound Rfam hω hα v
    (sub_eq_zero.mp ((sub_apply _ _ v).symm.trans eq)).le))

theorem kaehlerResidueTermKFam_support_finite
    (Rfam : ∀ v : Place K F, v.CanonicalLocalResidueDataK) {ω : Ω[F⁄K]} (hω : ω ≠ 0)
    {D : Divisor K F} {α : Place K F → F} (hα : α ∈ adeleBdd D) :
    (Function.support (kaehlerResidueTermKFam Rfam ω α)).Finite :=
  (D - canonicalDivisorOf hω).support.finite_toSet.subset
    (kaehlerResidueTermKFam_support_subset Rfam hω hα)

theorem kaehlerResidueTermKFam_support_finite_of_adeleSpace
    (Rfam : ∀ v : Place K F, v.CanonicalLocalResidueDataK) {ω : Ω[F⁄K]} (hω : ω ≠ 0)
    {α : Place K F → F} (hα : α ∈ adeleSpace K F) :
    (Function.support (kaehlerResidueTermKFam Rfam ω α)).Finite :=
  (mem_adeleSpace_iff.mp hα).elim fun _ hd => kaehlerResidueTermKFam_support_finite Rfam hω hd

/-- Sum a pointwise finite family. -/
def sumPointwiseFinite {ι M : Type*} [AddCommGroup M] [Module K M]
    (L : ι → M →ₗ[K] K) (finite : ∀ m : M, (Function.support fun i => L i m).Finite) :
    M →ₗ[K] K where
  toFun m := ∑ᶠ i, L i m
  map_add' x y := by
    simp only [map_add]
    exact finsum_add_distrib (finite x) (finite y)
  map_smul' a x := by
    simp only [map_smul, RingHom.id_apply, smul_finsum]

/-- Weil functional associated to a differential. -/
def weilOfKaehlerK (Rfam : ∀ v : Place K F, v.CanonicalLocalResidueDataK)
    {ω : Ω[F⁄K]} (hω : ω ≠ 0) : Module.Dual K (adeleSpace K F) :=
  sumPointwiseFinite (fun v => ((Rfam v).toLocalResidueData.pairing ω).comp
    ((LinearMap.proj v : (Place K F → F) →ₗ[K] F).comp (adeleSpace K F).subtype))
    (fun α => kaehlerResidueTermKFam_support_finite_of_adeleSpace Rfam hω α.property)

theorem weilOfKaehlerK_apply (Rfam : ∀ v : Place K F, v.CanonicalLocalResidueDataK)
    {ω : Ω[F⁄K]} (hω : ω ≠ 0) (α : adeleSpace K F) :
    weilOfKaehlerK Rfam hω α
      = ∑ᶠ v, kaehlerResidueTermKFam Rfam ω (α : Place K F → F) v := rfl

theorem weilOfKaehlerK_vanish_adeleBdd_canonical
    (Rfam : ∀ v : Place K F, v.CanonicalLocalResidueDataK) {ω : Ω[F⁄K]} (hω : ω ≠ 0)
    {α : adeleSpace K F} (hα : (α : Place K F → F) ∈ adeleBdd (canonicalDivisorOf hω)) :
    weilOfKaehlerK Rfam hω α = 0 := by
  rw [weilOfKaehlerK_apply]
  exact finsum_eq_zero_of_forall_eq_zero fun v =>
    residue_vanish_of_bound Rfam hω hα v le_rfl

variable (K F)

/-- Global reciprocity for every normalized residue family. -/
def ResidueTheoremK : Prop :=
  ∀ (R : ∀ v : Place K F, v.CanonicalLocalResidueDataK) [HasPrincipalDivisors K F]
    {ω : Ω[F⁄K]} (nonzero : ω ≠ 0) (x : F),
    weilOfKaehlerK R nonzero (Subtype.mk (diagonalHom K F x) (diagonal_mem_adeleSpace x)) = 0

end Support

end AlgebraicCurve

end
