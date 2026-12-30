/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences

/-! # Transport of sections on a two-set cover -/

@[expose] public noncomputable section

namespace AlgebraicCurve

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

/-- A single linear operation respecting both local bounds and the overlap. -/
structure CechTransfer (S T : Set (Place K F)) (U V : Set (Place K F')) where
  /-- The underlying linear map. -/
  map : F →ₗ[K] F'
  /-- Preservation of the first local bound. -/
  left : ∀ {x}, x ∈ lSpaceOn S (0 : Divisor K F) → map x ∈ lSpaceOn U (0 : Divisor K F')
  /-- Preservation of the second local bound. -/
  right : ∀ {x}, x ∈ lSpaceOn T (0 : Divisor K F) → map x ∈ lSpaceOn V (0 : Divisor K F')
  /-- Preservation of the bound on the overlap. -/
  both : ∀ {x}, x ∈ lSpaceOn (S ∩ T) (0 : Divisor K F) →
    map x ∈ lSpaceOn (U ∩ V) (0 : Divisor K F')

namespace CechTransfer

variable {S T : Set (Place K F)} {U V : Set (Place K F')} (L : CechTransfer S T U V)

/-- Restriction of the transfer to the overlap. -/
def overlap : lSpaceOn (S ∩ T) (0 : Divisor K F) →ₗ[K] lSpaceOn (U ∩ V) (0 : Divisor K F') :=
  L.map.restrict fun _ => L.both

theorem preserves :
    LinearMap.range (cechDiff S T (0 : Divisor K F)) ≤
      (LinearMap.range (cechDiff U V (0 : Divisor K F'))).comap L.overlap := by
  rintro _ ⟨x, rfl⟩
  refine ⟨(⟨_, L.left x.1.property⟩, ⟨_, L.right x.2.property⟩), Subtype.ext ?_⟩
  change _ = L.map (cechDiff S T (0 : Divisor K F) x)
  rw [coe_cechDiff_apply, coe_cechDiff_apply, map_sub]

/-- The induced map on first Čech cohomology. -/
def induced : cechH1 S T (0 : Divisor K F) →ₗ[K] cechH1 U V (0 : Divisor K F') :=
  Submodule.mapQ _ _ L.overlap L.preserves

theorem leftInverse (M : CechTransfer U V S T) (h : Function.LeftInverse M.map L.map) :
    Function.LeftInverse M.induced L.induced := by
  intro z
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  exact congrArg Submodule.Quotient.mk (show M.overlap (L.overlap f) = f from Subtype.ext (h f.val))

end CechTransfer

theorem preimage_restrictAlong_union_eq_univ (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    {S₀ S₁ : Set (Place K F)} (hcover : S₀ ∪ S₁ = Set.univ) :
    (Place.restrictAlong φ hφ) ⁻¹' S₀ ∪ (Place.restrictAlong φ hφ) ⁻¹' S₁ = Set.univ :=
  congrArg (fun U => Place.restrictAlong φ hφ ⁻¹' U) hcover

theorem Place.zero_le_ord_of_mem_toValuationSubring (v : Place K F) {f : F} (hf : f ∈
    v.toValuationSubring) :
    0 ≤ v.ord f :=
  v.ord_nonneg_of_mem hf

theorem Place.mem_lSpaceOn_zero_iff_forall_mem {S : Set (Place K F)} {f : F} :
    f ∈ lSpaceOn S (0 : Divisor K F) ↔ ∀ v ∈ S, f ∈ v.toValuationSubring := by
  change (∀ v ∈ S, v.adicValuation f ≤ WithZero.exp (0 : ℤ)) ↔ _
  rw [WithZero.exp_zero]
  exact forall₂_congr fun v _ => v.mem_iff_adicValuation_le_one.symm

theorem map_mem_lSpaceOn_preimage (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    {S : Set (Place K F)} {f : F} (hf : f ∈ lSpaceOn S (0 : Divisor K F)) :
    φ f ∈ lSpaceOn ((Place.restrictAlong φ hφ) ⁻¹' S) (0 : Divisor K F') :=
  Place.mem_lSpaceOn_zero_iff_forall_mem.mpr fun w hw =>
    (Place.mem_lSpaceOn_zero_iff_forall_mem.mp hf) (w.restrictAlong φ hφ) hw

/-- Transfer by pullback. -/
def CechTransfer.pull (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (S T : Set (Place K F)) :
    CechTransfer S T (Place.restrictAlong φ hφ ⁻¹' S) (Place.restrictAlong φ hφ ⁻¹' T) where
  map := φ.toLinearMap
  left := map_mem_lSpaceOn_preimage φ hφ
  right := map_mem_lSpaceOn_preimage φ hφ
  both := map_mem_lSpaceOn_preimage φ hφ (S := S ∩ T)

/-- Pullback on first Čech cohomology. -/
def lSpaceOnZero.pullbackAlong (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (S₀ S₁ : Set (Place
    K F)) :
    ↥(lSpaceOn (S₀ ∩ S₁) (0 : Divisor K F)) →ₗ[K]
      ↥(lSpaceOn ((Place.restrictAlong φ hφ) ⁻¹' S₀ ∩ (Place.restrictAlong φ hφ) ⁻¹' S₁) (0 :
        Divisor K F')) :=
  (CechTransfer.pull φ hφ S₀ S₁).overlap

@[simp] theorem lSpaceOnZero.coe_pullbackAlong_apply (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (S₀ S₁ : Set (Place K F)) (f : ↥(lSpaceOn (S₀ ∩ S₁) (0 : Divisor K F))) :
    (lSpaceOnZero.pullbackAlong φ hφ S₀ S₁ f : F') = φ (f : F) := rfl

theorem range_cechDiff_le_comap_pullbackAlong (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (S₀ S₁ : Set (Place K F)) :
    LinearMap.range (cechDiff S₀ S₁ (0 : Divisor K F))
      ≤ (LinearMap.range (cechDiff ((Place.restrictAlong φ hφ) ⁻¹' S₀) ((Place.restrictAlong φ hφ)
        ⁻¹' S₁)
          (0 : Divisor K F'))).comap (lSpaceOnZero.pullbackAlong φ hφ S₀ S₁) :=
  (CechTransfer.pull φ hφ S₀ S₁).preserves

/-- Cohomological pullback along a field map. -/
def cechH1.pullbackAlong (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (S₀ S₁ : Set (Place K F)) :
    cechH1 S₀ S₁ (0 : Divisor K F) →ₗ[K]
      cechH1 ((Place.restrictAlong φ hφ) ⁻¹' S₀) ((Place.restrictAlong φ hφ) ⁻¹' S₁) (0 : Divisor
        K F') :=
  (CechTransfer.pull φ hφ S₀ S₁).induced

@[simp] theorem cechH1.pullbackAlong_mk (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (S₀ S₁ : Set (Place K F)) (f : ↥(lSpaceOn (S₀ ∩ S₁) (0 : Divisor K F))) :
    cechH1.pullbackAlong φ hφ S₀ S₁ (Submodule.Quotient.mk f)
      = Submodule.Quotient.mk (lSpaceOnZero.pullbackAlong φ hφ S₀ S₁ f) := rfl

/-- The trace on rational functions. -/
def traceFunAlong (φ : F →ₐ[K] F') : F' →ₗ[K] F :=
  let _ := algebraAlong φ
  let _ := isScalarTower_along φ
  LinearMap.restrictScalars K (Algebra.trace F F')

theorem traceFunAlong_apply (φ : F →ₐ[K] F') (x : F') :
    traceFunAlong φ x = (let _ := algebraAlong φ; Algebra.trace F F' x) := rfl

/-- Integrality of the trace on local sections. -/
def TraceIntegralAlong (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) : Prop :=
  ∀ v x, (∀ w : Place K F', w.restrictAlong φ hφ = v → x ∈ w.toValuationSubring) →
    traceFunAlong φ x ∈ v.toValuationSubring

theorem traceFunAlong_mem_lSpaceOn {φ : F →ₐ[K] F'} {hφ : φ.toRingHom.IsIntegral}
    (htr : TraceIntegralAlong φ hφ) {S : Set (Place K F)} {f' : F'}
    (hf' : f' ∈ lSpaceOn ((Place.restrictAlong φ hφ) ⁻¹' S) (0 : Divisor K F')) :
    traceFunAlong φ f' ∈ lSpaceOn S (0 : Divisor K F) :=
  Place.mem_lSpaceOn_zero_iff_forall_mem.mpr fun v hv =>
    htr v f' fun w hw => Place.mem_lSpaceOn_zero_iff_forall_mem.mp hf' w
      (show w.restrictAlong φ hφ ∈ S from hw.symm ▸ hv)

/-- Transfer by trace. -/
def CechTransfer.trace (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (htr : TraceIntegralAlong φ hφ) (S T : Set (Place K F)) :
    CechTransfer (Place.restrictAlong φ hφ ⁻¹' S) (Place.restrictAlong φ hφ ⁻¹' T) S T where
  map := traceFunAlong φ
  left := traceFunAlong_mem_lSpaceOn htr
  right := traceFunAlong_mem_lSpaceOn htr
  both := traceFunAlong_mem_lSpaceOn htr (S := S ∩ T)

/-- Trace on first Čech cohomology. -/
def lSpaceOnZero.traceAlong (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (htr : TraceIntegralAlong φ hφ) (S₀ S₁ : Set (Place K F)) :
    ↥(lSpaceOn ((Place.restrictAlong φ hφ) ⁻¹' S₀ ∩ (Place.restrictAlong φ hφ) ⁻¹' S₁) (0 :
      Divisor K F'))
      →ₗ[K] ↥(lSpaceOn (S₀ ∩ S₁) (0 : Divisor K F)) :=
  (CechTransfer.trace φ hφ htr S₀ S₁).overlap

@[simp] theorem lSpaceOnZero.coe_traceAlong_apply (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (htr : TraceIntegralAlong φ hφ) (S₀ S₁ : Set (Place K F))
    (f' : ↥(lSpaceOn ((Place.restrictAlong φ hφ) ⁻¹' S₀ ∩ (Place.restrictAlong φ hφ) ⁻¹' S₁) (0 :
      Divisor K F'))) :
    (lSpaceOnZero.traceAlong φ hφ htr S₀ S₁ f' : F) = traceFunAlong φ (f' : F') := rfl

theorem range_cechDiff_le_comap_traceAlong (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (htr : TraceIntegralAlong φ hφ) (S₀ S₁ : Set (Place K F)) :
    LinearMap.range (cechDiff ((Place.restrictAlong φ hφ) ⁻¹' S₀) ((Place.restrictAlong φ hφ) ⁻¹'
      S₁)
        (0 : Divisor K F'))
      ≤ (LinearMap.range (cechDiff S₀ S₁ (0 : Divisor K F))).comap (lSpaceOnZero.traceAlong φ hφ
        htr S₀ S₁) :=
  (CechTransfer.trace φ hφ htr S₀ S₁).preserves

/-- Cohomological trace along a field map. -/
def cechH1.traceAlong (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (htr : TraceIntegralAlong φ hφ)
    (S₀ S₁ : Set (Place K F)) :
    cechH1 ((Place.restrictAlong φ hφ) ⁻¹' S₀) ((Place.restrictAlong φ hφ) ⁻¹' S₁) (0 : Divisor K
      F')
      →ₗ[K] cechH1 S₀ S₁ (0 : Divisor K F) :=
  (CechTransfer.trace φ hφ htr S₀ S₁).induced

@[simp] theorem cechH1.traceAlong_mk (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (htr : TraceIntegralAlong φ hφ) (S₀ S₁ : Set (Place K F))
    (f' : ↥(lSpaceOn ((Place.restrictAlong φ hφ) ⁻¹' S₀ ∩ (Place.restrictAlong φ hφ) ⁻¹' S₁) (0 :
      Divisor K F'))) :
    cechH1.traceAlong φ hφ htr S₀ S₁ (Submodule.Quotient.mk f')
      = Submodule.Quotient.mk (lSpaceOnZero.traceAlong φ hφ htr S₀ S₁ f') := rfl

end AlgebraicCurve
