/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Set
public import Nyll.SchemeTheory.RingTheory.Coalgebras
public import Nyll.SchemeTheory.RingTheory.Flat.Descent
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.Basic
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.Flatness
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.InducedStructure
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.Kernels
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.Quotients
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.Reducedness
public import Nyll.SchemeTheory.LocalGeometry.Points
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.RingTheory.RingHom.Flat
import StacksFrontier.RingTheory.Flat.GenericFlatness
public import StacksFrontier.RingTheory.HopfAlgebra.FinitelyGeneratedHopfSubalgebra

/-!
# Faithful flatness over stable Hopf subalgebras

Subalgebras stable under comultiplication and the antipode inherit a Hopf algebra structure.
Finite-dimensional subcoalgebras give finitely generated stable subalgebras, and descent
reduces faithful flatness to the reduced case over an algebraically closed field.
-/

@[expose] public section

namespace SchemeTheory.HopfSubalgebras.ReducedCase

open scoped TensorProduct

universe u v w

namespace Translations

open HopfAlgebra.Translation WithConv

/-- On a nonempty principal open of the reduced base the algebra is already flat. -/
private theorem flat_chart (A B : Type v) [CommRing A] [IsReduced A] [Nontrivial A]
    [CommRing B] [Algebra A B] [Algebra.FiniteType A B] :
    ∃ a : A, a ≠ 0 ∧ Module.Flat A (Localization.Away (algebraMap A B a)) := by
  obtain ⟨p, hp⟩ :=
    (Algebra.dense_iUnion_basicOpen_isFinitePresentationFreeAway (R := A) (S := B)
      (M := B)).nonempty
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hp
  obtain ⟨free, outside⟩ := Set.mem_iUnion.mp ha
  have avoidance : a ∉ p.asIdeal := outside
  refine ⟨a, fun h => avoidance (h.symm ▸ p.asIdeal.zero_mem), ?_⟩
  let C := Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers a))
  have : Module.Free (Localization.Away a) C := free.2.2.1
  have flat := Module.Flat.trans A (Localization.Away a) C
  unfold C at flat
  rw [Algebra.algebraMapSubmonoid_powers] at flat
  exact flat

private theorem move_chart {A B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (σ : A ≃+* A) (e : B ≃+* B)
    (square : ∀ x, e (algebraMap A B x) = algebraMap A B (σ x))
    (b : B) (flat : Module.Flat A (Localization.Away b)) :
    ((algebraMap B (Localization.Away (e b))).comp (algebraMap A B)).Flat := by
  let u := IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers b)
    (T := Submonoid.powers (e b)) (Localization.Away b)
    (Localization.Away (e b)) e (Submonoid.map_powers e.toMonoidHom b)
  have fact : (algebraMap B (Localization.Away (e b))).comp (algebraMap A B) =
      u.toRingHom.comp ((algebraMap A (Localization.Away b)).comp σ.symm.toRingHom) := by
    apply RingHom.ext
    intro x
    change algebraMap B _ (algebraMap A B x) =
      u (algebraMap A (Localization.Away b) (σ.symm x))
    unfold u
    erw [IsScalarTower.algebraMap_apply A B (Localization.Away b),
      IsLocalization.ringEquivOfRingEquiv_eq, square, RingEquiv.apply_symm_apply]
  rw [fact]
  exact RingHom.Flat.respectsIso.1 _ u
    (RingHom.Flat.respectsIso.2 _ σ.symm (RingHom.flat_algebraMap_iff.mpr flat))

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

theorem exists_algHom_ker_eq [IsAlgClosed k] [Algebra.FiniteType k H]
    (M : Ideal H) [M.IsMaximal] : ∃ x : H →ₐ[k] k, RingHom.ker x.toRingHom = M := by
  let : Field (H ⧸ M) := Ideal.Quotient.field M
  obtain ⟨x⟩ :=
    AbelianVarieties.NOSProofs.HopfFaithfulFlatness.SpectrumSurjectivity.exists_algHom_of_finiteType
      (k := k) (A := H ⧸ M)
  refine ⟨x.comp (Ideal.Quotient.mkₐ k M), ?_⟩
  ext a
  change x (Ideal.Quotient.mk M a) = 0 ↔ a ∈ M
  rw [map_eq_zero_iff x x.injective, Ideal.Quotient.eq_zero_iff_mem]

private theorem orbit_spans [IsAlgClosed k] [Algebra.FiniteType k H] (b : H)
    (hb : ¬ IsNilpotent b) :
    Ideal.span (Set.range (fun g : WithConv (H →ₐ[k] k) => equivalence g b)) = ⊤ := by
  have jac : IsJacobsonRing H := isJacobsonRing_of_finiteType (A := k)
  have hrad := jac.out (Ideal.radical_isRadical (⊥ : Ideal H))
  obtain ⟨M, ⟨_, hM⟩, havoid⟩ := Ideal.eq_jacobson_iff_notMem.mp hrad b
    (fun h => hb (mem_nilradical.mp h))
  obtain ⟨y, hy⟩ := exists_algHom_ker_eq (k := k) M
  by_contra h
  obtain ⟨N, hN, hle⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨x, hx⟩ := exists_algHom_ker_eq (k := k) N
  let g := toConv y * (toConv x)⁻¹
  have eval : x.comp (shift g) = y := by
    have hg : g * toConv x = toConv y := by
      unfold g
      rw [mul_assoc, inv_mul_cancel, mul_one]
    rw [specialize, hg, ofConv_toConv]
  apply havoid
  rw [← hy, RingHom.mem_ker, ← eval]
  change equivalence g b ∈ RingHom.ker x.toRingHom
  rw [hx]
  exact hle (Ideal.subset_span ⟨g, rfl⟩)

end Translations

open Translations HopfAlgebra.Translation WithConv in
theorem _root_.HopfAlgebra.faithfullyFlat_subalgebra_of_isReduced_of_fg_of_isAlgClosed
    {k : Type u} [Field k] [IsAlgClosed k] {H : Type v} [CommRing H] [HopfAlgebra k H]
      [Algebra.FiniteType k H]
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K)
    (hfg : K.FG) [IsReduced ↥K] :
    Module.FaithfullyFlat ↥K H := by
  have : Nontrivial H := Bialgebra.nontrivial k
  have : Algebra.FiniteType k K := (Subalgebra.fg_iff_finiteType K).mp hfg
  have : Algebra.FiniteType K H := Algebra.FiniteType.of_restrictScalars_finiteType k K H
  have stable : ∀ b ∈ K, Coalgebra.comul (R := k) b ∈
      (Algebra.TensorProduct.map K.val K.val).range :=
    fun b hb => (SchemeTheory.HopfSubalgebras.FiniteGeneration.tensorRange_iff K _).mpr (hΔ b hb)
  let _ := K.hopfAlgebraOfComulMem stable hS
  obtain ⟨a, ha, hf⟩ := flat_chart K H
  have hn : ¬ IsNilpotent (a : H) := by
    rintro ⟨n, h⟩
    exact ha (IsReduced.eq_zero a ⟨n, Subtype.ext h⟩)
  have keep (g : WithConv (H →ₐ[k] k)) (x : H) (hx : x ∈ K) : equivalence g x ∈ K := by
    have mem := (HopfAlgebra.bijective_translate_and_map_mem_and_exists_comp_translate_eq
      (fun y : H →ₐ[k] k => shift (toConv y)) apply_shift).2.1 K hΔ g.ofConv x hx
    exact mem
  have : Module.Flat K H := by
    apply RingHom.flat_algebraMap_iff.mp
    refine RingHom.Flat.ofLocalizationSpanTarget _ _ (orbit_spans (k := k) a.val hn) ?_
    rintro ⟨_, g, rfl⟩
    let e := equivalence g
    let σ : K ≃+* K :=
      { toFun := fun x => ⟨e x, keep g x x.property⟩
        invFun := fun x => ⟨e.symm x, keep g⁻¹ x x.property⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x)
        right_inv := fun x => Subtype.ext (e.apply_symm_apply x)
        map_add' := fun x y => Subtype.ext (map_add e x.val y.val)
        map_mul' := fun x y => Subtype.ext (map_mul e x.val y.val) }
    exact move_chart σ e.toRingEquiv (fun _ => rfl) a.val hf
  exact HopfAlgebra.faithfullyFlat_of_flat_of_injective_of_isAlgClosed K H Subtype.val_injective
    (fun x => (K.map_comulOfMem stable x).symm) (fun _ => rfl)

end SchemeTheory.HopfSubalgebras.ReducedCase

namespace SchemeTheory.HopfSubalgebras.FiniteGeneration

open scoped TensorProduct

universe u v

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

namespace TensorSpans

/-- Pure tensors of two specified subspaces, closed under linear combinations. -/
def spanTmul (A B : Submodule k H) : Submodule k (H ⊗[k] H) :=
  Submodule.span k {t : H ⊗[k] H | ∃ a ∈ A, ∃ b ∈ B, t = a ⊗ₜ[k] b}

theorem spanTmul_mono {A A' B B' : Submodule k H} (hA : A ≤ A') (hB : B ≤ B') : spanTmul A B ≤
    spanTmul A' B' :=
  by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact Submodule.subset_span ⟨a, hA ha, b, hB hb, rfl⟩

theorem tmul_mem_spanTmul {A B : Submodule k H} {a b : H} (ha : a ∈ A) (hb : b ∈ B) : a ⊗ₜ[k] b ∈
    spanTmul A B :=
  Submodule.subset_span ⟨_, ha, _, hb, rfl⟩

theorem map_comm_mem_spanTmul (A B : Submodule k H) (t : H ⊗[k] H) (ht : t ∈ spanTmul A B) :
    TensorProduct.comm k H H (TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k) t)
      ∈ spanTmul (B.map (HopfAlgebra.antipode k (A := H))) (A.map (HopfAlgebra.antipode k (A :=
        H))) := by
  let S := HopfAlgebra.antipode k (A := H)
  let F := (TensorProduct.comm k H H).toLinearMap.comp (TensorProduct.map S S)
  have into : spanTmul A B ≤ (spanTmul (B.map S) (A.map S)).comap F := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change S b ⊗ₜ[k] S a ∈ spanTmul (B.map S) (A.map S)
    exact tmul_mem_spanTmul (Submodule.mem_map_of_mem hb) (Submodule.mem_map_of_mem ha)
  exact into ht

theorem mul_mem_spanTmul (A : Subalgebra k H) {x y : H ⊗[k] H}
    (hx : x ∈ spanTmul A.toSubmodule A.toSubmodule) (hy : y ∈ spanTmul A.toSubmodule
      A.toSubmodule) :
    x * y ∈ spanTmul A.toSubmodule A.toSubmodule :=
  (tensorRange_iff A _).mp
    ((Algebra.TensorProduct.map A.val A.val).range.mul_mem
      ((tensorRange_iff A _).mpr hx) ((tensorRange_iff A _).mpr hy))

end TensorSpans

/-- Pass from a finite family of Stacks witnesses to a single finite type subalgebra. -/
theorem finiteJoin {ι : Type*} [Finite ι] (B : ι → Subalgebra k H) (h : ∀ i, (B i).FG) :
    (⨆ i, B i).FG := by
  classical
  let := Fintype.ofFinite ι
  rw [← Finset.sup_univ_eq_iSup]
  suffices ∀ s : Finset ι, (s.sup B).FG from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact Subalgebra.fg_bot
  | @insert i s hi ih =>
    rw [Finset.sup_insert]
    exact (h i).sup ih

theorem _root_.HopfAlgebra.exists_fg_subalgebra_comul_mem_antipode_mem_of_finset_subset
    {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K)
    (s : Finset H) (hs : (↑s : Set H) ⊆ K) :
    ∃ K₀ : Subalgebra k H, K₀ ≤ K ∧ K₀.FG ∧ (↑s : Set H) ⊆ K₀ ∧
      (∀ x ∈ K₀, Coalgebra.comul (R := k) x ∈
        Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K₀, ∃ b ∈ K₀, t = a ⊗ₜ[k] b}) ∧
      (∀ x ∈ K₀, HopfAlgebra.antipode k x ∈ K₀) := by
  classical
  have stable : ∀ b ∈ K, Coalgebra.comul (R := k) b ∈
      (Algebra.TensorProduct.map K.val K.val).range :=
    fun b hb => (tensorRange_iff K _).mpr (hΔ b hb)
  let _ := K.hopfAlgebraOfComulMem stable hS
  let point (i : ↥s) : K := ⟨i.val, hs i.property⟩
  choose B fg mem delta antipode using
    (fun i : ↥s => HopfAlgebra.exists_fg_hopfSubalgebra_mem (k := k) (point i))
  let C := ⨆ i, B i
  let D := C.map K.val
  have incl (i : ↥s) : B i ≤ C := le_iSup B i
  have inside (i : ↥s) (x : B i) : (x.val : H) ∈ D :=
    ⟨x.val, incl i x.property, rfl⟩
  refine ⟨D, ?_, Subalgebra.FG.map K.val (finiteJoin B fg), ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · intro x hx
    exact ⟨point ⟨x, hx⟩, incl ⟨x, hx⟩ (mem ⟨x, hx⟩), rfl⟩
  · let F := (Bialgebra.comulAlgHom k H).comp K.val
    let E := (Algebra.TensorProduct.map D.val D.val).range
    have h : C ≤ E.comap F := by
      refine iSup_le fun i b hb => ?_
      change Coalgebra.comul (R := k) (b : H) ∈ E
      rw [← K.map_comulOfMem stable b]
      obtain ⟨w, hw⟩ := delta i b hb
      change Algebra.TensorProduct.map (B i).val (B i).val w = K.comulOfMem stable b at hw
      rw [← hw]
      clear hw
      induction w using TensorProduct.inductionOn with
      | tmul x y =>
        exact ⟨(⟨x.val, inside i x⟩ : D) ⊗ₜ[k] (⟨y.val, inside i y⟩ : D), rfl⟩
      | add x y hx hy => rw [map_add, map_add]; exact E.add_mem hx hy
    rintro _ ⟨x, hx, rfl⟩
    exact (tensorRange_iff D _).mp (h hx)
  · have h : C ≤ C.comap (HopfAlgebra.antipodeAlgHom k K) :=
      iSup_le fun i b hb => incl i (antipode i b hb)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨HopfAlgebra.antipode k x, h hx, rfl⟩

end SchemeTheory.HopfSubalgebras.FiniteGeneration

namespace SchemeTheory.HopfSubalgebras.PerfectFieldCase

open scoped TensorProduct

universe u v

open AbelianVarieties.NOSProofs.BaseChangeFlatDescent.S17Ta in
/-- Descent over an intermediate algebra, using the second projection of the
tensor square as the faithfully flat cover. -/
private theorem descend_square (R A B : Type v) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Module.FaithfullyFlat R B]
    (h : (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A B)
      (AlgHom.id R B)).toRingHom.FaithfullyFlat) : Module.FaithfullyFlat A B := by
  let S := A ⊗[R] B
  have : Module.FaithfullyFlat S (S ⊗[A] B) := (tensor_extension_iff R A B B).mp h
  exact faithfullyFlat_of_faithfullyFlat_baseChange A S B

/-- If all powers of a fixed positive degree are scalars, the kernel of a
rational point is nilpotent. -/
private theorem nilpotent_point {k : Type u} {D : Type v} [Field k] [CommRing D] [Algebra k D]
    [Algebra.FiniteType k D] (χ : D →ₐ[k] k) {q : ℕ} (hq : q ≠ 0)
    (scalars : ∀ y : D, ∃ c : k, y ^ q = algebraMap k D c) :
    IsNilpotent (RingHom.ker χ.toRingHom) := by
  have : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing k D
  apply (Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian _)).mpr
  intro y hy
  obtain ⟨c, hc⟩ := scalars y
  have hz : χ y = 0 := hy
  have eq := congrArg χ hc
  rw [map_pow, hz, zero_pow hq, χ.commutes, Algebra.algebraMap_self_apply] at eq
  exact mem_nilradical.mpr ⟨q, by rw [hc, ← eq, map_zero]⟩

theorem _root_.HopfAlgebra.faithfullyFlat_subalgebra_of_forall_isReduced_of_perfectField
    {k : Type u} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {H : Type v} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (hred : ∀ K' : Subalgebra k H,
      (∀ x ∈ K', Coalgebra.comul (R := k) x ∈
        Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K', ∃ b ∈ K', t = a ⊗ₜ[k] b}) →
      (∀ x ∈ K', HopfAlgebra.antipode k x ∈ K') → K'.FG → IsReduced ↥K' →
      Module.FaithfullyFlat ↥K' H)
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K) (hfg : K.FG) :
    Module.FaithfullyFlat ↥K H := by
  obtain ⟨r, D, sub, fg, red, image, delta, antipode⟩ :=
    HopfAlgebra.exists_subalgebra_pow_char_pow_isReduced p K hΔ hS hfg
  have : Module.FaithfullyFlat D H := hred D delta antipode fg red
  let : Algebra D K := (Subalgebra.inclusion sub).toAlgebra
  have : IsScalarTower D K H := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨B, _, _, g, surj, ker, _, _, stable⟩ :=
    HopfAlgebra.exists_hopfAlgebra_surjective_ker_eq_span_of_comul_mem_span_of_antipode_mem
      D delta antipode
  let f : H →ₐ[k] B := g
  have : Algebra.FiniteType k (K.map f) := (Subalgebra.fg_iff_finiteType _).mp (hfg.map f)
  have scalar (z : H) (hz : z ∈ D) :
      f z = algebraMap k B (Bialgebra.counitAlgHom k H z) := by
    let ε := Bialgebra.counitAlgHom k H
    have h : z - algebraMap k H (ε z) ∈ RingHom.ker (g : H →+* B) := by
      rw [ker]
      refine Ideal.subset_span ⟨D.sub_mem hz (D.algebraMap_mem _), ?_⟩
      change ε (z - algebraMap k H (ε z)) = 0
      rw [map_sub, ε.commutes, Algebra.algebraMap_self_apply, sub_self]
    change f (z - algebraMap k H (ε z)) = 0 at h
    rw [map_sub, f.commutes, sub_eq_zero] at h
    exact h
  obtain ⟨d, s⟩ := stable K hΔ hS
  have : Module.Free (K.map f) B := by
    apply HopfAlgebra.free_subalgebra_of_isNilpotent_ker_counit (K.map f) d s
    apply nilpotent_point _ (pow_ne_zero r (Fact.out : p.Prime).ne_zero)
    intro y
    obtain ⟨x, hx, hy⟩ := Subalgebra.mem_map.mp y.property
    refine ⟨Bialgebra.counitAlgHom k H (x ^ p ^ r), Subtype.ext ?_⟩
    change (y.val ^ p ^ r) = algebraMap k B (Bialgebra.counitAlgHom k H (x ^ p ^ r))
    rw [← hy, ← map_pow]
    apply scalar
    change x ^ p ^ r ∈ (D : Set H)
    rw [image]
    exact ⟨x, hx, rfl⟩
  exact descend_square D K H
    (HopfAlgebra.faithfullyFlat_map_toAlgHom_tensor_of_free_map_of_ker_eq_span
      D K delta hΔ B f surj ker)

end SchemeTheory.HopfSubalgebras.PerfectFieldCase

namespace SchemeTheory.HopfSubalgebras.FaithfulFlatness

open scoped TensorProduct

universe u v w

namespace Descent

/-- Stability under comultiplication, expressed in the ambient tensor square. -/
abbrev ΔStable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]
    (K : Subalgebra k H) : Prop :=
  ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
    Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b}

/-- Stability under the antipode. -/
abbrev SStable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]
    (K : Subalgebra k H) : Prop :=
  ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

/-- The finite type stable subalgebras are cofinal even among the finite type
subalgebras with no stability condition. -/
private theorem pass_to_union (K : Subalgebra k H) (hΔ : ΔStable K) (hS : SStable K)
    (finite : ∀ B : Subalgebra k H, B.FG → ΔStable B → SStable B → Module.FaithfullyFlat B H) :
    Module.FaithfullyFlat K H := by
  classical
  let pieces := {B : Subalgebra k H // B.FG ∧ B ≤ K ∧ ΔStable B ∧ SStable B}
  have extend (A : Subalgebra k H) (ha : A.FG) (hle : A ≤ K) :
      ∃ B : pieces, A ≤ B.val := by
    obtain ⟨s, rfl⟩ := ha
    obtain ⟨B, sub, fg, cover, delta, antipode⟩ :=
      HopfAlgebra.exists_fg_subalgebra_comul_mem_antipode_mem_of_finset_subset K hΔ hS s
        (fun _ hx => hle (Algebra.subset_adjoin hx))
    exact ⟨⟨B, fg, sub, delta, antipode⟩, Algebra.adjoin_le cover⟩
  have : Nonempty pieces := ⟨(extend ⊥ Subalgebra.fg_bot bot_le).choose⟩
  refine Subalgebra.faithfullyFlat_of_directed_of_forall_faithfullyFlat K
    (fun i : pieces => i.val) ?_ (fun i => i.property.2.1) ?_
    (fun i => finite i.val i.property.1 i.property.2.2.1 i.property.2.2.2)
  · intro i j
    obtain ⟨b, hb⟩ := extend (i.val ⊔ j.val) (i.property.1.sup j.property.1)
      (sup_le i.property.2.1 j.property.2.1)
    exact ⟨b, le_sup_left.trans hb, le_sup_right.trans hb⟩
  · intro x hx
    have h : ({x} : Set H) ⊆ K := Set.singleton_subset_iff.mpr hx
    obtain ⟨b, hb⟩ := extend (Algebra.adjoin k {x})
      ⟨{x}, by rw [Finset.coe_singleton]⟩ (Algebra.adjoin_le h)
    exact ⟨b, hb (Algebra.subset_adjoin (Set.mem_singleton x))⟩

private theorem closed_field [IsAlgClosed k] [Algebra.FiniteType k H]
    (B : Subalgebra k H) (fg : B.FG) (delta : ΔStable B) (antipode : SStable B) :
    Module.FaithfullyFlat B H := by
  have reduced (D : Subalgebra k H) (d : ΔStable D) (s : SStable D) (f : D.FG)
      (r : IsReduced D) : Module.FaithfullyFlat D H :=
    HopfAlgebra.faithfullyFlat_subalgebra_of_isReduced_of_fg_of_isAlgClosed D d s f
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with h | rfl
  · have : Fact p.Prime := ⟨h⟩
    exact HopfAlgebra.faithfullyFlat_subalgebra_of_forall_isReduced_of_perfectField p reduced
      B delta antipode fg
  · have : CharZero k := CharP.charP_to_charZero k
    have : IsReduced H := HopfAlgebra.isReduced_of_finiteType_of_charZero k H
    exact reduced B delta antipode fg (isReduced_of_injective B.val Subtype.val_injective)

/-- The image of any bialgebra morphism is stable. In particular this applies to
the scalar extension of a Hopf subalgebra inclusion. -/
theorem stable_image
    {A : Type w} [CommRing A] [HopfAlgebra k A] (f : A →ₐc[k] H) :
    ΔStable f.toAlgHom.range ∧ SStable f.toAlgHom.range := by
  constructor
  · rintro _ ⟨x, rfl⟩
    change Coalgebra.comul (R := k) (f x) ∈ _
    rw [← CoalgHomClass.map_comp_comul_apply f x]
    generalize Coalgebra.comul (R := k) x = z
    induction z using TensorProduct.inductionOn with
    | tmul a b => exact Submodule.subset_span ⟨f a, ⟨a, rfl⟩, f b, ⟨b, rfl⟩, rfl⟩
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  · rintro _ ⟨x, rfl⟩
    exact ⟨HopfAlgebra.antipode k x, HopfAlgebra.map_antipode f x⟩

end Descent

open Descent in
theorem _root_.HopfAlgebra.faithfullyFlat_subalgebra_of_comul_mem_span_of_antipode_mem
    {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K) :
    Module.FaithfullyFlat ↥K H := by
  have stable : ∀ b ∈ K, Coalgebra.comul (R := k) b ∈
      (Algebra.TensorProduct.map K.val K.val).range :=
    fun b hb => (SchemeTheory.HopfSubalgebras.FiniteGeneration.tensorRange_iff K _).mpr (hΔ b hb)
  let _ := K.hopfAlgebraOfComulMem stable hS
  let f := Bialgebra.TensorProduct.map (BialgHom.id (AlgebraicClosure k) (AlgebraicClosure k))
    (K.valBialgHom stable hS)
  exact Subalgebra.faithfullyFlat_of_faithfullyFlat_range_baseChange K (AlgebraicClosure k)
    (pass_to_union f.toAlgHom.range (stable_image f).1 (stable_image f).2 closed_field)

end SchemeTheory.HopfSubalgebras.FaithfulFlatness
